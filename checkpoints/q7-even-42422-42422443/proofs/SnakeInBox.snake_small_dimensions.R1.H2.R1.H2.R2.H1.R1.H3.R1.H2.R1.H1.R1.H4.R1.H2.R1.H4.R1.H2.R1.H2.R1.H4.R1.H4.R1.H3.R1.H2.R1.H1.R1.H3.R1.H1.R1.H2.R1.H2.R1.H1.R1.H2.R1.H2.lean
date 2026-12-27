import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s23875 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927848736896958504) (lf 57349) (lf 57349)) (node (lf 30239724216359) (lf 1134992876326420508) (lf 30239724216359) (lf 30239724216359)) (node (lf 12396644407632502259728) (lf 81370236354580) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577880279) (lf 909808493958610964) (lf 16577880279) (lf 16577880279))) (node (node (lf 756683911430455428) (lf 119859854393416) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59926672416805) (lf 8264925065921484406828) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510733439131) (lf 1098983324385181746) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445859000902036996286) (lf 8560199068592405823526) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1543675923) (lf 783705503489703952) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 9298140893534214635566) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876163) (lf 630578719991365640) (lf 1876163) (lf 1876163)) (node (lf 3440961) (lf 1098976173398458418) (lf 3440961) (lf 3440961))) (node (node (lf 6241361941) (lf 927837185984806936) (lf 6241361941) (lf 6241361941)) (node (lf 57729796874311) (lf 9298167932724164952142) (lf 57729796874311) (lf 57729796874311)) (node (lf 8389500973) (lf 6051198665889813790732) (lf 8389500973) (lf 8389500973)) (node (lf 3408255) (lf 1098989367538090058) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1335443) (lf 963877534184423468) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 7895981175048344272936) (lf 26940786663461) (lf 26940786663461)) (node (lf 8043744303020015894674) (lf 105014366863396) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641238713) (lf 101166076002340) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13624369291) (lf 1135023667417153620) (lf 13624369291) (lf 13624369291)) (node (lf 61026184060967) (lf 8043600165833586163756) (lf 61026184060967) (lf 61026184060967)) (node (lf 6241869853) (lf 111057050353732) (lf 6241869853) (lf 6241869853)) (node (lf 3219847) (lf 891813892698193962) (lf 3219847) (lf 3219847))) (node (node (lf 46730922074131) (lf 954842291477479440) (lf 46730922074131) (lf 46730922074131)) (node (lf 855786745484361882) (lf 138546787188788) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7047258149) (lf 8560027915313891016712) (lf 7047258149) (lf 7047258149)) (node (lf 3408207) (lf 108863999836230) (lf 3408207) (lf 3408207))) (node (node (lf 10551960966120767406094) (lf 1008919572671741976) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1053962173398212802) (lf 134153237332063) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 17181819112) (lf 101164465881100) (lf 17181819112) (lf 17181819112)) (lf 1135014318145765392))) (node (node (node (lf 10000375941) (lf 1008913530592428078) (lf 10000375941) (lf 10000375941)) (node (lf 101716168319113) (lf 954855485616848936) (lf 101716168319113) (lf 101716168319113)) (node (lf 16443416787) (lf 91266713640998) (lf 16443416787) (lf 16443416787)) (node (lf 16846250171) (lf 90165322743844) (lf 16846250171) (lf 16846250171))) (node (node (lf 774704907278172292) (lf 79168327057424) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1466419) (lf 9298113870836938735660) (lf 1466419) (lf 1466419)) (node (lf 123709890928797) (lf 1044943972181205062) (lf 123709890928797) (lf 123709890928797)) (node (lf 3424537) (lf 111063023042608) (lf 3424537) (lf 3424537))) (node (node (lf 1237015) (lf 9298122862643030704144) (lf 1237015) (lf 1237015)) (node (lf 8389042205) (lf 9298167919530025418806) (lf 8389042205) (lf 8389042205)) (node (lf 16040927463) (lf 74774038839304) (lf 16040927463) (lf 16040927463)) (node (lf 3375457) (lf 1044943972181000260) (lf 3375457) (lf 3375457))) (node (node (lf 2214797329) (lf 9297915703657241051164) (lf 2214797329) (lf 2214797329)) (node (lf 7315529797) (lf 945860934235734024) (lf 7315529797) (lf 7315529797)) (node (lf 68727597867123) (lf 1098955282677628940) (lf 68727597867123) (lf 68727597867123)) (lf 116561319460888))) (node (node (node (lf 13356032135) (lf 927848737836482614) (lf 13356032135) (lf 13356032135)) (node (lf 129205167055019) (lf 1134999473396187176) (lf 129205167055019) (lf 129205167055019)) (node (lf 16577650887) (lf 6375899184) (lf 16577650887) (lf 16577650887)) (node (lf 1056887) (lf 91264834207782) (lf 1056887) (lf 1056887))) (node (node (lf 7600842263877932630150) (lf 6346436645261274316816) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3557187605) (lf 7822239238048180518958) (lf 3557187605) (lf 3557187605)) (node (lf 1827031) (lf 115455969452114) (lf 1827031) (lf 1827031)) (node (lf 3309863) (lf 108858899480624) (lf 3309863) (lf 3309863))) (node (node (lf 6107144219) (lf 92362466721816) (lf 6107144219) (lf 6107144219)) (node (lf 97926681115941660810297348) (lf 1135024762163740744) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16712016101) (lf 74774039003144) (lf 16712016101) (lf 16712016101)) (node (lf 3285391) (lf 1098999263142838340) (lf 3285391) (lf 3285391))) (node (node (lf 1400995) (lf 7822203199355556839452) (lf 1400995) (lf 1400995)) (node (lf 131405532717199) (lf 909832137485139980) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104664461525) (lf 828760197903564820) (lf 139104664461525) (lf 139104664461525)) (lf 107212853280796)))) (node (node (node (node (lf 1106053) (lf 1135014319756378152) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 8265069172313467502620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102158438020456222141603906) (lf 945860935041040404) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577650871) (lf 990873288056635412) (lf 16577650871) (lf 16577650871))) (node (node (lf 1138699) (lf 138549404860488) (lf 1138699) (lf 1138699)) (node (lf 3020201997) (lf 837764092583641132) (lf 3020201997) (lf 3020201997)) (node (lf 138003407855771) (lf 111063493705802) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056893) (lf 8117513239619590307878) (lf 1056893) (lf 1056893))) (node (node (lf 5570256915) (lf 9297942718657935556624) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925142) (lf 100060390408244) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892547) (lf 6567707497755597504520) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 1098976173398556722) (lf 3547567) (lf 3547567))) (node (node (lf 121506840682645) (lf 100059182432280) (lf 121506840682645) (lf 121506840682645)) (node (lf 44535120437257) (lf 9150593986731289870426) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449731119) (lf 738667309266403340) (lf 7449731119) (lf 7449731119)) (node (lf 107212047581200) (lf 990902975944425546) (lf 107212047581200) (lf 107212047581200)))) (node (node (node (lf 872488965) (lf 1116999921515298860) (lf 872488965) (lf 872488965)) (node (lf 57727649128487) (lf 9297933724652820332584) (lf 57727649128487) (lf 57727649128487)) (node (lf 1744981) (lf 105014366961700) (lf 1744981) (lf 1744981)) (node (lf 16712016057) (lf 1044925280483147812) (lf 16712016057) (lf 16712016057))) (node (node (lf 3020038157) (lf 1117010368419266646) (lf 3020038157) (lf 3020038157)) (node (lf 131403384971431) (lf 9297996777246626889772) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510321693) (lf 120959097602116) (lf 6510321693) (lf 6510321693)) (node (lf 3211529) (lf 93463857627178) (lf 3211529) (lf 3211529))) (node (node (lf 46732801187861) (lf 7822347307946563190800) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227823600260169882) (lf 1135020364117164084) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564549) (lf 828753600028393480) (lf 7852564549) (lf 7852564549)) (node (lf 3539279) (lf 1098987173078532166) (lf 3539279) (lf 3539279))) (node (node (lf 1564833) (lf 1135026961187029016) (lf 1564833) (lf 1564833)) (node (lf 8634058124478159274122) (lf 860278797419986952) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 990868890010025996) (lf 7852679219) (lf 7852679219)) (lf 107213926793240))) (node (node (node (lf 1105927) (lf 102265520603188) (lf 1105927) (lf 1105927)) (node (lf 828755251310133384) (lf 1116985074618105896) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 134704470319253) (lf 105015709876266) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727329366109) (lf 9002902910864219226148) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5301739535) (lf 6198808649475800924176) (lf 5301739535) (lf 5301739535)) (node (lf 92487031301390908245950482) (lf 9298167914032467279916) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1008927827197329564) (lf 945866978798223434) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3359007) (lf 134152767569968) (lf 3359007) (lf 3359007))) (node (node (lf 12282159251) (lf 9298167898639304491024) (lf 12282159251) (lf 12282159251)) (node (lf 1564847) (lf 9298167921729048674362) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 909828288926007304) (lf 16040911047) (lf 16040911047)) (node (lf 3490145) (lf 945866977925742660) (lf 3490145) (lf 3490145))) (node (node (lf 6509830161) (lf 6862963500321660567580) (lf 6509830161) (lf 6509830161)) (node (lf 7315529741) (lf 74774039224328) (lf 7315529741) (lf 7315529741)) (node (lf 66528305913909) (lf 1098955282677858316) (lf 66528305913909) (lf 66528305913909)) (lf 123156241842200))) (node (node (node (lf 40133852209159) (lf 1116999922186387510) (lf 40133852209159) (lf 40133852209159)) (node (lf 8633913990596238000266) (lf 8265105207707556298792) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15101255893) (lf 115461539381296) (lf 15101255893) (lf 15101255893)) (node (lf 2105595) (lf 101166210383910) (lf 2105595) (lf 2105595))) (node (node (lf 44533509398537) (lf 7600815242275805528080) (lf 44533509398537) (lf 44533509398537)) (node (lf 64324987412501) (lf 9297996778346138517550) (lf 64324987412501) (lf 64324987412501)) (node (lf 12986944728738600452128) (lf 120953527591004) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3506479) (lf 120952453726256) (lf 3506479) (lf 3506479))) (node (node (lf 12550643867) (lf 819749693805658136) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821735768226848834) (lf 1135043453861691464) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925227) (lf 909801896888844296) (lf 1925227) (lf 1925227)) (node (lf 3309941) (lf 8117477228414757322822) (lf 3309941) (lf 3309941))) (node (node (lf 88255274414894044227608610) (lf 837755296490618908) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1071978770998018190) (lf 990896930777956364) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1117027414004498644) (lf 909828289731313684) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 963877533110681628)))) (node (node (node (node (lf 1597573) (lf 107213926858796) (lf 1597573) (lf 1597573)) (node (lf 100617059360903) (lf 9298167905236374257692) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438020456222074355730) (lf 105013293449236) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1693419988264583272) (lf 1098959680724369428) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5033517067) (lf 1008919577168183374) (lf 5033517067) (lf 5033517067)) (node (lf 95119232770189) (lf 981879282806980652) (lf 95119232770189) (lf 95119232770189)) (node (lf 9224371956933029609626) (lf 120959098355804) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050873) (lf 9003056034351061729318) (lf 17249050873) (lf 17249050873))) (node (node (lf 12013707411) (lf 927820693310439440) (lf 12013707411) (lf 12013707411)) (node (lf 12416630952) (lf 963872580610506804) (lf 12416630952) (lf 12416630952)) (node (lf 1990851) (lf 8117233999950018412552) (lf 1990851) (lf 1990851)) (node (lf 3293509) (lf 111063023042628) (lf 3293509) (lf 3293509))) (node (node (lf 990879889489084564) (lf 136347495333912) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12101532530700077006856) (lf 105012756471820) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1958063) (lf 76970377740300) (lf 1958063) (lf 1958063)) (node (lf 878304191582781456) (lf 120953527566416) (lf 878304191582781456) (lf 878304191582781456)))) (node (node (node (lf 1409392645) (lf 107214061076526) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 783718698971414568) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327135158341) (lf 105014367191076) (lf 64327135158341) (lf 64327135158341)) (node (lf 8255135803) (lf 801730898994544676) (lf 8255135803) (lf 8255135803))) (node (node (lf 95118293049483) (lf 1117012567442522202) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664227982) (lf 981879282807144492) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8389369885) (lf 12818677828) (lf 8389369885) (lf 8389369885)) (node (lf 3375377) (lf 8117459198623085019178) (lf 3375377) (lf 3375377))) (node (node (lf 117108525670547) (lf 9298086833846011674640) (lf 117108525670547) (lf 117108525670547)) (node (lf 1024059) (lf 981902372551442484) (lf 1024059) (lf 1024059)) (node (lf 15638241445) (lf 765686706665242632) (lf 15638241445) (lf 15638241445)) (node (lf 3277139) (lf 120958627840080) (lf 3277139) (lf 3277139))) (node (node (lf 1826971) (lf 756690502795198492) (lf 1826971) (lf 1826971)) (node (lf 5436432397) (lf 74773166424072) (lf 5436432397) (lf 5436432397)) (node (lf 16443662547) (lf 909804095912099852) (lf 16443662547) (lf 16443662547)) (lf 13086654488))) (node (node (node (lf 9597689991) (lf 116561319460916) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962452104) (lf 837761894499958824) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1098999269653364884) (lf 945860936517435434) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139105067245789) (lf 990882084149657636) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 9731956871) (lf 6862891436130552741904) (lf 9731956871) (lf 9731956871)) (node (lf 133602945163411) (lf 95662343880750) (lf 133602945163411) (lf 133602945163411)) (node (lf 1135030266232471708) (lf 111063493083210) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3195173) (lf 115454224400432) (lf 3195173) (lf 3195173))) (node (node (lf 14429905047) (lf 783712100156669976) (lf 14429905047) (lf 14429905047)) (node (lf 565315) (lf 1135020364117164104) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 101164197445640) (lf 15503777959) (lf 15503777959)) (node (lf 3195235) (lf 115454224498756) (lf 3195235) (lf 3195235))) (node (node (lf 15100813457) (lf 7895981168451274506268) (lf 15100813457) (lf 15100813457)) (node (lf 7315628045) (lf 860277698176778252) (lf 7315628045) (lf 7315628045)) (node (lf 112434528969722038816768052) (lf 7305649324896429572116) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 774708756574732316))) (node (node (node (lf 40133852274697) (lf 954870335869190202) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288703019) (lf 9298275998224501112872) (lf 3288703019) (lf 3288703019)) (node (lf 15034138836) (lf 134153237332016) (lf 15034138836) (lf 15034138836)) (node (lf 2105535) (lf 91264834371622) (lf 2105535) (lf 2105535))) (node (node (lf 79724190736521) (lf 774698304234946576) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987297813) (lf 8265069182209072152622) (lf 64324987297813) (lf 64324987297813)) (node (lf 17248821469) (lf 1099005865245966440) (lf 17248821469) (lf 17248821469)) (node (lf 3359031) (lf 990907372917112880) (lf 3359031) (lf 3359031))) (node (node (lf 12550627467) (lf 963864884028997656) (lf 12550627467) (lf 12550627467)) (node (lf 127008023109831) (lf 9298113889528636407886) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943819) (lf 1044909887320621064) (lf 16040943819) (lf 16040943819)) (node (lf 3449251) (lf 1098987168514834502) (lf 3449251) (lf 3449251))) (node (node (lf 95119098552453) (lf 1008892084880834588) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436465169) (lf 1098983321835044876) (lf 5436465169) (lf 5436465169)) (node (lf 8121147479) (lf 1098979474081218580) (lf 8121147479) (lf 8121147479)) (lf 1135014318951071772)))) (node (node (node (node (lf 1597575) (lf 878304193461829676) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 6862963506918730334248) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 133605361361107) (lf 860280998322323492) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130793) (lf 8560036937906308562980) (lf 16712130793) (lf 16712130793))) (node (node (lf 13624254603) (lf 1135020368882270286) (lf 13624254603) (lf 13624254603)) (node (lf 11611226252) (lf 819749695013699628) (lf 11611226252) (lf 11611226252)) (node (lf 68725987057755) (lf 134153237889140) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249018081) (lf 891806189405732906) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013756563) (lf 1134986279256490000) (lf 12013756563) (lf 12013756563)) (node (lf 16644513960) (lf 113254932742196) (lf 16644513960) (lf 16644513960)) (node (lf 1876069) (lf 738665108900970504) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 127555697705028) (lf 3293511) (lf 3293511))) (node (node (lf 270359) (lf 117653516124184) (lf 270359) (lf 270359)) (node (lf 5302214667) (lf 12818571332) (lf 5302214667) (lf 5302214667)) (node (lf 17181819112) (lf 101164465553420) (lf 17181819112) (lf 17181819112)) (node (lf 963877532305375248) (lf 990907373990936658) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 4630814725) (lf 107214061240366) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402149) (lf 819747494782468136) (lf 128104447402149) (lf 128104447402149)) (node (lf 51132995510293) (lf 105015709843494) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980598971) (lf 990893084097871908) (lf 16980598971) (lf 16980598971))) (node (node (lf 95118293049477) (lf 1135043458626453624) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288703017) (lf 7896134299634698403884) (lf 3288703017) (lf 3288703017)) (node (lf 139103053766869) (lf 909835989198389318) (lf 139103053766869) (lf 139103053766869)) (node (lf 3277077) (lf 97861098684464) (lf 3277077) (lf 3277077))) (node (node (lf 116558702747794) (lf 9298113855443775946768) (lf 116558702747794) (lf 116558702747794)) (node (lf 1024053) (lf 1117015860944044084) (lf 1024053) (lf 1024053)) (node (lf 7449944167) (lf 891787497708060680) (lf 7449944167) (lf 7449944167)) (node (lf 3391835) (lf 1098993770148298834) (lf 3391835) (lf 3391835))) (node (node (lf 2214830105) (lf 7895963154052764991516) (lf 2214830105) (lf 2214830105)) (node (lf 7315628107) (lf 74773166587912) (lf 7315628107) (lf 7315628107)) (node (lf 16846315699) (lf 9002920912068589207564) (lf 16846315699) (lf 16846315699)) (lf 13086818328))) (node (node (node (lf 11208351879) (lf 136350381572148) (lf 11208351879) (lf 11208351879)) (node (lf 102816082665643) (lf 954855485617012776) (lf 102816082665643) (lf 102816082665643)) (node (lf 12618104422856248573974) (lf 1098983323848310826) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153060609606975708) (lf 990882085223497764) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 13892706443) (lf 7895909104260166680592) (lf 13892706443) (lf 13892706443)) (node (lf 1089971177395601554) (lf 1116988373152989230) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778327) (lf 127556167467088) (lf 778327) (lf 778327)) (node (lf 3326245) (lf 134148203774000) (lf 3326245) (lf 3326245))) (node (node (lf 1261025489527685128) (lf 1116978477548142616) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1630403) (lf 1135023662652096584) (lf 1630403) (lf 1630403)) (node (lf 13282128667113555558440) (lf 74772159954952) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3211625) (lf 134148203872324) (lf 3211625) (lf 3211625))) (node (node (lf 352291) (lf 9297933718055750565916) (lf 352291) (lf 352291)) (node (lf 100949364644900102929465358) (lf 105015709630476) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905641320661) (lf 81369229557780) (lf 136905641320661) (lf 136905641320661)) (lf 107212853116956))) (node (node (node (lf 92918464454791) (lf 1135014320964337722) (lf 92918464454791) (lf 92918464454791)) (node (lf 7315234859) (lf 783720897994670124) (lf 7315234859) (lf 7315234859)) (node (lf 1794139) (lf 945860937054306354) (lf 1794139) (lf 1794139)) (node (lf 2023663) (lf 91266713419814) (lf 2023663) (lf 2023663))) (node (node (lf 87970662170764) (lf 7600833256674315042832) (lf 87970662170764) (lf 87970662170764)) (node (lf 1396180759362191382) (lf 9298113871936450363438) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 106994141370981130044981282) (lf 6051162634893771505672) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277117) (lf 134148204101680) (lf 3277117) (lf 3277117))) (node (node (lf 1286173) (lf 1135001672419213336) (lf 1286173) (lf 1286173)) (node (lf 1035945575395639430) (lf 9298122896727891165262) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772246187) (lf 9002956938666584981512) (lf 15772246187) (lf 15772246187)) (node (lf 3219847) (lf 9003056051943247773766) (lf 3219847) (lf 3219847))) (node (node (lf 8412490009117514285188) (lf 9297996768450533867548) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6510223433) (lf 105013292957716) (lf 6510223433) (lf 6510223433)) (node (lf 16712130803) (lf 81371108769812) (lf 16712130803) (lf 16712130803)) (lf 878296496611885096))))) (node (node (node (node (node (lf 155655) (lf 954870334661230632) (lf 155655) (lf 155655)) (node (lf 30239724199943) (lf 7822347314543632957468) (lf 30239724199943) (lf 30239724199943)) (node (lf 1728595) (lf 909832138022010900) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 7748542319452104507412) (lf 16577880247) (lf 16577880247))) (node (node (lf 92368171745412) (lf 123156241842248) (lf 92368171745412) (lf 92368171745412)) (node (lf 3288702989) (lf 9150368781461153497132) (lf 3288702989) (lf 3288702989)) (node (lf 138003542139083) (lf 12819300420) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105473) (lf 909818391442309158) (lf 2105473) (lf 2105473))) (node (node (lf 1812111379) (lf 6862972500923845558288) (lf 1812111379) (lf 1812111379)) (node (lf 100617327796375) (lf 9298167915131978907694) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876131) (lf 8117197971152999383048) (lf 1876131) (lf 1876131)) (node (lf 3473729) (lf 9002902918560800620594) (lf 3473729) (lf 3473729))) (node (node (lf 86322065875085) (lf 1008901980485435416) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535120453641) (lf 8265123246295321624660) (lf 44535120453641) (lf 44535120453641)) (node (lf 13429788191944845590572) (lf 828743704692031500) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3506559) (lf 8117513259410799607882) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1597587) (lf 1008900885470511148) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 8043555127638289121320) (lf 22542605918217) (lf 22542605918217)) (node (lf 8929188018558074372242) (lf 90166329376804) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712114361) (lf 90164517273636) (lf 16712114361) (lf 16712114361))) (node (node (lf 13624500363) (lf 981902379597906006) (lf 13624500363) (lf 13624500363)) (node (lf 11142328842871013457934) (lf 8264961094718503436332) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 68725718605853) (lf 12818448452) (lf 68725718605853) (lf 68725718605853)) (node (lf 3260675) (lf 909828291207708714) (lf 3260675) (lf 3260675))) (node (node (lf 29139004497941) (lf 1008885487811231760) (lf 29139004497941) (lf 29139004497941)) (node (lf 1126004372998078634) (lf 963883575726948404) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852630117) (lf 738665112927502344) (lf 7852630117) (lf 7852630117)) (node (lf 3440975) (lf 945864785747656774) (lf 3440975) (lf 3440975))) (node (node (lf 1319067) (lf 981901273039798296) (lf 1319067) (lf 1319067)) (node (lf 981897982089117834) (lf 860264503768612872) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2097384) (lf 1098979473544347660) (lf 2097384) (lf 2097384)) (lf 107212852920344))) (node (node (node (lf 11074117765) (lf 1116999921649516590) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160357) (lf 963862685005807656) (lf 128105521160357) (lf 128105521160357)) (node (lf 14295916693) (lf 1098983323579875366) (lf 14295916693) (lf 14295916693)) (node (lf 16846119099) (lf 990882084149559332) (lf 16846119099) (lf 16846119099))) (node (node (lf 774704907479523460) (lf 837748699420622864) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 32439284441139) (lf 9150548925446248644652) (lf 32439284441139) (lf 32439284441139)) (node (lf 139103322218653) (lf 108864469827654) (lf 139103322218653) (lf 139103322218653)) (node (lf 3490073) (lf 12348686384) (lf 3490073) (lf 3490073))) (node (node (lf 3691192343) (lf 8265123208911926280208) (lf 3691192343) (lf 3691192343)) (node (lf 11658900732827557789724) (lf 1116994970222919738) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 16577798375) (lf 9002812823478508863496) (lf 16577798375) (lf 16577798375)) (node (lf 3408225) (lf 108858899480644) (lf 3408225) (lf 3408225))) (node (node (lf 270361) (lf 6420241642551826022428) (lf 270361) (lf 270361)) (node (lf 5436383245) (lf 990896930509520904) (lf 5436383245) (lf 5436383245)) (node (lf 68727597867109) (lf 945832894810177548) (lf 68727597867109) (lf 68727597867109)) (lf 117658683621400))) (node (node (node (lf 7305658333200028598407) (lf 954870335600754742) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6862972516324592599178) (lf 8265069178910537269288) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14430036119) (lf 111063492804656) (lf 14430036119) (lf 14430036119)) (node (lf 1056863) (lf 1044926379994775590) (lf 1056863) (lf 1056863))) (node (node (lf 1187857) (lf 6420223621556246741008) (lf 1187857) (lf 1187857)) (node (lf 7852171315) (lf 9150404811357684154414) (lf 7852171315) (lf 7852171315)) (node (lf 1827023) (lf 1098993770618060882) (lf 1827023) (lf 1827023)) (node (lf 3162411) (lf 111056043720752) (lf 3162411) (lf 3162411))) (node (node (lf 6107389979) (lf 92363808899096) (lf 6107389979) (lf 6107389979)) (node (lf 1630279) (lf 1008926169741606984) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 1098953083654275080) (lf 15638241449) (lf 15638241449)) (node (lf 3482023) (lf 1099005860212703300) (lf 3482023) (lf 3482023))) (node (node (lf 1466531) (lf 9150368772665060474908) (lf 1466531) (lf 1466531)) (node (lf 1071978770998051014) (lf 909804096918732812) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9298276040563618513108) (lf 7305712375291212873748) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 927831143905607708)))) (node (node (node (node (lf 1138821) (lf 783720904101576748) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 9150539909450900865052) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102157552558725185994768402) (lf 945837291984273428) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9150697582724241866934) (lf 81371108868116) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 2885787659) (lf 138551552344136) (lf 2885787659) (lf 2885787659)) (node (lf 7315234853) (lf 94562832252972) (lf 7315234853) (lf 7315234853)) (node (lf 9224371956933029675210) (lf 12819300432) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034785) (lf 8560235097389424853030) (lf 8658034785) (lf 8658034785))) (node (node (lf 5570453523) (lf 819734300642934800) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 963870381587218484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892515) (lf 828743704423596040) (lf 1892515) (lf 1892515)) (node (lf 3178821) (lf 990889781804892210) (lf 3178821) (lf 3178821))) (node (node (lf 121506840682637) (lf 4832264216) (lf 121506840682637) (lf 121506840682637)) (node (lf 57729259970569) (lf 9298276025712291807322) (lf 57729259970569) (lf 57729259970569)) (node (lf 1958123) (lf 738667310071709708) (lf 1958123) (lf 1958123)) (node (lf 878287698908119056) (lf 9003002010946742485066) (lf 878287698908119056) (lf 878287698908119056)))) (node (node (node (lf 1409359877) (lf 1135001675037114412) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 783718697629237288) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132995625029) (lf 945860936114782244) (lf 51132995625029) (lf 51132995625029)) (node (lf 9445854497302812360888) (lf 90167201628196) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 80999653353768227677749252) (lf 1135024766928781398) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 855780147877691534) (lf 927836086473392172) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 68725987057693) (lf 120952655151172) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293449) (lf 945849385739649066) (lf 3293449) (lf 3293449))) (node (node (lf 83418980840614172431630340) (lf 7896134284241535614992) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 483381) (lf 1008922871206674484) (lf 483381) (lf 483381)) (node (lf 7852564517) (lf 7453232278088559411208) (lf 7852564517) (lf 7852564517)) (node (lf 3211601) (lf 111063023091786) (lf 3211601) (lf 3211601))) (node (node (lf 1269911) (lf 1135030259721961496) (lf 1269911) (lf 1269911)) (node (lf 5436432453) (lf 747672311309844488) (lf 5436432453) (lf 5436432453)) (node (lf 7718199347) (lf 76973062258700) (lf 7718199347) (lf 7718199347)) (lf 95668450738200))) (node (node (node (lf 2617319431) (lf 107214866432052) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962468516) (lf 1134999473396023336) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16443482325) (lf 105014769516586) (lf 16443482325) (lf 16443482325)) (node (lf 8389566573) (lf 909817290051633188) (lf 8389566573) (lf 8389566573))) (node (node (lf 3154239499) (lf 6346382602065745772560) (lf 3154239499) (lf 3154239499)) (node (lf 92487031319405306755432466) (lf 9298276000423524368428) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9298167940976811344028) (lf 990902981514461258) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3490079) (lf 108856349327408) (lf 3490079) (lf 3490079))) (node (node (lf 14429642899) (lf 9298275985030361579536) (lf 14429642899) (lf 14429642899)) (node (lf 1056817) (lf 954876376337989704) (lf 1056817) (lf 1056817)) (node (lf 16040911015) (lf 101164197216264) (lf 16040911015) (lf 16040911015)) (node (lf 3514795) (lf 990902974870536260) (lf 3514795) (lf 3514795))) (node (node (lf 794657) (lf 774704902646890524) (lf 794657) (lf 794657)) (node (lf 7315628101) (lf 1098983321566609416) (lf 7315628101) (lf 7315628101)) (node (lf 68727329169461) (lf 738671705970737172) (lf 68727329169461) (lf 68727329169461)) (lf 123158389325848))) (node (node (node (lf 22541666164741) (lf 1135014320695902262) (lf 22541666164741) (lf 22541666164741)) (node (lf 8633913991695749628042) (lf 8265123222106065813544) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16711868629) (lf 127556167467056) (lf 16711868629) (lf 16711868629)) (node (lf 2105591) (lf 891813892429758502) (lf 2105591) (lf 2105591))) (node (node (lf 82209907429036952849072140) (lf 8264898028930557345808) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3557072917) (lf 1008901980485648430) (lf 3557072917) (lf 3557072917)) (node (lf 12987084341976450695200) (lf 1098999268176199772) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3244337) (lf 127550328799280) (lf 3244337) (lf 3244337))) (node (node (lf 14698127515) (lf 94562832187416) (lf 14698127515) (lf 14698127515)) (node (lf 98530627489893313900199942) (lf 7896161339924160348238) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315742795) (lf 8117477194329896861704) (lf 7315742795) (lf 7315742795)) (node (lf 3252619) (lf 990900775847329862) (lf 3252619) (lf 3252619))) (node (node (lf 88255274378863047984037892) (lf 85766739230748) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8781650092016033906830) (lf 1044912086343999500) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135041812513980628) (lf 101165002522644) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 981891931620196380)))) (node (node (node (node (lf 1138823) (lf 819749701120606252) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 6420241649148895789096) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410953392339) (lf 81371108990996) (lf 120410953392339) (lf 120410953392339)) (node (lf 1693423836756623464) (lf 747687701318516772) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 9597722763) (lf 1008919579315667022) (lf 9597722763) (lf 9597722763)) (node (lf 95119165653132) (lf 1008900880973856812) (lf 95119165653132) (lf 95119165653132)) (node (lf 9224371956382669815962) (lf 127556168122472) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105597) (lf 1098969576329019430) (lf 2105597) (lf 2105597))) (node (node (lf 14161191059) (lf 954842291477315600) (lf 14161191059) (lf 14161191059)) (node (lf 136351858475176) (lf 1008908577555300404) (lf 136351858475176) (lf 136351858475176)) (node (lf 1990819) (lf 666607518889443336) (lf 1990819) (lf 1990819)) (node (lf 3342661) (lf 12348686404) (lf 3342661) (lf 3342661))) (node (node (lf 990879889489084556) (lf 927841584031383576) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1663051) (lf 105013293342740) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 76971183046668) (lf 16040943791) (lf 16040943791)) (node (lf 107212047974416) (lf 1098999263142838352) (lf 107212047974416) (lf 107212047974416)))) (node (node (node (lf 2483134469) (lf 878301994572759086) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128457) (lf 7822203205952626606120) (lf 57727649128457) (lf 57727649128457)) (node (lf 46734814781461) (lf 90167202013220) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599027) (lf 101166076166180) (lf 16980599027) (lf 16980599027))) (node (node (lf 86321394720901) (lf 1135026965952036954) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288719405) (lf 1008900880974020652) (lf 3288719405) (lf 3288719405)) (node (lf 123709890978005) (lf 7248535620) (lf 123709890978005) (lf 123709890978005)) (node (lf 3408145) (lf 990885382684540970) (lf 3408145) (lf 3408145))) (node (node (lf 117108525670533) (lf 7896161305839299887120) (lf 117108525670533) (lf 117108525670533)) (node (lf 8389091357) (lf 1008926169741606964) (lf 8389091357) (lf 8389091357)) (node (lf 16443547813) (lf 8117333079141820743688) (lf 16443547813) (lf 16443547813)) (node (lf 3342675) (lf 12348915792) (lf 3342675) (lf 3342675))) (node (node (lf 1237135) (lf 756690504137375772) (lf 1237135) (lf 1237135)) (node (lf 6241738821) (lf 860285394489851912) (lf 6241738821) (lf 6241738821)) (node (lf 16443662515) (lf 7748542315054057996300) (lf 16443662515) (lf 16443662515)) (lf 100066497314840))) (node (node (node (lf 10134560903) (lf 117660831105076) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 8043618178033072422952) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 990896932791222314) (lf 1761367) (lf 1761367)) (node (lf 141304224719069) (lf 1044925280483409956) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11745239183) (lf 702640711539064848) (lf 11745239183) (lf 11745239183)) (node (lf 133603213598867) (lf 927837185984856110) (lf 133603213598867) (lf 133603213598867)) (node (lf 1826911) (lf 111057922941002) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 120952453627952) (lf 3227941) (lf 3227941))) (node (node (lf 963870385950048390) (lf 85766739034136) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 581699) (lf 963886874261880904) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 1098979473275912200) (lf 1908841) (lf 1908841)) (node (lf 3309923) (lf 120952453726276) (lf 3309923) (lf 3309923))) (node (node (lf 123156108116112) (lf 8043555121041219354652) (lf 123156108116112) (lf 123156108116112)) (node (lf 12249124504285802430476) (lf 860280996711710732) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 112434676543674628493180980) (lf 738671708118220820) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 878296495806578716))) (node (node (node (lf 40134926016521) (lf 981891933633462330) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926672416811) (lf 783720896652492844) (lf 59926672416811) (lf 59926672416811)) (node (lf 16644751572) (lf 105015709941810) (lf 16644751572) (lf 16644751572)) (node (lf 2056439) (lf 945847186716393510) (lf 2056439) (lf 2056439))) (node (node (lf 88520417976457) (lf 6715389541134645952528) (lf 88520417976457) (lf 88520417976457)) (node (lf 1499191) (lf 9150512897748741242926) (lf 1499191) (lf 1499191)) (node (lf 15101304993) (lf 134153237332076) (lf 15101304993) (lf 15101304993)) (node (lf 3424567) (lf 1098993765584617520) (lf 3424567) (lf 3424567))) (node (node (lf 14698111115) (lf 981879282806915096) (lf 14698111115) (lf 14698111115)) (node (lf 1035945575865442498) (lf 8043744299713359953998) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943787) (lf 74774039101448) (lf 16040943787) (lf 16040943787)) (node (lf 3506553) (lf 8117513257211776352326) (lf 3506553) (lf 3506553))) (node (node (lf 125905692598437) (lf 1116978477548339228) (lf 125905692598437) (lf 125905692598437)) (node (lf 53331750412361) (lf 860277698713649172) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147447) (lf 81369229721620) (lf 8121147447) (lf 8121147447)) (lf 774711497837576227)))) (node (node (node (node (lf 1204363) (lf 954857689941966892) (lf 1204363) (lf 1204363)) (node (lf 8486322021408760414342) (lf 774711499716657192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133605361377491) (lf 105014366699556) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303956283625) (lf 765702099828031524) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 11476787339) (lf 963886881576763476) (lf 11476787339) (lf 11476787339)) (node (lf 11611177100) (lf 7600878308063751618604) (lf 11611177100) (lf 11611177100)) (node (lf 53332555816989) (lf 108864469516356) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105569) (lf 93463857463338) (lf 2105569) (lf 2105569))) (node (node (lf 14161240211) (lf 9297978747454954586128) (lf 14161240211) (lf 14161240211)) (node (lf 3959840811) (lf 116553870278708) (lf 3959840811) (lf 3959840811)) (node (lf 7315726437) (lf 6567779555349635563528) (lf 7315726437) (lf 7315726437)) (node (lf 3424585) (lf 12348915780) (lf 3424585) (lf 3424585))) (node (node (lf 778273) (lf 138546787188760) (lf 778273) (lf 778273)) (node (lf 7181393995) (lf 115461539487826) (lf 7181393995) (lf 7181393995)) (node (lf 17181819112) (lf 909828289194442764) (lf 17181819112) (lf 17181819112)) (node (lf 1008895936393117712) (lf 1098993765584830546) (lf 1008895936393117712) (lf 1008895936393117712)))) (node (node (node (lf 9463472261) (lf 927848737299611694) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335497) (lf 837761893560385576) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327672045589) (lf 105014501081126) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315739) (lf 101166076493860) (lf 16846315739) (lf 16846315739))) (node (node (lf 702640716170477700) (lf 702640708586242064) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288702993) (lf 8265069181109560524844) (lf 3288702993) (lf 3288702993)) (node (lf 121510733455517) (lf 108864469598278) (lf 121510733455517) (lf 121510733455517)) (node (lf 3293461) (lf 97861903990832) (lf 3293461) (lf 3293461))) (node (node (lf 116558232961156) (lf 8043744265628499492880) (lf 116558232961156) (lf 116558232961156)) (node (lf 368669) (lf 1135030259721961524) (lf 368669) (lf 368669)) (node (lf 7047274567) (lf 74772159791112) (lf 7047274567) (lf 7047274567)) (node (lf 3490139) (lf 120958627971164) (lf 3490139) (lf 3490139))) (node (node (lf 2214830097) (lf 8043537106642709839900) (lf 2214830097) (lf 2214830097)) (node (lf 6241738765) (lf 891817738707189768) (lf 6241738765) (lf 6241738765)) (node (lf 16309182643) (lf 945832893065330700) (lf 16309182643) (lf 16309182643)) (lf 113260637044760))) (node (node (node (lf 13355835527) (lf 136352529055796) (lf 13355835527) (lf 13355835527)) (node (lf 96218878664843) (lf 981877083783888936) (lf 96218878664843) (lf 96218878664843)) (node (lf 14430134471) (lf 105015306240048) (lf 14430134471) (lf 14430134471)) (node (lf 140754468946140) (lf 1098968476817391652) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 11745222791) (lf 8264843985735028801552) (lf 11745222791) (lf 11745222791)) (node (lf 1089973376418857106) (lf 1135002771930906670) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 778319) (lf 1044950575089516626) (lf 778319) (lf 778319)) (node (lf 3162407) (lf 108857020432432) (lf 3162407) (lf 3162407))) (node (node (lf 1261025489527668744) (lf 1134992876326060056) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1663171) (lf 981902372551442504) (lf 1663171) (lf 1663171)) (node (lf 108807751456828358694338600) (lf 945830694041976840) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342697) (lf 115455969345604) (lf 3342697) (lf 3342697))) (node (node (lf 417827) (lf 783712100559470620) (lf 417827) (lf 417827)) (node (lf 100949364644900102929432590) (lf 105012756250636) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104664576213) (lf 945837291111579668) (lf 139104664576213) (lf 139104664576213)) (lf 878301993364799516))) (node (node (node (lf 92918464454789) (lf 113262784528456) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926403964941) (lf 7600842279266732589100) (lf 59926403964941) (lf 59926403964941)) (node (lf 104576584825608357357961290) (lf 990896933328093234) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2023615) (lf 1098969576328691750) (lf 2023615) (lf 2023615))) (node (node (lf 87970662170760) (lf 8264916043329066860560) (lf 87970662170760) (lf 87970662170760)) (node (lf 101717107957927) (lf 9150548926545760272430) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892581) (lf 828739306377019400) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 1098979476094484530) (lf 3350935) (lf 3350935))) (node (node (lf 1946378261) (lf 95661001654296) (lf 1946378261) (lf 1946378261)) (node (lf 44535120453701) (lf 8265123242996786741326) (lf 44535120453701) (lf 44535120453701)) (node (lf 1126030764498567338) (lf 990866692060708872) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3416479) (lf 945866977925791818) (lf 3416479) (lf 3416479))) (node (node (lf 1026913085091496068) (lf 954848888547246108) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436416017) (lf 860285395295158292) (lf 5436416017) (lf 5436416017)) (node (lf 16712130791) (lf 1098959680724041748) (lf 16712130791) (lf 16712130791)) (lf 878301994170105896))))) (node (node (node (node (node (lf 155659) (lf 963877533915988008) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 7896134290838605381660) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033618231379) (lf 909808494965243924) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781975) (lf 8117477200926966628372) (lf 16577781975) (lf 16577781975))) (node (node (lf 92368641532038) (lf 123158389325896) (lf 92368641532038) (lf 92368641532038)) (node (lf 7315267629) (lf 9297942734051098345516) (lf 7315267629) (lf 7315267629)) (node (lf 121510733373595) (lf 12348809284) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067577) (lf 9002920926362240368678) (lf 8658067577) (lf 8658067577))) (node (node (lf 3422724115) (lf 783705504831881232) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 9298276001523035996206) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925351) (lf 630578721870413832) (lf 1925351) (lf 1925351)) (node (lf 3506497) (lf 990889780731052082) (lf 3506497) (lf 3506497))) (node (node (lf 121506572230797) (lf 1116988373152940056) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259986953) (lf 9150566961834990714964) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 666609717912698892) (lf 1957999) (lf 1957999)) (node (lf 13086654499) (lf 945866979670638666) (lf 13086654499) (lf 13086654499)))) (node (node (node (lf 7158066364012550996100) (lf 1008913530458210348) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 8264916056523206393896) (lf 57727112241189) (lf 57727112241189)) (node (lf 8929206032956583854226) (lf 891817740586237988) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 17249018089) (lf 891802890870849572) (lf 17249018089) (lf 17249018089))) (node (node (lf 1155085) (lf 1008923975214694486) (lf 1155085) (lf 1155085)) (node (lf 11142328842871013425166) (lf 7600896322462261133356) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 6510321749) (lf 115461539381316) (lf 6510321749) (lf 6510321749)) (node (lf 3285391) (lf 101166478917674) (lf 3285391) (lf 3285391))) (node (node (lf 46731190542357) (lf 1116971880478736400) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126004372998078618) (lf 1008919572671742004) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315693637) (lf 9002749773083725561864) (lf 7315693637) (lf 7315693637)) (node (lf 3457359) (lf 1044943977549987910) (lf 3457359) (lf 3457359))) (node (node (lf 1319063) (lf 1117009263874179096) (lf 1319063) (lf 1319063)) (node (lf 1053955576127045770) (lf 860268901815189512) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1990771) (lf 909804095509397516) (lf 1990771) (lf 1990771)) (lf 107213658325016))) (node (node (node (lf 11074183301) (lf 1135014320159031342) (lf 11074183301) (lf 11074183301)) (node (lf 128104447385737) (lf 981877083783725096) (lf 128104447385737) (lf 128104447385737)) (node (lf 134705007206611) (lf 105014769352746) (lf 134705007206611) (lf 134705007206611)) (node (lf 2072701) (lf 90167201792036) (lf 2072701) (lf 2072701))) (node (node (lf 1171471) (lf 963849490866044944) (lf 1171471) (lf 1171471)) (node (lf 63225878470707) (lf 9150566939844758159404) (lf 63225878470707) (lf 63225878470707)) (node (lf 139103053717661) (lf 108858899685446) (lf 139103053717661) (lf 139103053717661)) (node (lf 3522841) (lf 115461069619248) (lf 3522841) (lf 3522841))) (node (node (lf 5838675991) (lf 9298140877041540218896) (lf 5838675991) (lf 5838675991)) (node (lf 1564859) (lf 9150512904345811009594) (lf 1564859) (lf 1564859)) (node (lf 15638257863) (lf 101164197117960) (lf 15638257863) (lf 15638257863)) (node (lf 3440993) (lf 1098987168514752580) (lf 3440993) (lf 3440993))) (node (node (lf 6509830169) (lf 774704901304713244) (lf 6509830169) (lf 6509830169)) (node (lf 7315628113) (lf 1044909887320743944) (lf 7315628113) (lf 7315628113)) (node (lf 68727597867093) (lf 990868891083964428) (lf 68727597867093) (lf 68727597867093)) (lf 117660831105048))) (node (node (node (lf 1122313) (lf 981891933365026870) (lf 1122313) (lf 1122313)) (node (lf 8633913991695816810658) (lf 8265096200508301541416) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16577650839) (lf 12818448432) (lf 16577650839) (lf 16577650839)) (node (lf 974943) (lf 91266713255974) (lf 974943) (lf 974943))) (node (node (lf 26939175854089) (lf 756683905725431824) (lf 26939175854089) (lf 26939175854089)) (node (lf 29140480991253) (lf 9297978763947629002798) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843297) (lf 1044956066809110620) (lf 1843297) (lf 1843297)) (node (lf 3359023) (lf 111057922768944) (lf 3359023) (lf 3359023))) (node (node (lf 85232590957988797898440714) (lf 783720896249823256) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 47834058006599) (lf 1117015860944044104) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712016041) (lf 891787498379329544) (lf 16712016041) (lf 16712016041)) (node (lf 3178869) (lf 134148204101700) (lf 3178869) (lf 3178869))) (node (node (lf 1351717) (lf 9297942725255005323292) (lf 1351717) (lf 1351717)) (node (lf 999912930287337614) (lf 945860934504169484) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1135043461982863588) (lf 801722102901522452) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 927848736091652124)))) (node (node (node (node (lf 1204357) (lf 878297596391964716) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 9298140883638609985564) (lf 100617059377319) (lf 100617059377319)) (node (lf 102158438002440724053245970) (lf 1044940126843371540) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2039929) (lf 1098959680724140052) (lf 2039929) (lf 2039929))) (node (node (lf 5033287691) (lf 954876383787122766) (lf 5033287691) (lf 5033287691)) (node (lf 59926403915789) (lf 927836086473228332) (lf 59926403915789) (lf 59926403915789)) (node (lf 8191345281055680184474) (lf 12348809296) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056889) (lf 9002956955159259398182) (lf 1056889) (lf 1056889))) (node (node (lf 10134659219) (lf 837748699420852240) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 102259413696564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990891) (lf 666607516205088776) (lf 1990891) (lf 1990891)) (node (lf 3195205) (lf 1098976173398786098) (lf 3195205) (lf 3195205))) (node (node (lf 121506572181645) (lf 113254932578328) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729796874249) (lf 9298276029010826690656) (lf 57729796874249) (lf 57729796874249)) (node (lf 1958119) (lf 738667311950757900) (lf 1958119) (lf 1958119)) (node (lf 878294295977984016) (lf 990907372917112912) (lf 878294295977984016) (lf 878294295977984016)))) (node (node (node (lf 2483101701) (lf 1135014320024813612) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 6715398561528040243240) (lf 26940786647049) (lf 26940786647049)) (node (lf 64327672045651) (lf 990896932388569124) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615707) (lf 828760198977306660) (lf 8389615707) (lf 8389615707))) (node (node (lf 86321394720907) (lf 1008926174237950042) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664260774) (lf 954857684640268332) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8389369941) (lf 127556167467076) (lf 8389369941) (lf 8389369941)) (node (lf 3326217) (lf 990885382684442666) (lf 3326217) (lf 3326217))) (node (node (lf 83418980840616371454885892) (lf 8265069165716397735952) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 483373) (lf 1117009263874179124) (lf 483373) (lf 483373)) (node (lf 6778560549) (lf 747672310303211528) (lf 6778560549) (lf 6778560549)) (node (lf 3162451) (lf 111063023321162) (lf 3162451) (lf 3162451))) (node (node (lf 1269903) (lf 6346436651858344083484) (lf 1269903) (lf 1269903)) (node (lf 6241787979) (lf 860280996443275272) (lf 6241787979) (lf 6241787979)) (node (lf 16577896691) (lf 1098955282677530636) (lf 16577896691) (lf 16577896691)) (lf 107214061027352))) (node (node (node (lf 4764803079) (lf 13086818356) (lf 4764803079) (lf 4764803079)) (node (lf 1044928033423917192) (lf 819747495990444072) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14832803989) (lf 909832139498405930) (lf 14832803989) (lf 14832803989)) (node (lf 8389566557) (lf 8117477209723059650596) (lf 8389566557) (lf 8389566557))) (node (node (lf 5301985295) (lf 702640710196887568) (lf 5301985295) (lf 5301985295)) (node (lf 102816619585683) (lf 819750793317351470) (lf 102816619585683) (lf 102816619585683)) (node (lf 1135030266232520860) (lf 990902975072010314) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3522847) (lf 111055641018416) (lf 3522847) (lf 3522847))) (node (node (lf 12282159239) (lf 756690501989793816) (lf 12282159239) (lf 12282159239)) (node (lf 175930450772000) (lf 963883575726948424) (lf 175930450772000) (lf 175930450772000)) (node (lf 16577781959) (lf 945857085945036808) (lf 16577781959) (lf 16577781959)) (node (lf 3539297) (lf 111057922768964) (lf 3539297) (lf 3539297))) (node (node (lf 10805813393) (lf 7600833263271384809500) (lf 10805813393) (lf 10805813393)) (node (lf 6241689613) (lf 860268902083624972) (lf 6241689613) (lf 6241689613)) (node (lf 112434676557187077582389332) (lf 828752501322055700) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 136352529055768))) (node (node (node (lf 40133852209157) (lf 107214866546746) (lf 40133852209157) (lf 40133852209157)) (node (lf 1417261) (lf 9298140890235679752232) (lf 1417261) (lf 1417261)) (node (lf 16711950551) (lf 12818677808) (lf 16711950551) (lf 16711950551)) (node (lf 2105583) (lf 101166210482214) (lf 2105583) (lf 2105583))) (node (node (lf 82209907429036952849072136) (lf 9297915697060171284496) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7852171301) (lf 1116988373153153070) (lf 7852171301) (lf 7852171301)) (node (lf 106390194929471084095471648) (lf 127556167499880) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3162419) (lf 7248412720) (lf 3162419) (lf 3162419))) (node (node (lf 12550627475) (lf 927836086473162776) (lf 12550627475) (lf 12550627475)) (node (lf 98531217785703672605851654) (lf 8043735292514105196622) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742763) (lf 909801898767892488) (lf 7315742763) (lf 7315742763)) (node (lf 3375481) (lf 1044943972181082182) (lf 3375481) (lf 3375481))) (node (node (lf 88255274414891845003001860) (lf 927827290380206108) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436465225) (lf 105012756578316) (lf 5436465225) (lf 5436465225)) (node (lf 1135043461982748884) (lf 945857086750343188) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 1008913529384468508)))) (node (node (node (node (lf 1204359) (lf 878301994438541356) (lf 1204359) (lf 1204359)) (node (lf 6715398561535624495238) (lf 774711498374479912) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 133605092925651) (lf 1098983322371915796) (lf 133605092925651) (lf 133605092925651)) (node (lf 1693423836756607080) (lf 828753601907441700) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 10403029131) (lf 1117005970372755534) (lf 10403029131) (lf 10403029131)) (node (lf 11611226276) (lf 1116987273641361452) (lf 11611226276) (lf 11611226276)) (node (lf 1810525) (lf 127555697705055) (lf 1810525) (lf 1810525)) (node (lf 17249050849) (lf 101166478655530) (lf 17249050849) (lf 17249050849))) (node (node (lf 12013723795) (lf 1008885487811067920) (lf 12013723795) (lf 12013723795)) (node (lf 16644513974) (lf 1116994970222805044) (lf 16644513974) (lf 16644513974)) (node (lf 1597603) (lf 9002677715489687502856) (lf 1597603) (lf 1597603)) (node (lf 3162439) (lf 115461069619268) (lf 3162439) (lf 3162439))) (node (node (lf 990878240020267148) (lf 113254932742168) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6107553867) (lf 12818571312) (lf 6107553867) (lf 6107553867)) (node (lf 16040911023) (lf 990868890009862156) (lf 16040911023) (lf 16040911023)) (node (lf 927848735286345744) (lf 1099005860212703312) (lf 927848735286345744) (lf 927848735286345744)))) (node (node (node (lf 2483200005) (lf 837765199141748782) (lf 2483200005) (lf 2483200005)) (node (lf 101716168335525) (lf 8264925063722461151272) (lf 101716168335525) (lf 101716168335525)) (node (lf 64327135158293) (lf 1098983323445657636) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599019) (lf 891813892295540772) (lf 16980599019) (lf 16980599019))) (node (node (lf 95117487743109) (lf 1117015865977405536) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719401) (lf 1116987273641525292) (lf 3288719401) (lf 3288719401)) (node (lf 139103322218715) (lf 134153237332036) (lf 139103322218715) (lf 139103322218715)) (node (lf 3457297) (lf 93465736773674) (lf 3457297) (lf 3457297))) (node (node (lf 85771907383428) (lf 8043735258429244735504) (lf 85771907383428) (lf 85771907383428)) (node (lf 434221) (lf 1117012562409111604) (lf 434221) (lf 434221)) (node (lf 134155989721252) (lf 101164196954120) (lf 134155989721252) (lf 134155989721252)) (node (lf 3359063) (lf 134152767570000) (lf 3359063) (lf 3359063))) (node (node (lf 1564815) (lf 7600815248872875294748) (lf 1564815) (lf 1564815)) (node (lf 7315480645) (lf 105015709597704) (lf 7315480645) (lf 7315480645)) (node (lf 16577880275) (lf 8117477196528920117260) (lf 16577880275) (lf 16577880275)) (lf 107214597963800))) (node (node (node (lf 11208302727) (lf 119859854393396) (lf 11208302727) (lf 11208302727)) (node (lf 90068884478223274941366282) (lf 9297996775047603634216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12617996332616565440534) (lf 105014769844266) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1153060609606975708) (lf 90167201890340) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 13892722831) (lf 7600761199080276983824) (lf 13892722831) (lf 13892722831)) (node (lf 837769598262853778) (lf 954858784151732270) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 794719) (lf 1098989372571549770) (lf 794719) (lf 794719)) (node (lf 3260709) (lf 127550328700976) (lf 3260709) (lf 3260709))) (node (node (lf 10330320810210796666888) (lf 981870486713761816) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 614467) (lf 981901273039798344) (lf 614467) (lf 614467)) (node (lf 13282196222757368004680) (lf 891787497708224520) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3342691) (lf 127550328799300) (lf 3342691) (lf 3342691))) (node (node (lf 303139) (lf 8264916049926136627228) (lf 303139) (lf 303139)) (node (lf 1695823) (lf 105012756086796) (lf 1695823) (lf 1695823)) (node (lf 112434676557187076642734132) (lf 101165002260500) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 783715955829489692))) (node (node (node (lf 40134926082057) (lf 1008913531397734458) (lf 40134926082057) (lf 40134926082057)) (node (lf 3020251173) (lf 6715398563727063498796) (lf 3020251173) (lf 3020251173)) (node (lf 16644833494) (lf 105015306387506) (lf 16644833494) (lf 16644833494)) (node (lf 2056431) (lf 990883183661187110) (lf 2056431) (lf 2056431))) (node (node (lf 720655664502898824) (lf 6862963493724590800912) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 30239992635415) (lf 9298086850338686091310) (lf 30239992635415) (lf 30239992635415)) (node (lf 1153045214564941984) (lf 134148204101727) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3506487) (lf 120953527566384) (lf 3506487) (lf 3506487))) (node (node (lf 14698373275) (lf 1008900880973791256) (lf 14698373275) (lf 14698373275)) (node (lf 963883583311200390) (lf 8265105228598277226574) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846250187) (lf 8117513223126915891208) (lf 16846250187) (lf 16846250187)) (node (lf 3539321) (lf 990900776921169990) (lf 3539321) (lf 3539321))) (node (node (lf 774711505958748292) (lf 1134992876326256668) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 44535523123217) (lf 860278798225293332) (lf 44535523123217) (lf 44535523123217)) (node (lf 7986896951) (lf 945837291111743508) (lf 7986896951) (lf 7986896951)) (lf 774711505823563816)))) (node (node (node (node (lf 1335435) (lf 954870334929666092) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 7600833269868454576168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605092909203) (lf 860285396368900132) (lf 133605092909203) (lf 133605092909203)) (node (lf 17249018101) (lf 765702101975515172) (lf 17249018101) (lf 17249018101))) (node (node (lf 13624270987) (lf 981901280086278228) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 7822239236948668891180) (lf 1433647) (lf 1433647)) (node (lf 6241869909) (lf 108858027065412) (lf 6241869909) (lf 6241869909)) (node (lf 3162371) (lf 93465736511530) (lf 3162371) (lf 3162371))) (node (node (lf 14161436819) (lf 9297996761853464100880) (lf 14161436819) (lf 14161436819)) (node (lf 8254873651) (lf 123151745351732) (lf 8254873651) (lf 8254873651)) (node (lf 7852597349) (lf 828752500516749320) (lf 7852597349) (lf 7852597349)) (node (lf 3391821) (lf 134152767569988) (lf 3391821) (lf 3391821))) (node (node (lf 188431) (lf 963883575726948376) (lf 188431) (lf 188431)) (node (lf 129207314800843) (lf 127556167467103) (lf 129207314800843) (lf 129207314800843)) (node (lf 1949928) (lf 101164465651724) (lf 1949928) (lf 1949928)) (node (lf 1008913528579162128) (lf 1098999263142969436) (lf 1008913528579162128) (lf 1008913528579162128)))) (node (node (node (lf 10000343173) (lf 954870335063883822) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160359) (lf 92363808997416) (lf 128105521160359) (lf 128105521160359)) (node (lf 64327135043605) (lf 945860936248999974) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315707) (lf 1098979475154960420) (lf 16846315707) (lf 16846315707))) (node (node (lf 774698310208405636) (lf 774698303697911824) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288670225) (lf 9150512896649229615148) (lf 3288670225) (lf 3288670225)) (node (lf 139103053766813) (lf 945864786217418822) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326229) (lf 12348588080) (lf 3326229) (lf 3326229))) (node (node (lf 954848892909928580) (lf 8265105194513416765456) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1024045) (lf 1135043453861691444) (lf 1024045) (lf 1024045)) (node (lf 7047274535) (lf 990866690986606600) (lf 7047274535) (lf 7047274535)) (node (lf 3539291) (lf 134152767570028) (lf 3539291) (lf 3539291))) (node (node (lf 270365) (lf 8264898035527627112476) (lf 270365) (lf 270365)) (node (lf 7315480589) (lf 891787499385962504) (lf 7315480589) (lf 7315480589)) (node (lf 9224480056519836713138) (lf 990868890010124300) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 113262784528408))) (node (node (node (lf 11208417415) (lf 138551552344116) (lf 11208417415) (lf 11208417415)) (node (lf 129204361732267) (lf 1008898681950765096) (lf 129204361732267) (lf 129204361732267)) (node (lf 16577650899) (lf 12819300400) (lf 16577650899) (lf 16577650899)) (node (lf 139105000128732) (lf 101166210220070) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 13892706439) (lf 9150287701274697891856) (lf 13892706439) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 819750794525327406) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1843423) (lf 1044950569250971730) (lf 1843423) (lf 1843423)) (node (lf 3211559) (lf 990900775847247920) (lf 3211559) (lf 3211559))) (node (node (lf 1269787) (lf 774711497837576216) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 1008923970718318664) (lf 1728707) (lf 1728707)) (node (lf 16712016103) (lf 990866690986770440) (lf 16712016103) (lf 16712016103)) (node (lf 3244397) (lf 1098993765584617540) (lf 3244397) (lf 3244397))) (node (node (lf 1351843) (lf 6715398554930970476572) (lf 1351843) (lf 1351843)) (node (lf 131405532717255) (lf 76972189843468) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104933028069) (lf 990873288056373268) (lf 139104933028069) (lf 139104933028069)) (lf 878304192388087836))) (node (node (node (lf 756683911430455428) (lf 116561319460936) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3288703013) (lf 7822203208151649861676) (lf 3288703013) (lf 3288703013)) (node (lf 104576584825608357357895706) (lf 1044940128856637490) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1958111) (lf 8560181054193896308774) (lf 1958111) (lf 1958111))) (node (node (lf 87970662154376) (lf 9150359758868735950864) (lf 87970662154376) (lf 87970662154376)) (node (lf 101717107957911) (lf 9298122879135705120814) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925349) (lf 630578719186059272) (lf 1925349) (lf 1925349)) (node (lf 3375425) (lf 945853783786160178) (lf 3375425) (lf 3375425))) (node (node (lf 2214830101) (lf 819750793317302296) (lf 2214830101) (lf 2214830101)) (node (lf 57729259987013) (lf 9150566958536455831630) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389501035) (lf 9003001974662858768392) (lf 8389501035) (lf 8389501035)) (node (lf 3359103) (lf 990902974870585418) (lf 3359103) (lf 3359103))) (node (node (lf 1026915284114751620) (lf 963856087936204828) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6510223377) (lf 105015709696020) (lf 6510223377) (lf 6510223377)) (node (lf 16712130775) (lf 8117459186528457113620) (lf 16712130775) (lf 16712130775)) (lf 878304193193394216))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008913530189774888) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 8043708243428550230044) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 63227757748243) (lf 105013293219860) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577781943) (lf 9002920916466635718676) (lf 16577781943) (lf 16577781943))) (node (node (lf 92368641532036) (lf 136352529055816) (lf 92368641532036) (lf 92368641532036)) (node (lf 59926672416781) (lf 819749693805723692) (lf 59926672416781) (lf 59926672416781)) (node (lf 138003407855819) (lf 108864470450246) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067553) (lf 91266713518118) (lf 8658067553) (lf 8658067553))) (node (node (lf 5570207763) (lf 7600842263873569800208) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 837769590141796404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990887) (lf 6051198663690790535176) (lf 1990887) (lf 1990887)) (node (lf 3522881) (lf 97863783284786) (lf 3522881) (lf 3522881))) (node (node (lf 88521223348365) (lf 1135002771930857496) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729796874309) (lf 8265123247394833252438) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960527) (lf 738667307924226060) (lf 7449960527) (lf 7449960527)) (node (lf 13086818339) (lf 9002956974950468698186) (lf 13086818339) (lf 13086818339)))) (node (node (node (lf 1089541) (lf 1116987276527599660) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 9150359772062875484200) (lf 26940786663433) (lf 26940786663433)) (node (lf 8929206034056095482002) (lf 909832139095752740) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249018041) (lf 90165322580004) (lf 17249018041) (lf 17249018041))) (node (node (lf 1946296333) (lf 1008923977362178134) (lf 1946296333) (lf 1946296333)) (node (lf 96218744414351) (lf 8043618180232095678508) (lf 96218744414351) (lf 96218744414351)) (node (lf 8389402717) (lf 115455096930372) (lf 8389402717) (lf 8389402717)) (node (lf 3293443) (lf 101166479147050) (lf 3293443) (lf 3293443))) (node (node (lf 46732801155093) (lf 1134986279256653840) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126004372998013082) (lf 1117005965339246644) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7315693605) (lf 747672308155727880) (lf 7315693605) (lf 7315693605)) (node (lf 3490127) (lf 108864000065606) (lf 3490127) (lf 3490127))) (node (node (lf 1319055) (lf 1008926169741606936) (lf 1319055) (lf 1319055)) (node (lf 1053962173196812426) (lf 860277697908342792) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7852679251) (lf 76971183210508) (lf 7852679251) (lf 7852679251)) (lf 94568939094040))) (node (node (node (lf 738671712145571973) (lf 107214597963828) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 128105521160329) (lf 1008898681950601256) (lf 128105521160329) (lf 128105521160329)) (node (lf 121510330785941) (lf 860285396771553322) (lf 121510330785941) (lf 121510330785941)) (node (lf 8658067573) (lf 1098968476817063972) (lf 8658067573) (lf 8658067573))) (node (node (lf 3154255887) (lf 1134986279256260624) (lf 3154255887) (lf 3154255887)) (node (lf 63225878437907) (lf 9150593961442522431532) (lf 63225878437907) (lf 63225878437907)) (node (lf 1135030266232520916) (lf 1098987173548294214) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3277083) (lf 12348915760) (lf 3277083) (lf 3277083))) (node (node (lf 5838921751) (lf 9150593946049359642640) (lf 5838921751) (lf 5838921751)) (node (lf 1564855) (lf 9150593969139103825978) (lf 1564855) (lf 1564855)) (node (lf 15638257831) (lf 891813890416492552) (lf 15638257831) (lf 15638257831)) (node (lf 3473761) (lf 111056043720772) (lf 3473761) (lf 3473761))) (node (node (lf 270353) (lf 6715389547731715719196) (lf 270353) (lf 270353)) (node (lf 6241787917) (lf 105012488142856) (lf 6241787917) (lf 6241787917)) (node (lf 68727597867061) (lf 9003001976861882023948) (lf 68727597867061) (lf 68727597867061)) (lf 119859854393368))) (node (node (node (lf 22541666164743) (lf 1008913531129298998) (lf 22541666164743) (lf 22541666164743)) (node (lf 8633859947400709554314) (lf 9298113868637915480104) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9076798001593970114710) (lf 14965932080) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093889000144529899614) (lf 8560090982201348735014) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 26939175837705) (lf 756683907067609104) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987412517) (lf 7822257252446690033710) (lf 64324987412517) (lf 64324987412517)) (node (lf 12987084341976450695248) (lf 120959097733212) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3440943) (lf 115454224498736) (lf 3440943) (lf 3440943))) (node (node (lf 10537361555) (lf 94561490010136) (lf 10537361555) (lf 10537361555)) (node (lf 56630151028807) (lf 1135030259721961544) (lf 56630151028807) (lf 56630151028807)) (node (lf 1117020816129425576) (lf 8560181037701221892104) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3277173) (lf 909835981749305414) (lf 3277173) (lf 3277173))) (node (node (lf 88253503491431971867082756) (lf 819740897712701468) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1071978770998050958) (lf 945832893937762316) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135043461982863572) (lf 101165002424340) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 954870333855924252)))) (node (node (node (node (lf 1335429) (lf 94568939159596) (lf 1335429) (lf 1335429)) (node (lf 100616656707719) (lf 9150593952646429409308) (lf 100616656707719) (lf 100616656707719)) (node (lf 102158438020455122562727954) (lf 1044916484390510612) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1693423836756623476) (lf 990873289130475540) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 5033385995) (lf 963883583041880142) (lf 5033385995) (lf 5033385995)) (node (lf 7315234829) (lf 954857684640104492) (lf 7315234829) (lf 7315234829)) (node (lf 9224371956933029675162) (lf 115461540216914) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056865) (lf 990883184735125542) (lf 1056865) (lf 1056865))) (node (node (lf 10403094675) (lf 79169669464080) (lf 10403094675) (lf 10403094675)) (node (lf 136901614297257) (lf 954865381221548084) (lf 136901614297257) (lf 136901614297257)) (node (lf 1925315) (lf 7748299118475156291592) (lf 1925315) (lf 1925315)) (node (lf 3260741) (lf 108863999754308) (lf 3260741) (lf 3260741))) (node (node (lf 720662262378037388) (lf 117653515960344) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12101424440460528091144) (lf 105012488036360) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1958095) (lf 101164465389580) (lf 1958095) (lf 1958095)) (node (lf 107212047810576) (lf 115455969345616) (lf 107212047810576) (lf 107212047810576)))) (node (node (node (lf 4630585349) (lf 95668450787374) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128485) (lf 6862972514117985091624) (lf 57727649128485) (lf 57727649128485)) (node (lf 51132995624981) (lf 1044940127917113380) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615675) (lf 7305712384087305895972) (lf 8389615675) (lf 8389615675))) (node (node (lf 95117487743115) (lf 1008926176385433690) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664260750) (lf 963864884029227052) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6241820701) (lf 127550328922180) (lf 6241820701) (lf 6241820701)) (node (lf 3178765) (lf 93465736675370) (lf 3178765) (lf 3178765))) (node (node (lf 83418980840616371656237060) (lf 9150512881256066826256) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 483357) (lf 1135023662652096564) (lf 483357) (lf 483357)) (node (lf 16443580645) (lf 8560036922513145774088) (lf 16443580645) (lf 16443580645)) (node (lf 3195219) (lf 1098989372101787722) (lf 3195219) (lf 3195219))) (node (node (lf 1564827) (lf 6420223628153316507676) (lf 1564827) (lf 1564827)) (node (lf 7315529803) (lf 765686709819359240) (lf 7315529803) (lf 7315529803)) (node (lf 16846332147) (lf 8117459182130410602508) (lf 16846332147) (lf 16846332147)) (lf 10939170840))) (node (node (node (lf 4765048839) (lf 113262784528436) (lf 4765048839) (lf 4765048839)) (node (lf 1044936279962468488) (lf 8264961092519480180776) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16443416725) (lf 105014769614890) (lf 16443416725) (lf 16443416725)) (node (lf 8389501021) (lf 909817291930681380) (lf 8389501021) (lf 8389501021))) (node (node (lf 9731956875) (lf 6715317483540607893520) (lf 9731956875) (lf 9731956875)) (node (lf 133603213631667) (lf 837765192095268910) (lf 133603213631667) (lf 133603213631667)) (node (lf 1135028616763703452) (lf 1044946171204460618) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3178789) (lf 5369266224) (lf 3178789) (lf 3178789))) (node (node (lf 14429642887) (lf 774704900767711256) (lf 14429642887) (lf 14429642887)) (node (lf 1597507) (lf 1008919572671742024) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 1044936277747367944) (lf 16577781927) (lf 16577781927)) (node (lf 3162467) (lf 1098989367538040900) (lf 3162467) (lf 3162467))) (node (node (lf 15100813469) (lf 7822194192156302082076) (lf 15100813469) (lf 15100813469)) (node (lf 7315431437) (lf 666609717040283660) (lf 7315431437) (lf 7315431437)) (node (lf 112434676557187077582389300) (lf 738671707312914452) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 138551552344088))) (node (node (node (lf 22541666230281) (lf 927848738104918074) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941055131685) (lf 9298167911833444024360) (lf 26941055131685) (lf 26941055131685)) (node (lf 16711950549) (lf 7248535600) (lf 16711950549) (lf 16711950549)) (node (lf 2105567) (lf 101166210711590) (lf 2105567) (lf 2105567))) (node (node (lf 82209907429036952849055752) (lf 6420241635954756255760) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 7852171285) (lf 1135002771931070510) (lf 7852171285) (lf 7852171285)) (node (lf 12987084341976450596896) (lf 127550597431391) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3195187) (lf 134148203872304) (lf 3195187) (lf 3195187))) (node (node (lf 14698111123) (lf 954857684640038936) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821732469624815622) (lf 8265096221399022469198) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7181262891) (lf 990866690986868744) (lf 7181262891) (lf 7181262891)) (node (lf 3424633) (lf 108858899562566) (lf 3424633) (lf 3424633))) (node (node (lf 88255274414894044026257412) (lf 954848888547082268) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6510223439) (lf 76973062479884) (lf 6510223439) (lf 6510223439)) (node (lf 2023543) (lf 101165002752020) (lf 2023543) (lf 2023543)) (lf 1116999920441557020)))) (node (node (node (node (lf 1335431) (lf 837764099630121004) (lf 1335431) (lf 1335431)) (node (lf 8486322024707362447522) (lf 6715389554328785485864) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 118211795902611) (lf 860278799299035172) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905775554793) (lf 747687703466000420) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11476770955) (lf 1135020366734786638) (lf 11476770955) (lf 11476770955)) (node (lf 95119165653132) (lf 1135001672419278892) (lf 95119165653132) (lf 95119165653132)) (node (lf 6510321755) (lf 12819300460) (lf 6510321755) (lf 6510321755)) (node (lf 2105593) (lf 93463052156970) (lf 2105593) (lf 2105593))) (node (node (lf 14161207443) (lf 1116971880478572560) (lf 14161207443) (lf 14161207443)) (node (lf 136351858475176) (lf 1135009369000722484) (lf 136351858475176) (lf 136351858475176)) (node (lf 8929278100447367282850) (lf 6125057697579801018376) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211591) (lf 120958627840068) (lf 3211591) (lf 3211591))) (node (node (lf 990879889489035404) (lf 116553870278680) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 7181295691) (lf 12819300447) (lf 7181295691) (lf 7181295691)) (node (lf 16040714415) (lf 76973062094860) (lf 16040714415) (lf 16040714415)) (node (lf 954852740864573456) (lf 134148204101712) (lf 954852740864573456) (lf 954852740864573456)))) (node (node (node (lf 4630683653) (lf 878304193596047406) (lf 4630683653) (lf 4630683653)) (node (lf 92919941079177) (lf 9297942731852075089960) (lf 92919941079177) (lf 92919941079177)) (node (lf 64327672045637) (lf 860285396503117862) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980599003) (lf 101166076264484) (lf 16980599003) (lf 16980599003))) (node (node (lf 95118293082253) (lf 1135030264486920288) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719377) (lf 1135001672419442732) (lf 3288719377) (lf 3288719377)) (node (lf 123709890977949) (lf 134148203995204) (lf 123709890977949) (lf 123709890977949)) (node (lf 3178773) (lf 101167015542832) (lf 3178773) (lf 3178773))) (node (node (lf 954848892909928580) (lf 9150539902853831098384) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 434205) (lf 1135026961187029044) (lf 434205) (lf 434205)) (node (lf 1892455) (lf 74771354484744) (lf 1892455) (lf 1892455)) (node (lf 3424599) (lf 990907379091210322) (lf 3424599) (lf 3424599))) (node (node (lf 8191210140627507527822) (lf 7822176177757792567324) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5033730061) (lf 105012487815176) (lf 5033730061) (lf 5033730061)) (node (lf 16846315731) (lf 909804097791148044) (lf 16846315731) (lf 16846315731)) (lf 10939334680))) (node (node (node (lf 13355786375) (lf 123158389325876) (lf 13355786375) (lf 13355786375)) (node (lf 90068884532266470469812234) (lf 927833887450136616) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12618104422856248672278) (lf 93465736896554) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140754468946164) (lf 1098968476817162276) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 11745222795) (lf 7822122127965194256400) (lf 11745222795) (lf 11745222795)) (node (lf 1089973376620322978) (lf 1008901980485484590) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 778331) (lf 115461539381328) (lf 778331) (lf 778331)) (node (lf 3309861) (lf 7248314416) (lf 3309861) (lf 3309861))) (node (node (lf 1261025489527685140) (lf 1008892084880637976) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 680003) (lf 1117009263874179144) (lf 680003) (lf 680003)) (node (lf 13282196222757368004648) (lf 909801896486141960) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3178857) (lf 7248412740) (lf 3178857) (lf 3178857))) (node (node (lf 319523) (lf 9150359765465805717532) (lf 319523) (lf 319523)) (node (lf 44535523139655) (lf 860285394758287372) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104933028083) (lf 81368424251412) (lf 139104933028083) (lf 139104933028083)) (lf 878297595318222876))) (node (node (node (lf 79791760605864921497911300) (lf 1116999922454822970) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403964965) (lf 6862972516317008347180) (lf 59926403964965) (lf 59926403964965)) (node (lf 16644833492) (lf 891817741525762098) (lf 16644833492) (lf 16644833492)) (node (lf 2056383) (lf 1044926379994939430) (lf 2056383) (lf 2056383))) (node (node (lf 79724123619464) (lf 774698305577123856) (lf 79724123619464) (lf 79724123619464)) (node (lf 1396180759362289686) (lf 9150539919346505515054) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 942187) (lf 5460866824533992112136) (lf 942187) (lf 942187)) (node (lf 3522871) (lf 1098999263142838320) (lf 3522871) (lf 3522871))) (node (node (lf 8043618171440365453450) (lf 1116987273641295896) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1035941177349128326) (lf 9150548944137946316878) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250155) (lf 945830695786921992) (lf 16846250155) (lf 16846250155)) (node (lf 3187075) (lf 9003002008747719229510) (lf 3187075) (lf 3187075))) (node (node (lf 1026915284316102818) (lf 8264979100320919928860) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 53331750412305) (lf 860280997248581652) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986667575) (lf 990873288056537108) (lf 7986667575) (lf 7986667575)) (lf 774711499381112872)))) (node (node (node (node (lf 1597579) (lf 963864889196724268) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 7822194198753371848744) (lf 1384489) (lf 1384489)) (node (lf 8929206034056162730178) (lf 105015709827108) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712114409) (lf 765702103854563364) (lf 16712114409) (lf 16712114409))) (node (node (lf 11476885643) (lf 1117009268907638868) (lf 11476885643) (lf 11476885643)) (node (lf 26941189349415) (lf 7896026213243641315372) (lf 26941189349415) (lf 26941189349415)) (node (lf 8389369947) (lf 111063492804676) (lf 8389369947) (lf 8389369947)) (node (lf 3187075) (lf 101166478819370) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 927820693310603280) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 136347495497780) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258181) (lf 738665111048454152) (lf 7047258181) (lf 7047258181)) (node (lf 3359055) (lf 909835988728627270) (lf 3359055) (lf 3359055))) (node (node (lf 778263) (lf 981897974504865816) (lf 778263) (lf 778263)) (node (lf 120410416439435) (lf 12818677855) (lf 120410416439435) (lf 120410416439435)) (node (lf 2097390) (lf 990893082487259148) (lf 2097390) (lf 2097390)) (lf 1116999919636250640))) (node (node (node (lf 11074084997) (lf 963877534318641198) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402121) (lf 927833887449972776) (lf 128104447402121) (lf 128104447402121)) (node (lf 14832804051) (lf 1044940128051331110) (lf 14832804051) (lf 14832804051)) (node (lf 16846250203) (lf 909817289648930852) (lf 16846250203) (lf 16846250203))) (node (node (lf 774704907479523466) (lf 783705503086870544) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11215841098488869093392) (lf 9150539918246993887276) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 139103322218709) (lf 1044943978019749958) (lf 139103322218709) (lf 139103322218709)) (node (lf 3375385) (lf 108863999754288) (lf 3375385) (lf 3375385))) (node (node (lf 116558702747780) (lf 9150548910053085855760) (lf 116558702747780) (lf 116558702747780)) (node (lf 1024029) (lf 963870381587365942) (lf 1024029) (lf 1024029)) (node (lf 6912794663) (lf 1044909887320358920) (lf 6912794663) (lf 6912794663)) (node (lf 3318163) (lf 108857020432452) (lf 3318163) (lf 3318163))) (node (node (lf 6509830173) (lf 9150341751067296202780) (lf 6509830173) (lf 6509830173)) (node (lf 6241787973) (lf 909832137216704520) (lf 6241787973) (lf 6241787973)) (node (lf 2007157) (lf 76973062357004) (lf 2007157) (lf 2007157)) (lf 116559171977240))) (node (node (node (lf 13355901063) (lf 107214598111286) (lf 13355901063) (lf 13355901063)) (node (lf 102815948431499) (lf 1116985074618269736) (lf 102815948431499) (lf 102815948431499)) (node (lf 14430134423) (lf 12818350128) (lf 14430134423) (lf 14430134423)) (node (lf 140754468896988) (lf 891803990382477350) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 13892968591) (lf 9297861653864642740240) (lf 13892968591) (lf 13892968591)) (node (lf 3557187621) (lf 7600878309163263246382) (lf 3557187621) (lf 3557187621)) (node (lf 1827035) (lf 115461539594322) (lf 1827035) (lf 1827035)) (node (lf 3227943) (lf 1044943972181000240) (lf 3227943) (lf 3227943))) (node (node (lf 3959660571) (lf 783718697226534936) (lf 3959660571) (lf 3959660571)) (node (lf 5704851525) (lf 1117010363385823304) (lf 5704851525) (lf 5704851525)) (node (lf 15638257833) (lf 1044909887320522760) (lf 15638257833) (lf 15638257833)) (node (lf 3342701) (lf 120953527566404) (lf 3342701) (lf 3342701))) (node (node (lf 1368227) (lf 6862972507520915324956) (lf 1368227) (lf 1368227)) (node (lf 113813078204559) (lf 891789698409218060) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905641205973) (lf 1098959680723877908) (lf 136905641205973) (lf 136905641205973)) (lf 89620667236380))) (node (node (node (lf 79174032212100) (lf 117660831105096) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055082509) (lf 7895990184446622285868) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510733439179) (lf 105015306715186) (lf 121510733439179) (lf 121510733439179)) (node (lf 1958079) (lf 909818389563260966) (lf 1958079) (lf 1958079))) (node (node (lf 1204243) (lf 9297933711458680799248) (lf 1204243) (lf 1204243)) (node (lf 135802102669491) (lf 8265123225404600696878) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990885) (lf 7453115184498247565320) (lf 1990885) (lf 1990885)) (node (lf 3408193) (lf 97863783186482) (lf 3408193) (lf 3408193))) (node (node (lf 1946329101) (lf 95662343831576) (lf 1946329101) (lf 1946329101)) (node (lf 40136939708425) (lf 9150593980134220103758) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389501029) (lf 1098953083654602760) (lf 8389501029) (lf 8389501029)) (node (lf 3383707) (lf 111057922818122) (lf 3383707) (lf 3383707))) (node (node (lf 1368103) (lf 1008892084880998428) (lf 1368103) (lf 1368103)) (node (lf 53331750363153) (lf 105013293121556) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130743) (lf 9002902902068126203924) (lf 16712130743) (lf 16712130743)) (lf 107213658587176))))))
set_option maxRecDepth 524288 in
private def p23875 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x135427544e789aa139a274c4d509d1416e0e59062a09b0d1482d50498cea4122823c1df208d410e0f0904ca04f0d1482150158aa240520fec1dd03f907d60ee81f49ff31a3c7fc500f8ade409a805c35b201d400e1ad90028273077409c500186b6402a7f6c3531fd93ece26f900083ef0d240fb4fad897a3eca156c349055907ee0ee81fa87d7138c1f5426383c2098a133c1e104cd09960f082648917137c24543a986b60ea21d1c35b07450e861ad83a089eb078c7d643e589c60f921f1c4e307c50fa627183e8860f0d1c183430b868e0c2a186c3470619107e1ae841e86530d141944323868a0c8a190c3450641086e0ef821a842f077c10b421d83be087216ac1e305a90b660f182d8884f0d74213442186ba108210ac1df04290de61ac837888cf13842334309868e0c2216ec1e305b90b5e0f182d685b7078c16d426b83c209aa1bbc35906ed0dce1ac837286eb0d641ba43a586b60e921d3c35b074d10961ae84248927137c249448f89be123a246c4df0919124626f849089bb137427a426983c209a280dc5332035065e0f181969faf0d1c7eb430183be0c02840c0fb00b2086283fc15720fb1d14360c7710d810abe10a821b0a960aba83dc113027941e624081b6a0ef00dc1b046f38ee21bca83ac059036d41ce2c8859aa0e30964190506f842a085c00484fb03f541b62e883610e221da2835c44d010d41a635d8768a0cf036c06b802486c30d441b050658a12006410c506389aa1a3c27550618c6e12f432c442386ba108a82fc34901a607da82ec4fb0185416e31c832289df135427750598a8e159a82bc58d0b16145a82ac7450edf1dc43b75053816e0652211c5bb0845414634986569de73b646ef84331de5108e08e8422a09f1a4c7f9854f0a2d41361ad85790a2d0c961a28324a097004400c807ca09319b432d504780aa086a2a7c54f0a961a026c3c25906450b260ed82c8851f0a141478d86a08b0d740898422a08718e41924ff38d263fca820c35d08451aae39f86aaa07f00f4041503d86160534041503b86b215141bb50399e8a3d3c1eb8f58a06f077c2a38216864f0d141935035868a18e4193503382d2064a134c579014609a2818c1cd016e03e2158c349056140b615685958b2a164c28b4db59b6a40b46d483b51b8940b66da902d076636aa817c38b0a3e0d82816c3b91b6b36dc6da83cb1b4940ae1e383c307623d2a1ddc3bb076e3d7a814c3450b5e16cc191502783b2024412b47118e7e1c42812cfcd02551aee39f86ba83eb010c0fa41fd808607f2811c44b0bcd1af637d86bca0430f2c1e68d049f5f15447d743e789ba03541f3465f816e02c432f80590049407e37186cea03b18cc34886808ddb024412a40fd8eee1bb207bc0fd034e03da80dc1dd008a07ea80cce69044638ca723ce470a56149c7b24e479c8a148c72346a98d521c3280bc5310185405617d8faea02700947da82d10611404602180c2a01f02641d1500d89c23edc0128167036d1b963bf86e48c6718d4319851683f3389c73082231a75030e0ee81f8817f02fc00580c28433077c10c500b81320e927d7c1df1f5d36c677683b51dc5369e6d88f571b4e3d1a6d8cdb1076e0ed46df4db19efe0f3c6d8401d8aea0e941d0801d0c76145a804c2231ca935a66ac8d73076a35a2803c637097a196a802c16108f9369e1de83b51b4d33e627180df19f1400e04c83a6a00318ec20c848e9a0335646b983cf1a013ffe7ff8f57079a36fa7ffc3cb07a2369a7fecdbd1f220f3c7a94ffb89aa072c7fc84ed0e0a1d263a587489ff3072c1a64ff78082043c0124ff5868a19047f9c58b0d01065e2dd811d05b106560ca81a3032d3fc6174843d020a04b27f7c52103d93fb629f804f06dd3fae03b86d10d531de43544fe98b22167a7f3c6390d013f9634986549fc71cd43bf86be9fc308bc13781ea9fbf192421d85d29fbb05e4096475d8ed61d727edc2ed1fb3192c2e94fd78c1205441844fd5886a041c0964fd38a560bc40f74fd1837e068427586c90efe1d027e7c12d1f9b1b5435cc7610d713f2e30b861b0d013f260a285f11f8f05643098fc58d861d2c3b94fc3889e021a7e0c58f0b3d07de2c882b0827f050c2f982f90c261bc43bf876c827314c40fb4087827e003409c4085810e00240424fbf8c3218943404fbd86b63ef2180c547047a0c0402e821a8b47043c09a459d8b3a19b42d14fbd8af2028c1d2410f821e04340db4cf98b2e0f9a3acc349055d197e0c18187016206dc08687588cbb1974334865e8eb3077c05d80250306061c67c473187723b3238cc4e307cd1c5639f87188d3f1a7c38a46e38eee1b8a352c6a50e611c5e29d836c8d431a843ac46ef8d421c5a36ec6dd0ef21bba155c34905551b6e3bb86da9f7707740fe4fb98e8e1ad63b186b49f6f052c0a780249f6b05340a480249f6718dc0b5848e9f63031c15b80ec9f5f018410d4fad82220b622f6c07900f600922f3c5ed09fe179a7d5cfab1e5a0f3c7884fab877a0edc78d4fa983be0064284821c9f4f069c0d681929f4b0bec18a41eb83aa07aa7d1cfa305c60bb47164fa39c7a0b7c77d4fa19c420bb47644f9f87f20fec1f6892c9b03016467cc05d036d33de020813c805333e467b8029005a360267bccf91a0e00cc67b4cf9805600c401a8cf89c3709e4142828b1c35) (q (ReplayFast.packedGroup 6 0x18e40b48325039a03dc819818f098a00f458fc111027527ce0548917039a216c42c80b7206203dc0d680cf01a2063c01e802502623b8a48bc9f3122e0cec54a49178152245c6d889f310b6216481e80af0b261a4c56c859d0b3e0ad433a858b0b1a163c5249051164e0e942b18b1f0a2e176c2d98b2d06be3d1c1978395162a2cd40ba8324a1270d7c0928df2a07b02a448b8db101ee164c56c86b1056a29226d8c917015236c459c81d10d2a137425f8ee3965a424c58f4db18d1e27cc2548ffa932336c47674917a1c627ca075c0fb04a203442af821d0a2e180c3c140a9922e03ac54a82bb06760cf419689f3167a2c540b490350152025c359859304cd1ba67dc83608d6713f40fe82539dda0a2c71340a9952a0aec0548d9281d7245c0758253056e2b642c98b3d0d660cc458a46b38b2243342cf46b185360a8e122859c84a7216c42c825301720a4c59c81cf21162cf41988b1505462b6486b86b1096e037c59a8b2720163b8a151d08b167a073c05281c7219e1acc38e869b09ba12540c684c11bb22cb42f38eef0c9610f41e94293a07a3bb477483cb1d9d094e1298b392116073c59e8331162a40cc26085e71dde192c776425390b621641298ad905262c5419885931679094e34781c7018e2644349859f0532161433a82530cb60a8c24a86e89323071c3478b3d06622c5425384ed13221d1a075c91713e603ac15b90e515b1439e34d8fe8a1cb164c871c33f1679164e3498fe881d727cc19f832f167a2c540758ad904b240d40d6817502e21d6459a85930b2e0ea45938ee3872a3b8a075c91713e60cfc59e90e3014a071c86786b50e8e439459c86950b3e163c0758b26a1cb1a3c25484eca14719d485150e393e6029c6c950e18a62159a86fc25920694036059900ca1bb01940ac50db82860562390c7390e4141f60b4903482cf059c098819082b713bc83e815a85271ac40d38292a1b31a5486950d782d21dc435881910222419a86ac113088604ea149c1690ee20964358818f02220a4c0229066a1a718e432d503d8d1e12547fd49918d6a264481e50d18c021a02865c395214316241ec46b182d2432a0ddc637096a196a075c91713e603ac1978b1481d706ec06480a701d60cfc59e86b10e3e42842c2858915b20cec54a8259214606b481a47038d6a1c0c1a650cf818e0adc07550cd84b219a43368327035a428a865c259214619d419350c98d361372861c59101a6168486180faa18f2c9c58f84b709822cd41d190b9165943161af8f46a18708fc0fb50c1841a0c2c0d981f6a17f1cdc22c508b8d2a422a85ec1c900e242ee277907d02b1428631c83d907260e5459a84b521413ee636c871281df01c40778fb909dd42e61af83951e8d42de318839508f941b68368158a16b3ed418550b3819a0f6a4c8cb1f00e22642858c643092542be05a80af004942b6249849108261342855c14708b142a602080baa14b18f485250a781a203ea852c16d05a60ca2851c2590eb142860ba8490a13f074484ec0d501f5426e1fc8b1ea13309ac14b509785720ad415e8a9515b2245c0699030a12b015410c509386be3b3a848c5470431423e58f83ed1f822c9a846c16b09211cf62a883788d8b1b1439e508b898642260e784dc8e0b1c143a484ee8dd313b43a486e8a10f034c81650858a5e159a841c3c11b2141c601f8ff0a0db1b0c3824f67872a0d947b3504f9fde020281ec70901da2b6406280c904b21d642cb8b26a05f034c12c902d8b221d62809c5970eb140162c482a48e1f15142b346a58d4a1c3a714cfb901d908ae1158e289fff1c143a4905a9ffb1c443644ff3808a3fc629881fa9b1f3b1c75e83cf1b1d3fbe0288053036d3f862c783e880fb004c03e4fdf8a5241b27edc4311bad3f4e2c882ac9fa304742dd82da9f63002400a813c9b0f077c827465f8082197a3c1c34720251e0626a8fd0855f077c157477f868e40f23bec349205913ae34584ea8ef7148c7ef47798a563f6a3bbcfff1ff91dc61a2907087770ef41dd476b805e40ba3b3c6351fe50a3e145828e8ec70d246c346ed8ade1bb23b0c4d720091c5e1a987168eab00d47e9474b83aa3fba00ec35b00391cfe01b8ff08e7714847f041e783aa079a12bc1d904ad09560ec82548e13071c7d844ed89aa13b21b4c35306d10dbe1a9836e8417075c105420983ae0822103c1d7040d07b60ea81ec83d307540f441ef83aa07ba165c1db059510361ab840c86d70d4c1b5436d86a60db2204c357081110461ab841088170d5c205447d89ae11f21ecc4db07b111ee26b847a8d8f1c2436347078e121c1a37bc7090ded1b1638486c483431d2c0d047278e961c9a37dc74b0e751b0e3a586c28db31bec36c46ad8df61ab2003c73f000d1c963b187248e6f1dc439b471b8ee21c6a39cc77b0e711c763bd871c8e9f1dfc3a746a78efe1a9a39ac77f0e691c7e3bf871e8de31dfc37841658ec205923a9c7610ecd1be63b086f88dd71dac375472b8ef21caa366c7770d991a763bb869c8e5b1ddc39646678f02199a3a8c7830ccd1d3e3be866689f31d4427c46cd8e9e13e2365c75509f11b263a984f883431b2c0d046c78d9a0682353c6c9034105963638164800f1a9c00346a38d46001a34ec69d000d115e26c845688ab136422a445989b211621edc4db07b5103e1ab840ea0c7) (ReplayFast.packedGroup 6 0xf0466c4557a2962f442ab8bb70af7442c11d8c828aaf155c2accbc7221608ec64b4557876a15648a485570ada2eb4885823b1891155e1da855909f216942d585568ab300e429b9131177e32e42bd910b06fa087c8a24557868e0d242ab821f042a085c88580130a0a2f041d3847f07962f0a2abd149007244c41a383490aae2eec5d68bc106fa09dc0f586d70e220d841e583cf08522f0c8a08ba28aaf00e429b9131068e0d2402a821d09f6141461381eb0da61b443ae86a10ab2155c2c1837d0c1a19146638cbd0882178a38bcc8706fa156227cc3b500720d4429b81db068a13e436586ef0db21c5c10f81eb04da09dc2bd8269189208ec5d64717a2620d1c1a48215042e442c02480130a0a2eec5df83a506fa0f5438b4537a2620d1c1a485370a76087402a8bba8af719dc1a2867f068e0d241368c270a0a15ec10e801304c5309e1a2834904da0a0413b826518892f468a59131068e0d246108ba7184a30d4618837d2216015429d821f043a141c2ac875717a20ed46134bd186a2076c8a48c190ada2f44366514b83b644c41a283470692452c10f8231042a085c6108c25186a30c402480130a0a141c29b8351071609ac60c856d076a309c1d283d50e2e1bbc5e884f8a29744c48a58c9b1977330c89883c11975452e8a5914f984230b66188c29878230a25e8c5ab18560d1c1a483cb079e30b45e88445228311fc04c8425074e0054282821c8e1b14ec1c291410e19452e016914b229b14ec1c29142a2970b7c3a5455b8a760e141a387570ab6183418a8c96a2930d141a491478af2028c135514583d6450e36891418d4215621a9c53b06a61a7c36687170ade15b41ea83a519a144fe35d812ca27b183418a8c72a2771a7436781eca273141c16e5137820e169c20651358ad24002899c52b05ce07b27cfc263188d248e1328c46923f247c7cf8b4f07e2248a898c347069244be2a88061043944b61a3834907420e8c895c5050026087288bc07f221f004c05d43698a760da2886c47f2005442602b83788deb1bd43618156a0d316c42f14c43868a0d1c08e85bb05b930fe3ae8582987b0d141a49120987741a42e84c398b660b5a60bc32f162d0b161628c17221a19fc3388c39186f090c2cd4bf5803604ea162d10f186e0b1461c82e72252310a162cc39058a2ea61a38b098c520c522e7c52f0bd10b1661c910f186e443410f8347187e148461d80390e961b543a982c507162ea418a860d0c46310c2d485d1087a10a42188bf5187a00f488b42c5868a0d1c5848b0d058a44a462183150c1a44242e75129868e449e3118314a24b063467b512393d20cc44fa5121812e098a88fc3850a7601341b74fcd806a04ac7e681eca08b116c822511d88b6446e2a28378a23316ac085840ca22f044c09d510fa21a087c1a2834705ae065c81a85b3187a2fd4621843505e200d429581ed0daa1d4c887860d062a30e288ac1ef0ba2444e3a986d4a2230d141a382d705aa13fc00681faa21f0d141a382d70b4a16cc2e88c42a21b0d1c1888c38a2170d1c1a48055042918be317874ea2130ce41988b0ca20f27ac590833316193ee67dc81eaa20b141c1bb841ca20707840ef82ac883b107423351018d2e15942cd50679bd63cd41788e3695b300948338ad883cf00d40f350ff8d3643f60e884dca143033485050fb8cd619e42cd50f98be2051422c50f782ea190c24750f5819e034401250f38bee051c17c50f1828a17c422b50ef9dbe0dfc76a46f789de43b437b874c9fef025c0f08ff6a1db050c2f982f8a1d70544233495b8932256a874c1c502b1437e2f8860e9f13050c86f411b9b6a0eec7a583cf1f11045e08d8117036d43962098474941b129c25484971419438e00580130105437e34590bb838a42ea86dc0090026030286bc5630b39433e1a28169036d432625b84dca18f05a419350c38cd2167a633c07121b52d962cb80df07d12d1e0a38c66968b40d47d149478d263f044a34b4384ce026c04b80f8928f251c0e6869321862d94845859d0b3e157c2b186750b16431c5a18169204e41f432b81e30b66099c00f851696872d1c5a283f31685431e8458b65065a2b1c55a83f31579251e845894707fa0fe44924b65a1161a4c2cf858f218e247c4a3c94707f62d9248fc3ef07fa0fe448f50c7816e1ac407b50bf82d2409a85ec5b30bd1426e0b490dea12f051c2fb81a10dea0bda847c0db04220ac26d8c5971b6141b60388158941f129c2588a0ea07b00f403f47258e4a1d1a81ac11105a9404e06480c715e5109e21384509dc70d741ad848c9b63037c1584c678bee0bda632c3ff21792cf667c826914912ce600a8134966b42fc39147298d8e1ca2596c7830a2d2c9e0b781b6962b19a43368491035a1c6256cc25b0eb12a561008e5c9493037c80949f380ca07fc2a9824e815327cc59c869b211e02a2075c0eb049127ce84d80a8922f073c864485b8d1241b41a64859807a3fbc01246b3835a03ea054c0a9122e073435990971492216405b8a9505662b6406981f701f608ec11b827d1c6d21663598917212e292405481cd10b6216407b80f900f601e40d68fa7019e0354012818f0262431c23b46b38152245c0e6885b10b2319c63289f3152a0cf41968b3d162a05a431c8325206a2c9c05680b30d66099c06980fb036e3fbc08a8024964f))) (q (ReplayFast.packedGroup 6 0x169c21a810706ae02440eb86cf0dae1b5439686bb0ea610342078fd5025617442e985f1028a18b4251816103721a143098fc90ee6012c37d81a10d3a023423e46a985e22f0a2b7c4350b4e3f6229bc2c11785146e1a2834720690f561108c5c87370d141a486d086a709242b342c7868a0d1c81a82c718860d141a3835318120e6c2188c3918290e6e01c8345068e0d2416a82d7003614341358bf707360d8438986d90e762fe21cdc387180d0d4e163803906a2024429e82251886075c1ea874b0d9e1b5c36a86bb0e221d4c1a9843d0ed60d841c38cd70e5a041c2d38fd502561b34206840f0ba606e40a2839b0c5a12843b086c502b10d4e1a2834706a630e45f8435380720244112874b0dae1c441a9851b068a0d1c1a4809704d6143416b451b988631442198361070e313a1a9c039012208943a580910a7a0d141a382d70b4a16cc1a943d5858e00e4048853d068a0d1c1a482f105aa0b5c00d85a50a1a16cc1358c5906a61cec638435386a202440eb86cf0d9a15b467942c785820d141a382c7206a2f0c1788bfe858f310c6528357012214f411281d7068a0d1c1a482d5206a0b5c00d8bff0b4a143401a826b0e96312c36786cd0ada32c2162c29f18bd09965e9914917c1039e083812a81230b140738090846f041c1a2834718860b742d98ce2842b038c05d41db8c1a174203bc02f06c21aa403b40e7868e0d242a3821d002601240049037043e08f411f82392262307c62e8c83176a321c296803906fe08540f586d70d5601dc07380e301760d1c1a49037047a317411f8bb50472307c01c821f2262321c1bf852d042a07ac36b86ab01ce076c0c68c910796325a10ac26d04de099462441db868e0d2481b823d047e2ed48988c8706fe08e460f80390a5a31742a3821d0092087c5fe81db0dae07b41728bd118e5076e355807701d2322a048c2c522620d1c1a48353046e146c491821504da1ab410f823519062ed46438bd106a21d6c29d804d18e6076c38b869f06de114c04885690a0a1434366821d0b5216ac00a8c99191e11048204091a262321c5da804d0d3e0dbc22981db190600bc1a8834706922e8c64c80910112004c34e821d0216141c6478537020a2ff2048cc870d3e0db41ea86e303b60d141a4826b0ade0e9462486cd1912024480782c70d392e8e8988c87176a013434f836f03b6320c01783510b522e8c5fe86cd0ade114c0ed8bb52262321c0268c83005e0d441a383490112004c00d821d0a0e1a740858c8f0886410238bc7570e2d2e8e2d481db06a2041421e83610e161a7c366869d011215be1a2834904d6321c624836d0ade0f541d28c888d5b077c1a3834920dd0856491851b042a08d46418215046a087c11b9131068e0d243ad86ad177e00bc5d18c8701ce013403b80e3017a004c10e84fb1f752e8e0179131046e1d6c10a8235043e010c073cc8718ba2f6402680e6842b0d1c1a4821500122e8a5dfc23717692eee4788bb3856e29ca5d1c3470692417410b475b86fa0e2c5dd46ad8d5a1d6c8988bbf17662e8a5dfd131068e0d2427d82171767087c11a8717990e14ec38b4bad99e610dc6734ba3868e0d2410a80090185248e4918c9284cb0d141a3834904ca44ac131451b8a3632b42928cec9247077c1a38349046a41ba28dc51b0a3e32c211bc23722150d4e1a989230a42147c6104923995a14b4617435386a60b12386c2b714251a860a290df0af73f140ab455b88a611ca2acc3470629039e07380768aaf14342f245378226112482044f98012005409d43538aae0d4c5e884f90a6e30bc1738c7c8a6f30b45e89131068e0d24173803918ee31fc1be8bb3042a087c66381eb0502316a27ccc2105ce31d21a9d13106a6326c6568c210a7615ec5db8385046200b449143538aae44c41a98cbb0d4213e4618855900720df429d85a903b60d4402682310ab61c3434f86cd06c20db421b843107aa0e5c6738cdf19a211fc89644f98d4230a42d48345068e0d245d1821f0462085410b910b09f2004c282856d04d62eb21a9c55722620d4c65f8c2f18fa00e46218bc119b6087c21881ed0dae1c441b0837b19b10d4e1a8913106a6309463b8cc303aa00e46218bc1197a087c2d3843103da1b3c36b86d50e221d4c3b585d30a6e15f4366435386fa2efc6218bc1043e0d4c6188cdf007210c45d3c6e903d90d4e5e0821f18860df429d8351068a0d1c1a48ba31856169c2188353043a141428382dd003604441358bf3183200dc0ec856d1ffa0d821a9c37d06a20d141a383490092004c00a805505ba2e9c286876b04d61c2c60c81d906a52f061a283470692085410b801522712e8e01c837d0a76248e8a181ec8aaf155c5d18bc112452efe8988347069231d463b8c1d18fe00e45d98215043e331c3a54923a2620d141a38349177e2f0c5e88c1d18fe00e461385051766085410f8cc703d609b413b8922998f087c65cc53b22852ece613850500720d141a4801300aa09ac5d98c470462453413b81ea984f00e41a283470692085c10e821f002601545d9914d03d609b413b8f9e97a30d141a3834905ae0b54283801504392efe1a28347177d2f0e1a2834717852f061a2834717822f0e65a8c3918e92f068988345068e0df45dfcc771872331a5d1c345068e33c461c8c7c8aaf155c3508cac8da3025c13546a199da) (q (ReplayFast.packedGroup 6 0x1032080c60921d503be01c81ee806700cc0168cfc8197082415f86eb0dbd02368a7800301de10a40ed80390a5a02340658bd7179a0814172810503de1b3c36b80fd0d7604b40c0826517d20b2c22285ab17c9032e06582df019614b401c8429068e081c36786d70e5a1aec0808105025a449c28d410181220d141a48108819714b401c8bfb05d6081c36b86bb0a6e06042ac408d8a5a00e421482030d9602341208c81040e1b5c36a86bb0e221d4c37c8361020210a41a38331019504065fd8429068a06a40d78a8902f604040be812f13d20d0c0c884c1016e191c5898c65121905f65fd810718f206041a8417b868e04b419f80cba27a1752046c52d007210a404883450692068460a8ba1020a081c36b86bb0e2204b41b08179030205f40bd808d19d60bd41978acf067e075c58b80cb097e1b1c589874d07f213a20d0c091068a0d24355810983422fdc18d8109159d1aae08285a90a5a00e435582068d97080c296803917ae2f341028bf1020a07bc2d486ab8d9e1b5c36a80fd0d761d4c354c2cb0e7e0ccc2e94559889631ea29bc429025a041c2208c788a3710a4220844b191e32441cdc4a102150d563b6861286a310fc63d420384062fec1788c8083b703bc8a7800317b631d45ff8c8305ca00d40ed82070a4e32c20edcc7517fe0414172803508520d1c36b86d50d761d4c09681811952112c65a83150a5616a40ed42c9803602f2163c52b0b5207b416480fd0d9d080e17382e51829075e296803906a2075c10082032275042e08585ab081d03be8a78003035206bc0778bd7031e0b7c10282c684cb0c6c13283b517d90b1e14d8345058b2a2419789c4840b0a2c5f640efa29e000c0778bff040a09b413a8c3d189508160018c7505be02441a28349040a312c18d82c5159d0816082803505be45241cd8c9f196215a427e850d06aa149c10386cf0da61b6407e875d040a19142c142058122075c1a485eb196a16a432586cb0592081456d424184da09d461e8c46800b00141654207812207b40f7822104da09d461e8c4482130a7c5fc40ef868a04240778bfb05be2c3c18d820681df14b401c8345035206bc1a482eb161e2b54196832f066207bc54789ef165e1b5c0c880b709861aec3888913165604bc1b082b7038e0ff434780ee82130d1c0848bfb087a32048938c72821304241038433087a10e416383b519e6325c66f8c550b62188c120839a858f0b1c8a4839b19aa322427e850d06a7188c2f442c798b231446248c53189a16c48868623048313f42f442378c46179a103cbf70343452460183b51821042616f831b068a0d7c586408d868a0d1c583832f13cd000e001808d18860d141a382d5206a0b5c00d85b3068a14341a4826b183230d46158c2117e610cc04882ef02120a7c60d4109868a0d2456a8acf08a20cc41978adb098a276a046c08d188602440eb8345068e0d2428d86ad02120b5416b911100361694286826b034214dc60a8ce318b20d44219856d193209041218bcb040e33c20d0d1110a3619fc33881a1186e2ff20d0c345068e0b5416b850d0692006c13580ff02121ab40468c43012219dc33881a11896195c11b8c5e8343024433b86710692195c0d08c6918a208de14f82ef0c962b6a0d0c6770ce2195c0d042078ed614f47fe41a1887a00dc1a282ef0c9615bc58b8769065e44fa084c6ad19e6146c6588c1117da10f464b835101220d141a382d72222143410f824104860e6c5e38ced18da3154025876b0a7a0a7c38586db0411023604685290a4632c2046c345068e14dc2928c3919e5000e16080030a5a14ac5e14003858e146c0d0835300061c5c0d0851b058e0d4c0018bcd18862f945c88039011a02441108bd48007310c04880030212336c1038237044231aa11bcb9d00720232103c6ad19e1042604881090c1a1564175820704421aaa103cc43040e08dc01c8345068e07b436b86bb025a05e41ea82dd0b6618a464c45598072310c1a28347087a0bc42ac81ed0dae1b5435d87530ba2169416e80ff1fba0f522acc2f1087a00e404881d70442156413686a90ea9156605f8c6902f2169c61d8fd4840f10cc30f8ce2821300e462185590212081c17881ed0dae1aec39d81791faa323a3a5c01301791cee1a2834707aa0b5223ec03b222d0f56006801b0175081e1a283470e9504261ea809081cb088c0f64003868a0d1c60682d7188630245fe86ad182a169c21882c10c522fe4286839b17ee13fc2838bfd172600e404881d704420a7c13781eb0d9e1b4c37186db0e5a1bac3768c032006159c23c8247081e102415f8ba5000604240e380e5212e081a11bc0ff046d0d4e0d0851b058e11f41a947178d5a2fc21a9c0e30072310c1a3873b0e2e0d4c3ad843d0ec22c2466d476185e207b4367872d020e02342d384d908191d6e3568347161233c21a9c03903ca02440ff8c93172e323c5da8433011a012c03b8c9906fe14bc643861f0a8a0d4a38bc73b0072310c1a283470e2e2e5c647808d0e9730e464c47178072310c3568717173a336c678808d85e202340f6473b981a2ea45fe4717848e0d1c37dc629062d1b161c480768d5b0d141a38c388d570d141a38c3918e11aa66348b95011911f60488221043e0d1c1888c5c8343146c1638c43058202445cc8ca517fe00d43548537011a07b41108c5e811b) (ReplayFast.packedGroup 6 0xfb455d4d67a1ae359a70ec33f13a938661f68a8c8a7b14f47b183811e8937fe55983ef1555379615a8a789bc70ad453d83ed14f1359e2c88d669ba328741f68a1a951f171c2e28a8e9b37289415a8a809aab0ad46aa4d7192ba0ad44b24d67867229cc15a8a149acb104c0804d5f87de28726acd0952101355653d83ef1501350e1198227045a3862692c5e1184d348625e908c9a370adc53d4cd980e2336268bc2b71509342615b89649a0f0adc5404cfb92220fbc48a48f991f20fbc47d457b8af6183a569c3f115a533c61fe83f115e133b6091812713c123be34584ee89d341fc27448e38b221c3638688e305720ad447748e38e1a238415988e28e1b0af415d870c99d705441864ce3892610fc2684c5d828e115a5d2c12711ad273e5d289cf13892e960918125151d1b865d28e571ba60ba4718424184823172132c6e104c9337e0918a0a966b2cd41ed4c3182da30c41924cdb828632fa66cc14508b2335e7f1815899ab14f47ac4459828a1162638cc71046608bc68f4cc782862f42638ce53045a35c222cc3650be2116237bc1c50ded2e8e5d18c70950f12d424849c7950e0cdc4e34c87990e35ca661c31f036d32fe34790ba997b04640db4cbb8be6050c7e34cb59f7a32a67d58da11b320ed46cd4ca5a1ca11da64dcd451aa20f3c1da8cfb2002352264cccfd1ac20ef46ab4c979e26324e1da8f2a83b30a7c0ec4c9182b23f143074c8f82a20c2a645c01500fd32262e28614987f30fc3694c879eae0dfc7b742658a7e0992640c37f1e411bfe39c86fe848307941208d1505ca350a63ec03503d5036e1bb80db055531ee63380610b2e2ea263cc45308e931de23b8475087e119a639c16d0bd931c67248dd105d238ba635c099017931a602984669807300c72283c31b190a1e72a82871b152bae5758aed12fe2b446298adc98cf018410c4c659a2e08a46904c5d8482349262dce5504e63872613c6750cda309a62cc05f08c60de2629c1c50be6050c34584ef0e8a1b04379876f17a2055c174860e98a30154029830c989f1a2c624c1c509dd30de7198c371a39311e0a190ba8e2b18b43a746e18dc21c547f64c438de643ca61dc1d3036d30e6234837297fb002c5fe4c3786fe38d261aca1d186a286a362c0e90d8930d61b28a208bab1a2c2ea4c31822a06da617c1cb0ba930b683f84ee98570d9422c4c2989de049c83f4c27897e1952560ca8f1582171c55f45d58baa13ba4e7c127139d30962258476983f188c23b4c1d8be6184a60ccc191c860ee471f4c19876a0f2c7264c1580ae40ea608c3891ca930361988a769813034c1554a8995122aa619c832b1551301e06981cd01f5300e1e083c91b112ffe04b80bc97fb004c03f4a89952e0cc45444bfb867228525fcc05706ed2fde14282831b192fce04f826697e30a141388eb48cbf077c32f4ad9a2062b620adc1c502b52fb633a90c28f0714443c1456f85de15ba163c2e7058d1da60e08c6685eb14843b44207868a0bd2018c031040d2fa606690ca89d7058c85b427b89aa13aa045c27b01152e860a68ba0806700e4019441d8c0210723aac44320891bb60e790c883b3076437641d583aa1d525e1c03f17852f9606a8fe089bf137c7d64be1834606b407c4bd98f6e0fb43dd47f585660ad43fa4bd78782352a045c08b04ab15b412a4bd588fe0e9a09ec10f02792f4e2a085430d012f1e25d8bc697a317cc17b424f849214c4127436d84b20db25e6c09701261d625e5c4ed0e4a0f6a5e3c41317812f0e1229016978305ac2474bbf8cf219d42de905686eb017c1ba4bb5802a052c8824ba98a920dda5d3c05b036d2e86107830a972f073406881b6972b2e9c5ca8ba1070a2e5a5cacba7172a35641c08d5e974f2ea45d08ba7172d2ea65ca8d54974f2e841c68f3e972f2e5c7aa4ba187122e8229ec53d06fa0dec7ca453d9ef20e1c7b842098a7a08225d2cba505ca0bc47844ba59c1a0b9c6f24ba397460b9c1728dfe9747378c1788f0297430e2c1bf8f6c972f0e341c18f40972b2e546b8837d1ac92e561c3837b1acd2e4e122907089c7138c06a81b69717070c0ab4b2f8f861f1428b41bd837a071c0e188ba941725640938a0a96570cac19789f0964f15e405184bd074d2c5e26e81a3034e124433a8718961f1a3c7fd4b0d814212141d34b078cda19d432a49e789be2c9a4d5c1d101f126a634590de92b71d343838ff892af16cc2f24955806a3f3c0f649238e6a1db23b5c1d50eaa407c37643538a660d4a3b4c23103d91d8688981ec8eb700e45d3473d812e099a39dc49717151ca600d813c8e2f044409a46f98a4207aa36fc5f30e9d1b2e1ab84310ed51aae0e5868f1ffe0d321ecc72907b103be29680ee8c8f071434590630bab415430945ab828a0714343907f20c512ae186831486870d0c2d589a7095626a22d5c49b094626aa0ccc19909dd156614f82088a6f0bc40f6451b80ae0dd2222c5f1028a1a341a687010d821cdc3b7815908b20e14309436d8c8605d4193435180c21cf21a1c95512b6255a17ac6931fcd099602782088483090417382e91a0d090668482f11a35081e177817f1fa9081631b848a8407181428b41db8a0a08620ebc579074d068623b817d03031a5c340417d88ee17f4238417b8c1a11da097c53b070a01341b641098ba218342d381070ab6)))) (q (q (ReplayFast.packedGroup 6 0x29cc5458e191edd18c62c8820905ee422c5dd82f986720be217bc20905ee163c31890ff097e11a42ce85530cce27344e589d10def1a3418e4667866e0cfc54b46318b221f4c37b44eb89b613ac31886668def3f9c46542f785ee08242c7858b0b22021c4e786f71fce273446590ff096a274c1d0839513960fb470046f7939e021c17b82090b1e162c37b83150fa643fc25a83a11bd20cdc546839515211f4e2c8833717751bde37b82f68f53069426e42f78b1a162c2c88d670cea0bda3d3c15108e50c8e6838a1e85f3345c47f42f7810e273c2f38a8f1be22a2418a832305ee0ce417c46df83861a3433a866d04ca16fc32b4265828617cc2bd42098b22359c33a866d0b0a09944b287a70f5225dc4ba858f20ae072c4b687d30412253c7fd868b09aa25e44b583f309de1d0438f90b306c60d944b88415178e04044b989690c5a1b7a104c58f12da072c34587a70f52415c33a833f041225e23e9c58f12da25d40e5897712ca19d44b787d3102625e425283ef04f61d0438f90a117d20e4c690897290270ce44b347d3929e1a8619b896684cb16441328de50596275c2c78abd158e1a3c0e28a830cea19644a384ef0e821c7c8508be90726302232cce4d15950b2e19b80a884cb359c33a866d04ca0b2c411882520ae19644ea8ffb08ed196619b8a9289bf12e47d942cb8fa609946b3858b0b1a196416588150e72176c17b8c5310250b2e2c7868b038a16446b382cb102a23bc3a287410ede1c7c39c85bf0b62183c26f85f3138d0b2e2c6858b0d16071440d82f70596204a32cc2650fa619d43368659098a196a32cc2650fa6163c2c88d670d4219642d884df1fba2aec0e288ef0e821c7c40f8f6f14e5196613287d30b1e1a2c0e285911ace19d43368fdd20c2196424a90630e821c7c40f8a73151a0fbc7b7481f9fda0cac55380c315491a862c6858b0d16071433f86750cfa19e440d82f70b92049c350882120ae361c0f18ceb103d20861ae8359020220824e3ca7515362a84061c3ef17d100fe80880c3007e03da3e9c2651ace19d433689c9138e1f4c62dc5db0cad1f4e2c6858b05ee1f4c2c6858b05ee415c19b87d0938f1a2c0e286750cda273c4e381430be6055c2bd86c10b7e1d1432c849520c5272613286f78b22359c37b82c593920b1237bc58d0b1619d419182f70dee1f4e19b87d28def19fc33a867d0cf2415c6c381e103c61bda4e4c337065627225f9cac906722a4a4ecce1d1591099613289c51512162c0e685910cea05a45a18326860f0c24183814d043127164e28a97066e27624e2c33f06722712191c2cf06462fcc19244ed82e2099a104c4a907de13b43a0871f17d242844b98393097208225d9c1b301f52b066338100902b163c55d4813902a204c82b48f9836603e2479c6750cf20b3c37bcac106190be6415882d0a2d09962c88d670e1a316c47e88f505f209942c786f711e623e4413c1c511de415441342658b2223f447a8c5b038a1c3410f8d670b0a163c68d80c907ee23bc3a0871f07b62ecc15b826491eb342445e42f98b22359c17c83150def23c419b88cb06563f7447a42f997660c52132c1c511de1d14360868b101a202c53a90570dee0be43b48264976716445d98591066e3f9c2c88d671fba0adc7f64ffb898a19827f6c32b14ed3f762c5867502d2431c19281e104ce0b3c7ee4fe7856e270a413c68b104d3f7600f90569fb308741244fcf80f603da560c1ab06512a3e5478ac1152d04d602081348597050c2f982ca9f8b077c0f1830699b315cc39e47398cea19b432b46678e72199a3a7d0f5036d1b760e08cd888330fd459a440388322f021aacbb50bd9051e0a38c2a863b0d5422c42f98ede100c2df90de85ef204440785168597049c2e4857a8413106424541218be6050c0e187450e821b04379876f0e9e055c0ac82f905ee3074093812100960c7410486dd059530266908ac493e7078c1ae85bb0a2d20a616a85bc904f1bdc7c489f31839207641388290a2d206e40d881d0a2d2d1e01d8082880717dc0a386750cf21cdc37984028cc3176c32c43558be21cd41aa4615882a11da22bc1e103be3022201c457168e100c16085bc8c23185433086109f5b17c43094d07856a29f247ec8fd056e2a0a62dcd0711f52c0e5818c5a9f3f0ad45394d5589ca35527cac0e1036d2b062e48ac09acf359c33a866d0b3a14bc32b4f7987da42e26b3cd670b22435c7b84ea986be39c414f8ea89ee33dc415982b9146d3dc654282b514512d665b48b590b922c825a8c3f907de2d42390c4eb0e422fa27b7ca8d17d22a427b1c4930356119a75ac127136d2c0e1408eb4931f2c0c5828adb18a62b92274c1c5028613a24c6c1471ec526264c5898d131e26241f68f55819a2cd60a38b3495ef3d5457b8f6d8b9602a27b1c3ed16693ad675a826f1ca93d562e385c515a93d1615983ef130126561f783f913293d060048013039a03026b3c33d1acd2f2e1f78bca9e7f07fc1254f0387de0fe452b49838566260a4afc2b90566257a59ac3650bee2cd2729c43f0925359623a8d6508ed2b0e6ff896a87b3136c23484b309822b0c56289d7028a0e540b081b907b1393619c80a89bcb289c15a8a829a5f379450d422f845e08846974e498d0e42ea717c96d12de11a4259897107423d9c4b94dff87da25b255dcdff07f2) (q (ReplayFast.packedGroup 6 0x15241b9406381a20534031492f85c23bea465ccdf025226923fcc06117511e0e33a866d18b51d3e0a28143167d0ca65d08782863b2e8459640eb824203dc2c7858b015e02d405b859d0aa6158c497895f063a0ca40e880fb035a232c12481df01d61d3c239881f0ff1232e09080f70b3a158c497895f063a0ca40e880fb01a206b42a9823d1195262644a83ed110d260e3f0898187da1f9419f889892ff1ee41f687bc8fc31f8419f888a91c71ed43e287b9166a1ef2465c1d10b1e162c05780b5016e163433c8315061a078c3a78473103e0d2c3fcc7f90f621e8e19b87a28ff31fe43f087e90fde1bdc3f247f9866e0cfc42e434b83c6145c16890ae865319e44b381df03c612ac124431d824203dc2ce895f125e158c2a9858f0b16400405780b5016e161433c81dd048608e4148830b126e259c87f81d1092a03ec0d683290e9e11cc40f84b3069625cc88380a911c6232c3fc833f063a2ca24b9c32b066e0ce44fc496788aa11d24afc1a51765115633c846708aa0d7482b492f824203dc2ce85630b1e162c05780b70b1a0d645d48c5900c2016c00b80fb0a2e068c0e8892f0492048433c8315061a0b3c1358294925f11dc33a858f0b164004121829107b60c9c49b892f16562d244fb8341162524be5a8833f06721fe211ac315046a0c3247cc1e103ba0a5a465cb2316222c2c47c8b30865306b433a88cb065224bc87a494f91260fb444249478bc22c1a49bcc971e6524be28882d8924b276c19f8ada92270cdc19589de91fb0cdc19c89e4857719fc33a867d0cda0aea391c571074906662f8819887b719d433690510896196a0ccc36507b61c8c38f87370e820664615474f8cf21d3a47cc5f309d523d633f867d012b025404981b691e70ff41f788e8906b23ac1f988e880b7016c1bb48238ae6099a15dc54f043904860908591028e257c0a381210b22208c4c182bb11e607342c78f450b1620d2479c147056625ec19b89509047359c0a38591057604842c7858b03a22d0c479882305660fb44c048f3856625fa471c98912f51ace0d186b29197008c01090a520ad20d66b38b431047208c58148298b1a163c07b8bf90cf2415c5da845521ea069407c423b862a08ec080815113e60c32412c1d10b1a163c33c89ab17c203dc0d980cf17f21d3a411cfbb03fa3f3a3a7c46706ba1d3a090c147056604823a7c58f0cfe19f433c90571f6e2ed43a74821889610fc5df480d859e0c523fcc9ed07da27aa3eac4c121fd04860a3812105730cd405441218ff20aec2c88147101a048419a89db10422b5a090c80d0b16051c6b38121066a0cb415c87d510460734262907d0e7a40ca15cc6750cda3fec4ed4121828e0ae44068d67066a0cb409087d5104641f40f0883120ad208e41b883520ad04862c285a513b6208c56a84d503861a34252812120c5208e5668fdd159d208626190fe903f12fc87f47d58faa1f5c82b481b8b7e184240ac1a511f11fe62c5858f057616440a3880d0ff22bd44f281cd15de0fb45a18bf0901b0cec0a347f9867a051a15dc14705761fe40a38591066a24023fcc2b3028d056e46e8937125e056c49247f5919a244c488815b121d1c9656f89dd15c2056c56e426595ea1b7457e41b9824606e434285c704c9199e20d88288c2b3564186453d824a290222ac61508cd100e2ed8476864712ec201420983be078c18641478412051c17bc5650b39056e1f6909282ab19e45d08fd702a22ea44f98466828f08242c8815b028e11bc6cd41478b2235c40ad88e30b1a163c2c582090b2219e40aa8d2f1b3607442368d5916861fd41b982f7064601d40a34323942630d4735829f1d410bde0e8830b036605344d58b4701f505560ad858d0b1e08242c883231a5e366c23686290c461fd41b98b9500ca14f40aa82f7028f0ad40a28a7b028e29d217bc145143a285c0a3c1c30bee05647f1814682ab359c47182090b22056c6cd86291a5e16342c7846d06e62e5403287f503a2162c5a18d590cce161447981551f3e172c7b8908b05ee0ad41978a7682ab34bc5098a1d038637440aa415b8b22056c6b8858f041216442c281c50ff234bc23587f508aa01d40a28cbe88ab284c50e868f0e49056e2c88d7109ca16342c585911ace19e422a880d0b2234bc2c787f90646056c15a81c5142a285c34781431851203618389f308e22b0464744558b1e164419187f91a5e0824311859102b60ad42c886750cda285419c86571ee1056e5098a7300ea049c347815a871f34b41168e1682ab0d940a290b30e461b0438d873702aa0e3c21984548e4b0fcc1b284ef0e4a42ca3fccd551abd1fd651082b514fd1f4e06683f316690906370824107062e8a29ec53d19a91a860ef81dd0491199e33385170fea202a333c80d056a1fe21ecc1c907ee13ba17bc2b5138508262c8820905ee162c2c7858d07b210a447a90ff08d225ac1b98dff1c5d0f6617b858f12da162c104859112de23d487f86a1129e12dc4b983a112d60e546ff90c485ef08242c8858505ee2a0c2c78abd019a199c47e90ff156a0fb41ec46678b220bdc2c78abd0b16082455f88fd21fe0b2c4eb84b7158a0e847bc8ab48c630fb486242f784120bdc318866d09824222318c20905ee18c42c590ff098616742a981cf0b222d0c25b858f0cea2a3c30887730e4e199c8638aa88ccf) (ReplayFast.packedGroup 6 0x5040aa847483330fcc3458198837b38dc1768f34832f17cc28a41418242065c0de89f70282163c2b183550a82032c33a866d056e1f0c148865713be40a41ed8fc312262b54569897b15a2424c4ed41bd832e0f6c23b4141832e163c2b1855301960e4409089f706aa15042a980cb0cea19b40de87af0f8607c414886570cb6277c81485bf097e184404380bb0ee61b0c27988f502821064460832b118510663fa8157066e2e921c8c39113f21e0c23b419786aa1ef440d84190b1e162c15b8197048a1edc48b90012046063449b80e915a6354c1778d0a832f163c2c583550a82032c090867d0cf21f140cb87aa8f93016c23347ab8aa61f243d544198b1e161420c8469056e179c5798aed160a2bdc1fa8f349037032c2c7858b06aa400449b87df0ff3243c3f1c339124d1f7e3ef833907da24423efc3ed1261065e05c80b1039e245c260818508e60a540f086d1139a3edc0cb846700b6433a3dfc0a90672252a3dec58f0ac60d5406581210fbe1f843df87bd048a0a447368d4b1d4a0a7c575807113da25ea3f0c2b719e11f7e2c7856306aa154c06581210cea247c3df87bd052239b41c890c71d4a0a7c45f898f0662240a3e1c9f70f851f2615b87df0f920cfc4ee47df95ca1f260e1868d028604fc60e81ff0ee6092436190dc8f8b00647d487c104911f0e168847d1fb11f0601d807e82ab15042b1858b0b1e05523dfc4750a82158c2c787bd04922ff401d8bf900fe006400b8a728f7b163c0ef87f91392259a28ac68d185d0d5628a835508ea11cc3ddc4c1122d0d562c58563048604841aa82948f6f0adc47e892487231ebc33a866d0f66414432d85bf092a18443b9874920b60e423d9c7b3067e0ce446647b391be0cdc48c47af81520cdc46e47ab856e254419f89868d630adc42143558a8219e41aa83590955145612180cb0242145414a4419856e404c5718aed15e6106457d4515812e145435846f78f321e543cf87930dee1e223b5c1a309b91c6e15b87ac8dc30adc41c46b18ac60d52255c31502a204044f984aa8cc30a7c3b54515802202ea22ac2b713090e4648a833711b50d5618a866d0cfe19f433a8bd30cf207842b98097138e145c16789cd035612aa1a5c3150cf2271c7da82cf04690b46004910e857719d4336866081d7004c4e340cb8242032c07580b700f623e415d82d121ae2092168c0b711f201e42c78ba921ae205422a42bb88ea08ee3ea84728413253c1f783f910f5032e07580790b1e2ea42c5858d02420e4487f90d701960aec11d84730966112c22683a1069608240ee81e317b21b843d74209a1ae074487f807905a2082428a434b8f7a25fc3dc87c51ece1f1a15dc0cb07220484075807905760d2c2c7846906aa07843d587b70f7e2f64754435588d243fc03d90d703a201e42c78ba90b162094057900112b20d543de897f0f721f1c85c87c08697032c2c7858506961eec3d587b717b21ecc7aa87c286971614075858f02420e44065834b21fe11cc86b81d100f20824358434b8f7a1eb44bf80cd11c5082644b8820819704841c880eb0196163c2c6858b00f22ea486b823b08e6207c87f82090fc21f7c41082d10696145606789aa8413163c2c590ff0b1a01e45d490d7047611cc25983a1103e19e428a89ab102a033c38d8981041114562c7858d0b1601e45d490d7047611cc057871b13020b441f687e284130824168c82120ae0b442f640cb872220a406580eb024211a486b81d121fe01e42c78ba90b1601ec032859d0aa609143e48959099e145433a867906ba119c0e1814102b21b0c82887731035256633f867d01e240044ac845f20f1256633a86791ec50d562c7867906aa415a444cf3505de37aa3efc7df067e2222414c39101d604844148473103e163c2ce82451306145244bc0f1022a42ba414c58f0b160e4487f80eb08e612cc1d0871a8fc71f8c19f8896819704842c780eb019626242ce82450a291f2647c8824819703ac03c82bb01d6048403c858f1752038c10f826d0b3a091c7998f211e2639b4027853f01960a7c7528fbd19251c6e2ce8247126d0e46075839100f2163c5d4858b0b1a435c23a823b8cf208ec0aa451593aa0a6a1c8c5150722254c19b898a87230484075851507221f243e5859d00f2163c03d86790ac6415c23a8bb5215e20a21c8c0eb0a2a25642c7868b0396265427787450e821c6c3b7871f0b3a163c0328553048e30741c88f3312fa264c1da90a092b30b2c4ac4515824203ac50f86b100f2163c5d480650b3a154c2b18a7b08ea145422a847702821a340e181590d860f6c3b98c1d0fb60cfc4354a7b8b3a09144eac0f101e602bc4ea4a1f81d6048450f859d11f201e42c78ba90ac620544b34a1f8b1e019405780f301e216741228a1f13a929ce7db8454943f22d44c48cdb10d1283e08e81009417013c06541158cfe19f408a8cbc93f319d4336865b0cae13142f449f78cea19b4261865a93db0ce44c349e581aa40c20b8c17118e5277e33a866d0cae196c25f85e881f3035407c409f813e271a4ebcc250cb5274e0a884748e771cec4e949d5852a27540f085ec93ab19fc33a867d052a30c44e349d3941e2e3239dca0f0e750b7e78482df1cad274606a83e49197232c50549cd8cea0c944e349c980ba0aea255c23d0955271e2b9826a9387002c0f89098934b))) (q (q (ReplayFast.packedGroup 6 0x15c41d0483b90760ec41e18f4c907736ac1d58db6802f003c00b80829053015c5d448279c4e03bc767482580aa1eaa392cae7065e278214cc72505323bca411c8231bbe10dc6eb4823887610e476c422f8a96085a112c22f0449206e2b5856d1d451fd650b8a2512ba3e2451347e19d0e40246b9444583861112374c1e103ba0a52117cd43045e3192077c0ef0a5a00e437447df9bce37c42188dec8f7f35a41d583c11ad91ece1d583c11c9d1ebe1d58e828f57152c10c47a98f5210f42198f388f533c7421a8f148f071e0c6868d0f086234523c1c783087a10cc6bc47839ac610d46ad44ed844613b2223c5a90ba508ae020844720f508961158d3f044a3462115c7830456384a3c1c2310446398a392cef3086a10f4768422584620894693471b8b4e174a382cd411a3209dc69843bb87763b3c3828d3687770eec382837b1a710eee1dd8d3a8e0b0e0c1c48eca8def397469a82231c411b8677682771d351b7e08084748d871b0c69d8eeb07163b3a361c6c3070e0e3469b46c39a7e0e2476a46b192be1acc07d84e300b518463088d3f1a720df469b4611a1de0e141c58eca89db012c27645158552208a276c02d1fd607b2255c1e30d6110662dd841888ab00d468644038a4a391a1ddc37f1db50a1e75e8ebf06fe34d213fc287050236fc13f828686ab389c1468d9286970ebc1e08ecc86473a5c13b8e22863b389413b8e9884cb0c741328ed506f63b7a18ececf1db60df477542759c363a7413a8e2a8577119c23a42999fb6376a132c381070e3b2a12fc7051ff108d682684ed204d07ce23b841708e9056e12c90c682ab045416e41418a7e282a075c2b715a1027e33f867d0ae609ac04f809b036d032e25c8654814f032c05380eb0a2a056c4fb83391051046e6da811b07760f441e68f4c819703ac15b858f0282032c0aa8011003220ec370807f07e201c4680415582aa056c09080a7028223e407582b713ee163c2c6858b03e6270c3088517046a0e8412f83390f51097e11a867904ca2b6c57a8b0108d22ed41ca8af90bce04ec2e481271c0d03ae065825f01d60ce43c740eb82b60484053814111f2163c2c6858b03e6184428b823507421eec2ce84731952048430881410b1e16342c58679048612ac14b80eb175108d633a823484bf056c05389f701961e840f986c2846b12dc1918bc1083611ca0f9c121014e050447c858f0cea431c4638cb482ab029c0ad89f702a9056e3368121014e050433a867902b607cc828865b05360a644fc84c5164e07c42d990bf013e271c00d813b031e069411a8ca882b7097c0ad87aa82ab032c0aa425f82b6032c37b415b8242029c0a088f90b1e032c33a8169218e0c940f98fbd12ae056c461882908aa1c6c28a85c7118e368c79783bd1e79056e2c7825f0fc2032c12f815502b60adc19c8121028223e44c788450639056e090814111f2056a0aace4d02a9097e2c780cb123e032c09080a7028219d40b483250f7e0b0447c8825038a23bc3a286f3198e097c19c87a1063a246a12fc121028223e4065878f063a242a0adc81b04be231c18e8827056e2b32053c15b014e234419b8514814f100c0ad81410f66029c15d82b712250aee09088f90b1e097c15d835484bf0adc41840a78806056c09081410f6623e42c781f305360a644ef878303e2097c288808706960c740538355056e1c9467686de86ab1ebc04382b715a22b4c3ef40a7810e0d5405488cb014e360a28ac2b712f5100e0ad85150e36100a3d7c2b713b518460a081f3024114560ad82b70a2a1f5c20145158f66056c0e08515066e1842201c4030241184633686750cb6125482885bf10361a2c83187450ede184228ac12101961454201c1410f6623e42c6858b0cea07cc201905082b7056c0658897119a0cbc486415b819604840a087b311f2163c33a866d03e6196c14c87af13be12fc7de8511010e231c18e88bb0cda19d432d84bf0b1e056c3fa88d311ae233c09386de91a7048c7d58d828f5f032c3d788bb91760cdc46047af82421ecc33a9051028207cc06588f90b1e16342c587af11ba0cdc46d878b11aa234c463831d07e6209c46748dd8f1e100e201851683e707cc14d48d1856e254218ec58d0b160504090867905360a6446381f103e6097c18e48c78b1a162c0a0812105360a640f881f304be0d2c28b46118c221ede2a9859c82ab05544a5420b9fa20402027c04f04151ece06587b70f65230e4608339118d22fe2268476912f0cdc19588d090530adc4c3426584ca2bba361c6c3123120964a483391229206e15b8ad68ff300ec05d47dfa1262b5215dc4bf1a4a0aec82b47c585d638323e1c09705291ef625f865a8f570adc3d4833906562ba23d4cacf06622b6a3b9c1cb09dd1bde37b89190662243237bc3390d870cac48e46b1822a009228ac6b10f3d0e4633f867d139241d410e4141828216721aac2b713c5055615b8b04828319e41aa81411742158c1c880cb0a2a05543e086f70dc2162c2c790010cf23f1482b84730f761b0c1ea85b3059e04d4613893701d2354c68582ef220d1bde2c7858b20020fec49b451587220d540a085530196158c0aa858f0b1619e47e286f720ae400449b84730d8616cc61385150ff11b0e33c8fc50cda0c2441087a88a2b16cc61387de8833047421243db9aa60dfc78e439186aa) (ReplayFast.packedGroup 6 0x2e3a29ac46308c2134c29a8bc913b62fba377c9d502f615bc25d844d0c021edc00081a10a52134c5ce8411981e00dc35283c306f60e245f58cc1178a118c208456f834211fc37745358b1e15bc29a417b93aa068423f817b08621bbe1e08ce08b9b0f0c5f3417b83420f0423f8ce1034227541e183c108121ccc35e8bef02f613440bc818d182600dc1778fd482f7102439687650b4e14a4322817b0b99180600081a120020f041e18bee850316f428b41a1890611fc000835b0f6e01244ea84d3050210a46578b99194e10d460081a109e212dc30083a50b1e1a0420f800f801e008409b460180161ca20d0c2810852120c00086011732134c2c781a08c0340044f1456f88c60f7c61d441f8a86180428b428193aa11fc2418281083e329c204872d0eca1134600856f196514d63818c76883f1edc26d84d309aa2dbc23b85fd195e2e64312836b8b1e1a02140c00109e232cc1e48bdd1f824002000c5050aea15c4140847f073a00041b5840113aa136c26a8b6f0972192c5c0436b8a0a00041e084d3085210045cc81a080031edc4ea84db09b233bc6708cb30a5210c4204872f0dde107c3528001005e0dac5e48bf91989107e1bd8389198a30545e442818ae215e43db84d709aa0a046778c571966107c2358469130e2d8c1fd838912862f24843823f15fe31bc14f8c40883f32cc4ea840109ae13545c184c9078610f45f7818d18250a062ba89d509b6135c26984d5083e2dec1e083c917322f7429a8429087e329c5b1840907f61cb44a1876517ca0a042308767099914d682884c6883f15c4200c4f10b3d0e061fd8942842b116c21f847f17aa143420f41d58702327207fc43d17c63334664822b1809039e2c783e6809313f44ea84db09aa075402489e719660f241d78bdd1942443465380ff0e661cbc39686bd0db21cac3b28215195e14c461180e7080108564ea804913ce32cc1e48bdd09fa0ebc650910d194e026407f872d0eca0a04397872b03aa136c26a85530a6a1004021821481cf038c27e8519013244346538281017602fc013803b01ce09b40f5806f1771279e0248cab06d30f14659404980920da21d6c3c119d10da61e083bf19d101261e183ad13aa0754281850109fa146426989f713ce10c43528409004e00bc01b872f0dde0da41e083ab182633145cf8bc919a60634024809920020094086841093cf125427e83c10756279a4fbc3c117dd0eb64ea81d5075927b621884088093136c26c804900ae0dac66246a588621a921d6c3ad086e10c41e083c3075627b21d6c51907860efc1e083ab075a27b4352c3610d4a10224f6c4fd13cf33a45f78cd3221a3382204c4d709b2169c20443ad80720eb42988c32875b0f0467741d589fa13ec0ea83ad07120e1c1bd8bc519822fe462c805713ce2e741e183bf07562fac6728ccf13b6121480149e78f820f0c5f543ad83aa32bc1c08c9d071a2ee41d689e397ba0f2465943ad89f644245fc80571732140c28083ad0f82035405681cd20190eb601d84fb17f2015c62c8b990a06140427e84d313c632ac23e80f313b60254012816f075a400c65049e389f62fe462c8b9909fa134c208847d13c303544efc58f0e31276e07984e2882300ec80183df013212140db80f30175075627e89db19660f241e283af17ba32ac650910d194e03fc396876503aa0a060c6856f1801075627e910d194e03fc39986d9196614c4611828103aa41ac60040e7804e0104600843505e2039a07fc5a709ae1364208840901fe041c214912518010a061408c6093bb025c01249db87120dec281850109fa13ec1e183c107562fbc5cf8cc51792334c80083df0076015c62c9003013200944f380f300fd27564ea8cb68127024c04c871886d3136c26c836893ab0f0467a49c98c96148c2c14551868e17fc34041d78146075a030c0610aa1270e2b0855d0a2d26ae6b3859e85930034164499b9b0208724cac8e500e225824c9c98b00de243a2a8c55106ed263e493806f1335230603a80731181261e28284fd0acd26165ac89811636171c5ab49838a564452428c851114222e42e4885c90a3260444f85c710a126062e28f6c81af3ef406b83a48b6b16dc2da868092ff180434085b708cd035e06b875892fb40ec2a2805b00c207da387c547043516be314870e8b5b16bc2d6868092f708f482c49598d2e3fa22fdc0cd200917e62fd85f90a2d06761a6819d0e021b044ac40ed838e03b2381c1b307d103b638180ec92cf163c34d85a092b3070483649518b1e253e349859e929702940464937926e02a42e58b68926f17242e28b2092630dcc4d289258a9a1a021edc3db1e510ac61a882b10b2e269248ececf1dd210e46ec491b95160ce455b49158a0e016a411c8231da63bdc21e8ddc922710e476849119da63bc42198ddc921b131432e425f8cea19a42cd41cb8d1a072c12f490b8ac2157431949038abe158c31948fd8a5a10cc0838fcc91eb041c0828efc91df10f4077456f8a4615ba115c18d0455238e31b8a8691bb18045da42f5805a0bd246ac6371a41234e3048c8e883b1544633414b82961072468c05718d1233e2a58c7a919b00ec40a483b9b4e20ec1e083c9075e3692465c8cb119a0f041e48d98919b36741e78f1291973ccc78d83c31b41231e1d78f109187003400a808291772a741008a7c912f)) (q (ReplayFast.packedGroup 6 0x13545a7800f17f20a021cfc1890002112c1cf43b187c600bc38c439f9f82000430e84f108ed05ee0bd83e8871b079c01a810520490e1e2a2910886d70e241c18c9c85030a041b58cae85030e1c1c68bb883130a040c44381824a15ea1b4c5e70001075629785e2801f003c1c381d482df32541c38c84809305bc012402f835a0f7c2494001800200bc26d84d709aa01245bd8b6306d21c6406a838086d31354024802f09ae136c2c78b7a83030f8c1f2867902f706cc233404982f6012204ec58f07c501264ea84d509b600bc04e80491702172c26d84d5164903fe0ba90b0809300bc04e800113aa235431b8049092605bc26a84db141210a44d080ff024a328460083b1026e01045ee404989b613540178049013a18dc26c8b7508ba106c073c4db09aa224c44884d3169e0d7c349905717321a0204ec02f0002136c26c84d503020da404e8b7516de2e0420984b90409027604e8369005e000402480e686d300bc00087b709b6135c26c84d5170e2dec5c1846b16c6269c5c4836913bd060601789d509ae135404e8181170611ac5c485c716650da626a84d709b62dec06a894300e20e7a0c0c02f013a275426d84d502f62dbc2358b7f0b8e2c920bdc049000200bc04e80e789aa163c38c83e301aa0d641ee888307f61e6a04ec4d909aa00bc00084db16ea2d7404e871901aa0fec49e409d89b2135426d858f16e900be00084db09b200bc0bd846f06d2039c1f0809c81cf060426d84d916c22de41fd80e712810f860bd869906d21bb4017800109b613641f081a3034e13cc24886750e320cfc50243e1805e000426d84d907c226644ce83fb01ce23121f0c17b0d321374000802f06d21bb41f084db09b227f450283fb01ce23621f0c17b06d2275434c86ed0002049483580ff18010da6017800106d1060634a83e082f700bc00084db09b206041b484b5096605ec04ecb6b01ce02720bdc3e713aa17140bd43e789b613645bb8b5f0b1e0fec1f3893e82f7275426d84d916c22de41fd858f07ce05ea1b4c4d709b22d6c26c84d709b62dcc1fd80e71275060601784d709b206045ad83fb21fe24ea0c0c00103022c5458b4181830200be1b4802e87c312d43b588e286d300044ea836901ff0efc21883c3075603fa1b4c00106d10f761f1871908b60dc40d683ad09250da665083af196500be23684690f6e00bc1b443ad8c7618fc28b402f875a11b423487b709b600bc25a84b707ba2dc419f8a0287bb0004234846d075a1edc01784b7096a0fec2c783e712720cfc46b43ad8f6e11a423683690002136c1fd83ad0d3613740d389de86d30da45ab43ada1fe24a21b4c66509b6066c3318b4b132e184c1cf877500ca1c1c1a680e9213e2482000c00105030efc1b442038a5610b432682ed0e3500060008189875a32aa0c0c4db09b22d3426c84d509b62dd41fd90ff125500be23484d703422e144d18b55073e0194038909f1269003e660837b195d000600084db09ae13640078181005e2dcc5ad83fb17ca24ea0c0c4db09b213545ba8b5d07f62f9449e402f890a11fc007800113aa136c26984d9096613cc25a802f03022dac5a68b7906be17145cc8c9d194e2ddc1c184350aca2ee46008fef207d0606000800f08fe12cc01789d5090613c425a858f09a613641f481b501aa1a0430c809d02f60fec5b085c516bd05ee4a085c5127d02765a983fb126500be3db89d509b233746608caf08620dec5a9400f80020d6c26d84d909aa003c23f8483013a05ec5ba83dd005e136426a88a50092134c23a85f9030100be3db89d50ce20624884802e82f71214241847f00021edc4ea84d309e613c40bd83df07ba062462c9109036e00be5cc8465005e2e3a0c4c4d30a8a15345ce868082f7134c1b989310a8a2e7204ec505073a0dca007c00109b6135c26c84d516e62e1c1ee840080030004007809d2006278a04ec00f000205ec04e80a181420e9a0bdc00f06b601244ea84db09ae134c26a81a5034e06a427988ad16f605ec10183e908c20dc41f08b83087a10c4605818905010f8626a800f09e6135c5b183890f6e11ac4d38b89073f19940cd819f0cc63f1a140c4cb203a11da101c67907ba119a0bdc00f09b6135c26a84f316f6069c22d8fe0813b003c00083a102f6116c04e81b50cfe0fa204ec17b08be000426981b7013a2f520bdc00f0002275426b84d302f6113480183a10b9a10c41e18b5517220dec5ef846307be06da0bdc9d5001e00040bd41a189b6135c26a8b7b08d22db20bdd003074e02742e683c30a52134c5e78b91006e06dc352846306f62f7a007c0010f6e2754269847f090612140d085290c020e7c0bd846909e613c425b8281173a337420887b719ba2e741ad804909a6003c2048fb7036e0f7c1f0846712fe080a204c9d50a521edc013803d0d4a0dae1c48bc485030d6c02489d509a61024007841f0502009c01e836b08cb14a45cd8b8f07121a92140c00f083e3edc09b846702221514140440993aa14a41ad804909a60f042048535087a00dc1b083fb173e163c3408465083e138c3cb44098e161cb420489ed18151026385872d087a1024670417b834205ec226847d0a6b0f04609447d8dde06844ea80490c0205ec226846b0ade12ec2948485006e1a941e083c306f60e2429a8be517be11f45de45358a8a159c29a808d048a) (ReplayFast.packedGroup 6 0x31c35f87691109031e3ce80c709ae1bc4353820517a2058c16090bf10e903d61fe879281cf039c07a87b0840b1fb43ce8161018e1a9a0a2c4b9040903d60738c7900561a5425f884d01ea43f43c740f58dba027442740e798f2039c845802a81cf1e8c0a285f100561a340e1833706560ab43808745069a09ec07a8319078e1024280801103f60cac19a851100460b6c40c87fd1f460af422780e681eb00ac34683370be205140e182ad0e8a09ec380834d06560cd4349831b078e102440c859b0cba154c07a8fc910da01c43c844098d26434a1e3c69321a61f72156c6c10ede055c177860e84f7125426284bf20b61fb2073d0530f2100ae01583c7105a217445c87cf0cea144428085e500460d74346833703861fc413d8451023e2e2c19586c110f21c040b4834d01ce1e8415b82bd108a202418d815b04b21dc433982ad05b23e94860427b838619d424a84c1116e09ec3a286c10ede055c17786fe878f00ac19a885c85433a5471082771d8d00ae19c87b101521a143c2848f08521444011835906ba0f1c42b84d5067e161c3ec87450e9a1d2420486c10e6e1bcc3b7870710aa3fe431684990662212c0b4802b10a6040416c88470ee217cc876883105421d42015c4d50d0a0d3c2f88145135216ac8788fad0ea243a42e185c100550f1e28885010bca11a419f87d90a721afc39a809d078d14e61ae84c108a211a408f853910a5161e82d8499067e215420487d88a7305145c5448f86720cf44084409897605aa063c0c9018e123a0dfc69b0b3d04be0df90630e9a13541ac835d0f0210240a2869910d100ae0158539020e3f5435b869f0e5a1b342068587025e43e233ac35906ba05140a186748dff1a2c1ac835d0c1e26a42f986748ddf0d641ae8833020220fa2cbc35906ba17c42f985968d8f0eac760448f91260fac42041b183621a02216c48f08591ab6402836510011a9629681ea809f14fc0274699820222a233ac86b020222aa334c4970e41199600f850f20fa05a40738266813b0d641ad809c8cc712d4102463f86b60d7443680ff110118ee1da8f7c8b2f1f6c08087e8840b0d6c1ae8204896f12dc0b543eb8b2e0d641ad80df07d506460d581a5032103d60e69053016e3e9c07a829b0b36091480d416b82d63b8a30ec4ad093a22ca309c35906b60f92300c8630202226a2efc4fb0a0e157400745dd857a23da2ebc057168d10b62168973182d121e3408487084b16d421245cd856e28c22e5cb470632232a188c3570621171e87183a48b7b129c2528a668af7163c414456f819a16245e54557812a3e5229ac8e5056e28aa1b0c52d06c1146e47882bd142911ee37f847a89ff0c0c66144f38cd216f2278c9ad067e28a2271c3c1075e38fa270c4fd0aad136e2fb814519ae42aa26cc5b10849134e2eb85dd0a2d0d8601c8fb906c1132e6d88fbc891f0cfc216448b83c2015c1ac803b13b9120e1f88a6281ab035406783a488fb1a4c2d0431b8b22029a12bc7c30535001618d800504ad1196296875a88b31a4c839428985120a3e13e8bf685130a3c71582891b2d101e203845911c201d445e445980e601c44ae4407943623dc037896a86af182467541db809a0d5c34f869d080e447a0ebc3a703b6075c52483a28417082c7eb408b853e022a216c9732245107e19580a88837138486844138a0e13fc2b344119f7a20ea204c1430d8d100611790370b410f9e1118d3487c71ea43ef439f873e37246d683c11b810f8620c810087bb0c6418543c7909a02a4427845910a50ef61e383c51b550e7e1cf83c3079e3e5a1cfcf6507923d621c0c679104a0c2a1b5c2b5152909ce1e0836a84d30f0c1e78e54845302441a2834918be09cc6258381077a000c63a839f04522edc1138269063628bc1218c8284d309cc14a8268873f19fc338859a845308a462f827307020d141a48c83048e28bc13983bd000631d462f8381068e0d2451682c3145508a662f8091044208a41cf43bd99620f24651439f98422e4c656427399620d241a29147193e0ebc651426999620d141398269187a0e7c64f42739962317c625838104e60d241a28a770cee19c4198831b150a31d43568656873f0ef45ed438181220a7c625436b8eee0f0c1df8dc486d3187c84242818b123d520d0c52b0ec21c6a0cfc107086a169c207419b883a037c030419380822c7a0b9c5df0bb2145a073c1cd016e064a007d0570b41000626c8663033e066c26b84db0cca00042df839f01ce003c5b981a108da267c5be81730702281a0b9c4db001e0e7c26b80e709b22dcc236846902e600020c4c54506e505ce84585e6801f0624073839f0002136c26c817308da187c5a6800f0a360a020b9c0e7096a12cc1b4404982e60122073c36b07ba136426a84db073e2dd400085bf0cca066c0cf8663169e116c073844b08d626845bf83e10502019464843e189b6135c26a8b7b21ee01845a78893112230542a283ad091e122c359897d125a2bc48a38071175e2eac14f8bb081cf0004073816f8c3e11da073c39f06d6135426d8b4f05022fe42838b6f09b22dd423083dd09ae2dec000816f0bc618dc073416f873e135426d8b4f0002188c0b7436b89aa0e7c26d8b4f000216fc332819b033e198c4d083e116fe0dac64843e189aa0e7c26d8b4f0002187c00743dd800214bc27d839f09b6))))) (q (q (q (ReplayFast.packedGroup 6 0x5ac284821b01ea01ac00f40f5802200640718081013a0d6415e82868193007c1ac8b950c52351407a8d46813b019c0b587fb01921e343ff818107ea027440041818ffe007c3d28143038232fc403846d013a201435684da81930d645f28801003e006400887ff01062e54314827a80e716243e9406b8a02004431481fb0449019e0b5835906b601cc033806b03020064284821b20be076c156806501920d645f2801f06fe0e0c1c286ad1e3211b430f820907b5076e1ac8e6b06fe39a2035c0190a12086c82f87ff10be0dac41c406780e600640b585090436007c1ac86230c520ae43ff87b910be417c0358067107208040ed8e7d0466397a0edd05f10720d645f2887b02d6217c100878703b60b0c73b851d05810b0e0b5885f0402007c306851100460d6c1ae852905823a2c74085a708620e547ef863f05860b6473342c18402007c306853b0aaa08cc3ab85fb0d3e1b9c621836e83b7007c306834f06b60d747428e8d1d2239ec1cb83990a76147c2aa875703b61b3215cc065003e18a41ac8b94855b01d43d682010f69082600f87a50d5a201c3fd846b1006129421a84e880e708243d280730f7105ae00f816b061e004400c8083055a007c0b5830f0a0200440fd86290c4e1ffc112907320c90ab600f816b06b20c3c0088019010618a45ca420984121e4c03787fe841301d4038878c82d7058400f835906ba04041568209018e41941f5816a80e701cc3c442098366184c1ac835d020205ae8258359057205ac3d2878d0ffe1ab4104416b86b20af43cc87890f2a05ac3c942b9a0960d641438d350f261ffc03787b8855b0584156801f018e256483242ad80220064041895e82d701d40b5427b86b20d6c6a38d4907ae352a104c0711a8d06067878f1f076a3c9a0b5c3651a8d058617b801e828b351c1be8d4e825f0dfc1c58f2481eb0dec6a540c986b20d747918f1506fe3532015c793038e00ac34784ef01921d1c43d86b507d61c2441c40c981920fdc71483d881cf0f9c72e40c78bfe0c2a015c3ff01e9007e0c0835b06ba0ab404e801f08f203fc43783ed0c7d007e0b082ad0a22140401581450bc605ac073801f013a031c1ad835d099e082413d83c3025e3e1c1e38db8825f0d6c1ae8431025d09ee1ad8f4f0b8a22641f6888a841305140158161055a144428085e3013a031c1d583af057217147b2401f803e00441ad902b058243fc48b83ab017636a20a2c2ad013a082413d816106be06040a2886c84f709ec349818106b6051487388371d9a167c15a831b0ff909ee331827a878f10cc0c68e0685830d6c1ae8f4b1f0610c47c542ad855a058401585110a020f1c2f482c0878f0d6c1ae8f4708623dea160c35b1f010ab60b08181018e00ac288850106b60d7407382c108f203fc33185e310f217141568f58858302740b080c700561444280827b0bc60ae42e28f97076a3d6215cc8b3072a226213dc18101ce027413d82b8828b00ac0a242b990e60e5443742ad86be18fa0d3c63920a105ae0d384ad02d61fc213dc6390d2a00ac28885010bd2195a0b0c02b030221c40b088a1028b18e4288850102890586063802b030221c413d81610d0a0274446835d06b603fc44e862d09ae439c41e85890ea21c9c5f483ed10f909ee015818110e219141ae835b01fe131c2888501005619142f1835d06b6060443880ff113a127c428835b04f50606198818084f73e2c7b083b51f3905ae24a816b0c3906060c0832f0fe209ec45b84b7116600ac450809d11320e541ad8631111509ee27280e6834f12c425788a08303060433180e683030604073869500560d641ad908b04f6137487e81a707ca0cbc3f387e50f1612741ca83f11ef909ee13d90e701cd09ee073908b04f60cbc3eb427b892a039c8458181018e0cbc2cb809d0fca162434684ea82c3031c015835906ba05820c0c0e721160cbc3f54163880a31720b0c5f10be618020abc3ef0cd105162f49050818f031c073c02b08ed031e015889f018e039a097c43d1b66063470140e7813a2254015889f0a22008c280801106b20d6c1ae80e71162198c25b85e3207226247a88435026e37ca073c09d112a0d6c1ca89891e8d031e1af88868057031c0ab879f0f9a00ac0a288b10a221404287850901ce058c40e8161116a1a3c04e889501920f640c08843213604bc3f74181818e055c3cf82b702c2256c45a41618056058c31c86950f79055e0638161116a055c42185110a02143c28480e702c640bc40e4163818e107c43b4161903e00aa0abc0c700560514458835902ae1a3c3b987410e3e2f945f4889482af031c1ac835b13a20fbc44a412f82c2126c09740e78572031e015835902c60d6c1ae81810d2604040ab80c70d16039c0a282090b3a154c13d8c4f0e8a1d043b7871f183a21944308be91fd21bba13dc68b0f8e1ed424b84e70e8a1dbc60e4205838a30b20b1c47502af039c01581450a220064280850f0a1200441ad84bf08d2228c43f8b2f103e02743cc807f111e01c41ca8d6b1aae0f2c6b640c781ce00ac1ac835d114e040443387cb018e070c1ad89e11126050c0a288af09ae055c37890ed03fe417c42080cd0d4e05840b187ed10ea131433241578d7e055c10288750656215a102c2050fda048c42b4205898a1022063c7cb06b20d74080886702860514457879d0382) (q (ReplayFast.packedGroup 6 0x24c060469180762ff405e417182e20acc0db42078b2e4102090c121040d19061ef81b685d338f471682e91b99154634885508c7b19047ce46058c7a0a9220dc41b0c0a0a9234cceff05ca37e20bec17d08a2117423a468b8d3611da340c59708a119f613884508ceb010c5ff435388820d4a339c04301ed19be2cb811720810f961f283768cd337f46fb837f1a21181e3038603054915d62ba85228c8310f421d8f5e84fb045c228426384c609b413e81390b3909f632082630b3a090c13e46659fae11d2320c26d04c618ce86b81fc87df0f5c32d41b59e360e2479941a9835206d407d409b8136038215dc8d308e90a3e0f982ba850b3a8c74f83ab1d490a0e1f7910084fb0a141418da084e3133426883ad1ca5098e1478263012e09b413e803b017a09c482f828f04fa167411f863e84fb09f413886650b22167c31986930c811996138905f04c609f413882a90b3e1a4c31986650c830a146918e5501d21902319c27d0c6519961388c0704c60aa42cf86930cc518ce14286331a45198e19e833b1401197e0c58185036d098e13e82628c830cf4493415382a606da31fc055168d18e61cc82c284e309f41368271050a387c1338e4f1c8a0eac72a463398223912131c271050a387a064c73d012e141406482628c632fb4193416d812a02f2064c161004a08740b682cd019118ae08880248c3b1a44160865487530eb41d4461392d225944b5896d050225c21aac5f7061509fe13f83551dd9184615984668c1f2e4c14d46018c420c6218ec31d1dc117ee71a8e6b04423afa2fcc4670bef19ac33c859e8a6f14ac01a85368bdb38dc76182211cd906ee58181ba8913241415a88e6875315d41d441b1891206c2248c3ad0921019e1a280670a4517ae41a83f507fe298a2f4c51312b241622f1c09d07063f222efc56d21b5099613288290d850d2e4c8834b1dca0eac76b45c58d620eea072c2e701c9170e02e8059036d07b621e80350a5607b447e81a10d9e1a14396809d0b810e2e1c5823108c917062d384c68b6b0c7c0db45ad8a5241da09ec13d030606da288c2f111dd03fe0ba8327064a3ef44f980fe891f144424744db8a22136a1f3c51107cd0f9628883e487d714441f545578a22155a243c511090d1096288842489ff144427f45ab8a223efa2d1c51112fd025628880948b2f14442da45958a2216b22c3c511133515462888550827b144409e456d8a222e5a2aac51117a5081e288820686cb14441b241178a22045a1adc51106b5153e2888fee8a9714443b345498a22153a16cc51105b10b0e28882c28a7714447e545398a223fd2087c511021d148e2888680836f14440db451f94ae28c452e8a5102ae296a28ec5110306168a28bc511091e0dda289c055047e4242288c67d0cde167a287c5070bd1142e0048b388a13089c36244478a560b9c22345038c520c6225bc4b716751406004874a89d7129c58744e9a1ae0d3c2cf44e7896a43f203ec00b00f9136e01d904e89af35647a0821889a7070c3468cba800b16a4291864b0ada174c3b286e301fa0012263c10708661032260c52f0c42255a25cc4a7093e2cca25bc9f109462cca255c3d11dad12961788de089373b2471082e71d6d126629785ea891f017c5d34267814615e4133444985b63e8a20fc0b901620aca207c41d19f20182204c52f089216c431085e887e3041c207420b8416018446943ef8cf219b431543eb8ece0a921f3c54703be14bc30d8fcb0b5a15dc15243e58a922492008c01109a50f6600885de82e700440b943ad80220eb2007c011001d0126008804887af004448143c78022242a1ccc0110bf10e4600890b4870300442554171802205c21bec01110410dbe0088bbe86d7004456c436580223fda1aec0110b290d6e008885886b30044857434f8022415a194c0110ef90b66008865e8587004480e42c1802218ca15cc0111f690ace0088fb6855b00442f6402580220092152c0110a2d06c60d781b083b7140c2858566838f071c0ed427b84420f9a065c637019508ce04b89cc8413144c104422580721a92000c00119190826301832884031a1464441dd8a960e420ddc6e11c4d05860dd81e303c2058482686e9102e0cd442441db856e0d320ddc1dd03c20cb41958295101d060634a81ba82d30d5c23a416182c205640ee81e1056609d20b0c1e303c21ba44158161067e0c840b487d082d70ee46ae415982b2058e0ef81e11fa50586198881682b31ba44058335105d03d62a3823f208d032619283210aee1cf204ecfad124643e2041cb6713fe128c5b140818b220e02035c6970c521682033c0110c7a19044e1402b936e0cfc533402382a2182463b401f870a3c3a008c1610021006634b9072802305ac033809d0046007c01587930022006404080c880570064284821b20be0ad40158838803f008c04e8067003205ac284821b003e00ae00c80110106032200fc01f06b2217c3c98be520be21ec41c80cd0b12080415286e70dca1bcc37e90f31ff221fc23688848047038c04e8067003205ac00f801106b20204011885f057a34d431486108047004400c80e301020274033816b00d60af469a82bd003e188c008801901c6020400f802306ba00ac0e3888508da11bc3dc887f10fa1d3c0ac85f70f061afc09b8735096e058c440406b802200640718081013a) (ReplayFast.packedGroup 6 0x190c50c40ab82ca02ac31783d30bea15fc3644115822a0b52046c08d1c4234741138e1483eb1a4c32d40e795022a0c0cb8a7481671644117408d81ce09ec1168d28810338cc1108e6880eb170c10c403f85260204349808d007e0d1c10f895f016619e42c6859100ea0744273881f1ab21ac423983e1061901d610f829301ee020405981f500f6051c2c8858d0d263f0426b80748167253c040c08d007e087c05986790b1a164404082a303a2257c6ac83dc8547020407b807b0166051c2c6821f062e233c15183bb0c7d0c5e04080b300f6051c2ce80f7043e14e42c78074810302340598591043e00fc33c8825010200ec18c877e810302cc10f803f011a205418c808081670a4c03d80b30577301c4e240b3811a167410f81bf052603dc4af803f068e1acc2ef9091057502b605680b300490a4e1498055043e02342e542938bee087c00b90e3011a00fc149803b0b890a4e2fb821f011a00fc40a83dc818f11d423b84430201030632583da811b1a5c10f859d0aba3fa404680f709ae167401f808d12be18a4063408d843e00fc2ce86970b3e3fa42ff90e3002e2094314830b119a0e4203acabb03f100fe10f803f011a1a4c03d859d0aa6030415a89ab20b2417c5418a7512ca29e403a84d28183023410f803f062e1674349807b1d86261c7e08abb09ce0e843638ebc807f023403d821f0182417c2ce8561007e18a42f6861f069a43fc0e884c3103e03e46f1821f20be01ec72e82931d923af445d8549087a37521a6c21f018216742b0803f00f618a42f6905f069a0ad454083f914f10d362ce808d00f625443148abb1d850a4e10f80f70a721bda132d0db01ed023603d808d1389030634b89590801023603d821f039a0584060831704ca43fc873869b0dda100411d80f90b3a261c1d08ca91f5602b40598539030a063404682b30bda06dc2b680f120761bdc33185fb056a0dec53c4265843e073407c80c100f61adc55d8293056a0e5482f81b50b3903060b081cd00f6087c34b847b21fe439c3ea86ed092a11b420080f904ca15842ae86290c3200fc1b985fb0d7e17b40e1834d028e0ad47b880c118190d3675e837b0699099634b85a1028e099448d4395950229d44b28a7900ea311a149c6ab05260e540e18aa3159201d40a1885a88f7073403d821f01f216742b0803f0c5206d455d85ec836b03d40da40f981f22f942eb909c880b16542e74201956a08045564395956613ac55b434d955e2adc5558aad15621a24202862d072a11ec1a646bf902625e2355c9750d56129c4bc46b78d1a1a245654663a03235122a4c03d118604da1cec39d13c1085e0ff82170122152231fcab7067e272a246c04909190cf619a833d13e918f624b84a9137518ce652848c8873129c21c432d865a0cec4f4460b868e0ae401281b702320c32050c049014117264d98a61068228f21b8c37117c9054e2a781528503293c51a8a6914c60fb414045b594d612844de4439896226f20abca3b147e291c515815714890dbe2c88824822f0e04012811706dd0e666c98ecf079a3ba2033c39900cd01ee03d859c851310e431e4023804611d203dc07b0d2e1adc14444ed8f5e39e218ec7bf1ac10a8e60384d6819339c41da8e7e80f701ec13682890a72098c06485b51c550a2e2a78b468193032418e908700f6151c13684d70511032606485b5063a0a2c03d826d051214e4071841304c60b4c732852d09da012c1118a5f00ee10a42e485cf1df1032618e908700f609b414485390192144c15140c985120c74136807b0a720a8c14485f700f600ec0ed80c921c6171615c83dc81930c74136807b051214e406445b5851209b403d8539063a16d41e082d28b6b0c7403d826d051214e40dd431d80f60a2c144898704da1cf47f4869300f60a2482f863f180e198a145c07b04da0a2429c828b063a06ec151838905a50c76145826d00f60a2429c81bb05a6098c1bd85d706390b4e13182d2851701ec4c3826d051214e439e905f0c7e098c12985b50712388c1458ed68b6b098c68c828b1a81094e1318252851309b407b8bc30511150e1498a5c8a2b38841458ec685770c6415d4323868e05442da8fd685a70c8c76b42a384c61c1213bc263188a31b413b8c1a84eb150c30540c9862e0a8203dc07b019209b431940c980f60a8c07b407b85ee1674136807b047a417c131827504ce0d2a03dc07b04a2157c2b182490512087c131826d04ea025c28a859f0d260b4c107820d0192099c05989e10cc601841dd42d384c609b413a80970a2a167c3498bed0aa606d41698662836b1acc0ff8091039a301c0da42d38d6607fc048826304da17141dd81cd06c60184897833513c22cf42bc9043064a27cc16985b3015204d47648e211d7a37540f68ec480f70bdc2ce823f20be0a24131826d00f609d2041ca0d01051ade1318fc10d6b167c2c5900106950c8e13183228543098c15046ad806e372a352c5f706111a7e11f859c82e3091c07b407b80f6078461e8cd9012e448407980f1037e05c423a468182861bd487642b1919201c44d940df81be0ac45b246078c0e0c32302c5950d01161e0da82488a7314c4808410f81e2043c15644038a5214b42018e5a868b14bc2ca85e4836b151c2c341a9836a3542060c3450a4614e43024093978606a4359895f0bbe010c35881cd2076))) (q (ReplayFast.packedGroup 6 0x13a439d8083141a0d0c34181a9027e03045a040a18092005c04782490002020405b8be5225e40bc216404982c2005c2ce808101e203cc03c806708ee11d400080b7016a02bc15982ad03e617e42bd8c150b3e278433881b7021e0284270804881af3ccc78983cb1e61033676383c11d79030e7b08f7706fe35f2040c0f7002e167400082450535019e17b8016805739bc7538f27019a3b1a00bc02b002e2fb400c40178b3a00ac2ae8561002e0d2422b8591039618e200bc59d206e023c000802b038602d42b081fb002e023430f81a70c3202dc3498fc102c20f1c32a906b1296148c1a786b301ce11ac26f81410a3e055c1fc9066802f0004015859d0c3e069c30c81c30ac202dc3498fc101e603c44a78bed160e045400b8117069d00ae00081c3010216440e5905f1f5e2f9406b859d0e1e00542a380f5210e0a44817802b016e023c5f686b30826159c16e852f1f4611d403390ad01a6030c25b40818102167401581c3011e261c00080b7085a2fb405a8475032e1acc1938325052204848008067215a03fa090c37106d2172438b812103520fe48338f350c96292a0cbc47508ee17dc00080b701e62d1c46880f9087e329407fc121032e3c0c79840818b3a00040e180b51fe20202069cf3b1e2e0f0479840818b3a40dc04780698bda02041e08e6f1c760884763402b8d2e3fa400081c3016a16742b081fb00d2167481b81c3000215842ae808f011a0a5400086971f82058405a80af016e2fb42cf86b30b160d3c4e3823301fe27cc2d984cd02421c5c5068451005501a62ce8b930002070c05786971f82167c2c5867f0b3a305407880f3206e158405a80b7011e187c0b0829501a609ac2a7831f1f4606640da8068833306644d841cd850a0d2c14f8e6d1cde0f0473441cb8002097484341c58b8e20ea0e1c08f119506d62f6808106f617ea040c0811d79066619f8a4a832f28342da402b89a200ac2e4835f1e2d0626871826a82cb1c8c0afc31b0695057651f898d1485050e16a88dd05ad05061408a5c8243291c53783411379045e1be80e788e2132446e866681a719fc08b40c389ca12543198a0c815b14342bb82750a4501260248025099a09f2049c2470b3901de0b083c70c424142036c06d19fe0ed4682406d879e0edc6b6406993d60cfc590406799c6133201fc20d20bd006634980ac80030004349806900f6167c7e081471d862aec87f881f098641ac56189cf1ba9000600c800120be034c873908700d200fc03d859d0aa601b4106895d1452289c51284f1094e07341988647143217c4033406d80f600042ce905f01ea0aea033c3231441006600086970b22421c22b803f00f600642b2856114520cc450c826100cd006600c8000800f01842a288d306e50006003806900f601b4034859d000e00040e8869b1f82040c03b83470d36074446986091fae11a408081df0a8e356420c85bb0ac60eb41a7852280ef01ec003869b1f822b0c0e180c30d6e01dc2ce8553047618fc2f183ed15710006003806900f60004036cec3028e06fa000c07b0186001c34d8fc100ee16740e8810300d201b40008553012611a4090814101ce134a0a0c3ed1535048635b8a79156e2aac54c863f040216242f986ed0eda1c545584103a0763054853409380f601a4003859d0d363f04061806d0d6e01dc2a9823b031218fc04980e787120e0c78740938386134c7e48a9e80ef2ad41f68abc80db25ac6ff86131e2611a41af896e800f001c1a380c30b3a01a401f807b00da3c4c23b84750852234c2a3851301ee352c26b82391c6e0d841bf8f210d6207344e2406d800e1674034807b15762f94036909d039a18fc1fc89d880db144c4698386800f167400385470241001e03d80c300d2167401f80e300da2aec78980071d863ccc73684770a4a157c0a3842901ce03dc6a582490096024c640807681cf305479080cd076a3a941338f2a80db01ec03480c30b3a154c03689e104ce050c03281031d8639b4752829f01cd040e08184d30281050e2ce8be50a8a163c034803f00f603dc84e8093039a0924278414195460fe454c41218a2606d4132821c819b0a7c0a0406d92ea03340364103956a0fe456340cd92d60fe44ba40c38d2e01a403d80c30b3e051c76140c38d2e00fc03d8fc105ee3742055c41b0a4501a60558069047a1672034c0ab007e01ec08180cd145201a44a785910b1e18a406140698d2602ac0ff80910b4211644128068820707448738d590a8e1672066c07b007e2fea061ca13142a0c4c50e8a1b144a03342c48a2703320fcc1958a21039628643048120815b275c82840ab8b3a01cc12380ab0aca0c542b1895f02c20f5c4a78679069e0c342d990508157167403985650abe091c03d808f068e02ac0e880f70d62018c0b089c5047602b45078356815701cc04783470b3a15942af82470aa601ec4e2895f0d6603dc03d81cd0ada42743588abb0d7e19645f981c50baa05842f7828f0159023e584859c80e7140c2ce406d92d2065c4bb406980f600fc34980f70d66257c12f85a10b1e177c1f28b951435001e50987f30fee257450b8a29144a287450d81430d0e13540e28c49019a162403984a71c9208143a08743144215bc034806d0e3e1a9c38e837f06ce030c850815d0206288c1c9808f072e001c34e86a30d5e02ac0bc815f215a) (q (ReplayFast.packedGroup 6 0x1534185414191ce0ff452e413f860e40da090c61b0c2e0b0c2ca849882330004487411784c6145208ac2ed0f89043e3bb8273077a3d7c1e48da881e3300c078410388220a5a07fc0e3074103ee6eb842b1bb503e67108dd505e23b2207ac0e3074d03ce0798d9109563b4a079c0f307960f346cb40f39dea0f3c6ca40f19c8209a46c540e5932e2c6c09189fa81c715c42ba401d8e46007206ac47f0841034e17182ed1c6103467678e271dde14446ec40cf9bb20bc4777401d803a148a062c25d01890326847836a818b084c15240b580020212057c02d01c902a60258508800b0b8c00240a7848e140a04fc2c5066a0cb2047c1630651020e13182be81030a4433a407d8d2a139a03dc34709fd01e6137866080d31104834406584c6051a02ac2eb05da37c2024ce231dae0a346c8403f807e0f04649403f9e5a0eac799403b8092034a015cdd71c460b9475c40199db2388c1788dd6802f0af42444007807601f405d4001800e00644a790ff0d363f0425a889721ce015400381d1002e03ec06780010032253c873859d0a820da40d389c701ee02d47f88d590d363f04068903b018a257c2c5858521fe12d444b85f7097e130c8358079011e00ac2368561007e01ec4f9824100d2019203dc06907c60734519403f810200fc1a5402b800e000400c859d0bee005c4af90e703a2253c2a08d5906d201e404790ff098641ac07d80cf034e271c07b80b51fe21a6c7e080d1207612d444b84bf0c8a01ec07184730ace050c28c80690056206c2c1875f0db2020412081e9186d02060e68a3080f30c2c31483dc802f001c00c894f21fe1a6c7e084b5112e439c00b805585ee029a00bc001000e00644a7867f0b3a2e4c00b81d121fe130c0578541096a0da40d38b47118605dc2a740198b3a001c00c856503a203e42b0855d08de439c87f8001037e2fb42c5805501ee1acc05b80b52002133c24989f301e5015600381bf0cfe074400c856501f218a4873855d1ab2187c30c846f08da43fc00088c321c61c8c02a80b7016a03c45a38cf7099e1dfc0a9805302ea120404f83e3039a1c9202ac007003215940e880f9037e162c0e24019800e439c0e881bf0b16006407d80d5014e001c00c86b300aa06fc07b90e7046600042a085670a620a5202ac00703a2006407d81bf0b16035487380a7000e43fc00081bf003203dc05b81d101f6162c06a8bed0d6603440f18359023a124c267844b12be1a6c7e081030bee119c06285410b0a439c6ac85670a620154047808d00ca01e41ed82ed186d01e65268a5f14c226cc0dc896280cb28e40ae8a3c80ab257c1ee4019800e06fc2c5869b1f82439c289801900aa40040538553000e07448738513000206fc2a08b930032015407880af016a17dc1b481db00f2023c03280691f4602a451c84d312c101e6628860a80ab17dc40a830d038500660008007037e2e4c33f81d1002e02d405780f1070201e42a78413003202040aa4019800e06fc0e88001002e02bc07880b5070201e418c8054802f0a6c00040078b3a005c00c8347000e06ac0d2895f05162052003c083002e17fc00380190aba256434b859f0ac2000418680c9212217a40d1800901ee03ce1198ff10529035e1e58ee88193001c00c80170bee1852049c3091f8a0ae2041c0070032005c18c8664800f00642ce80071fe22e4c33940078002078c00b80070d2e167c2ce8561069e0b3c2c589590032020c3688294810703dc0c4829681030c7c14a403f807e024c2768227063900fe6b487e1044e0322003c019002e00040038be50b3a17dc01f8081083a40bc04140a18142365c8418d9281430284066cecf01830f3c77640a187920f0c76b40838002001c2c7894f13ca10b2040c5450616234c0a6837880cf033476140639a9608b471b404981ae0efc1e28f1a800f167400c80170092019c0f18055000e020482c852f000202dc5f69051004635940698083141a06a4060806280ab000405781e3016a0ae41a3805506a9024e27183af045a08846954067800203dc307859c80ab078c07980f100aa02840db406394220cdc59d404980320c6201fc2fb05fa0f7200cc0170002012403380b5015e058415c8019007e16742fb823d061900fe00090d713c200fc2ce855f04860a5482182cf228d006600b8049061e0064031823d02d1018e00b8049061e00640338001016a02bc0b082b921f60c34107806101ea0d6200cc0170092000403380b5016e1c5c1878fa5012605841a3847508ee16742af856304860a547de8063020203fc5f68019098219f207fc1a30d61018e22d811d00c60d62053c0a70695019e033859c81eb11d40f9810080cf05c4024c0170002012405a80af00ce1a7c2fb80e79f8a0e42033c59d0aca019a050c11906b1020600080b5015e0ae41aa40678abe1a8400b8001009202d405782090ac60a9405b834708ea11dc7eb88d30c121c5c10783eb06b2179420b82cd08a2082c1ce84cc8093005c01f800111f203dc03385650d2e44041ec82830b1605cc024847080cf03dc00b803f08ea012646985130b39005e00b800100921a4c7e08067038602bc0b2894e8093000405080810522012405b86b30c6210b2050c017011e012412481ff00ce167423a8001010202bc05a86a1056611dc05b85530bee0284030846718ee3294220841501a6) (ReplayFast.packedGroup 6 0x1fe2ce8531030a07ea03bc18d089a0f5489240038cfe19c42cd8003012207fc1a380b50df6019a001c18500ee30f410f8001008209dc114914f044a1b3c05e81530dc60264001807e80ef087c0c2826d0452453c11286cf0dc601dc03f8495000501fe000809100fe0ed46738c6d02ca025c0ec8c5480ff02446688ccb18c605940448097189a0a7c12a4077a2920a52001c0a5229e08a411286d50ea601dc00183cb19e631fc5d6864d088d01de33f867100ee406c0c2859a80ef01fc33b8671069202d403b407f800209ac30f844f225214bc04881ff0cf60104124813700fe11dc845906884d744a41354137808204dc000800c84d73cfc04842678002099a125c52f0b620d3a10bc497093e29ba091c1231d6a26c2091c1230a79082e04a809705fa07320e2d0a30ec5070e04e85c08347157c128412b887a16b204ec5a7020e1ae43a9871b02561744342809c832b4164033418b847e02d20b8c239041642420afcf011e1a0f0478441478a62090c2d740518a16014400481a3030e153a06cc64f1ec101ee297861f089601ec0ea407580ea1672069c171125e37c203dc6530ca216540a34077868e44a410b806680eb1a4c803895100ea15944a7889702bd01d60c58075098a06540ae80d280eb01ec03b8b9300e901ee00089510b261a4c0b08547206e42440a68009002601ec32e81a720a203640e18635038901ee0b0852f0ace0b047f8807b0aa101de03380770826173c0eecbed20a1071629890988317062c069818d0536062e7f98185848607120b9c52f051a159a069c1610d26196c1e381730cba14bc82c80750c02019a03ac07500ee091c18c407b80ea058439c858b0b1a004418c4075929e19fc2c890490b1a01ec14d80010316061403a84db00cd01ee0b087390b1616340089049098a163c2c88001052a0a6c12b826b0316061485f85b30b9e094412580d300f6077215dc00120b202140334213878e097a0aac52702a9050e0a1810083f3188c85e419d842607e2076c1c100e21a340ce80ec857317f430842ad9eae3d1c1dc8f5284630f2c31d407f846201fa0e2c239048a019a070c2031e91034e02880e0811739d40458eac800b001406981c4855719ac27942a38c9a193c77c42a19dea192c77b411b9f7a046a109c213071d01b60368c9885270f847eb42918b0e0942147c4031c8d0a3627d850e84d3396470782e51e15099e134826683f7010c0fd428b877e3b5a142c8f512a900167c98f911e0a0014759416b9ac205ac6ab4283859204ea137c263177505b605f804102d9071613781c48503018c761427d83a20e9213dc8db094e237a09dc041027509e671382eb1bb109ce1958a5484df12e424b8b3682af055c5234241887209044e0426584ca250c24f8948848312a4537413182620902134c2bd0a69099e47282b51201099625384971289026e153809a835f28ec1988a4a8093098c02441a3835e068a130cb4500a902be29580ae800b09e400241e383c618aa0f6c2f103d902b62b980ac827b010409e41a38346147212ec9c5067a0cec4e2424f8996099a108c5070c060c1a073d08f042219e4073424183fe024416c405580aa38f41778dcc84770dac10e423388861b7a006c00d191508c64688472844310cc76740dba25e023e524808f00c213ec06d421988d2109a055c1870155084e11382211a3d082e0048ff084133bbc1768e26840b10f47674201922210bc48941fd849a0c3c897408f949201840478915055507ce106824c832b13140ca41f189c2181c18a41e998e2389c77582311a75076e31e85b483a3002c5fa41cda06a13d42dc90c6839712bc25689c080df265c52c806f1241071625c8b3a81a7034c16f4115822a395c1778dd2838707fc048818b030a170c0e1416d830e05b20e1c18b030a155a0ded0211ac20f4467e41b9856e26ba0daced31a7a0dfc76e40d98582195a012c48f036e145c06c8024828b1a4c0b9412f87f20fec47d401f803e04bc0a2406780ce232a0b9c16107dd019e033869b0b3e162c0b941a980ca167a0ccc3d71fc9065e22e848682e73f04800803e80cf019c2ce4157867229ba046ca4b14760ccc4d8406780ce187c0ab85650d2e00047e08959002e05cc04685eb037a14d20b9c15d1195055e2b2861f0d2e3b1c764864b1a6a00040b98ec317da3f04828898f02ad062622d89a482ef34ec7138eeb07163b3a0b9cebd02ee34d2033c0670b3905960c690a880cf232c0b9800102c22fb42fb8189049207c423b847500ce00ec01f831b0132167c05d82b30ce22f1c0c5818518ee19040b241898bee2fb4000847708ea261c01d803f087e2c3480190010976163c7e081d302f619c4231802f036d05ce46581730492093c0fe417787123b0a0b9c001130e14e423a808d11a605cc13182a10e7a36c44be8157050e150a0b9c173143628941ff88e0803f3c6400f8d4482eb0fec1fc88ea82e7101c3fa416382c605cc1e683cf1e7505ce6d083cb1b3d05c617182ef1bc102ae0988183091e0092051c57901460ea405541698bb6178415241639e363c5c1e88d98802f005c0b141659196402c01f40c98b2203220b1c5cd11cd05760218ff082af23cc24188ea82ab30fc0f5403f807e3c6c4638f1282a7063405f414380c2050a06ec3e901ba42420a3c5550549050e469837306ea)))) (q (q (ReplayFast.packedGroup 6 0x344c6bb813d1afd03462af802318b2159405c82dd0d361a4c18d8bed017e061400080d101961eca068c55f004631642b280b905ba1a6c349831b17da061405f80011caa0ed472580cb887e03c4017c05909760b44017903a80b3026426683a307be0b5a011c18500a602e42b282dd0d360c6c2fb80bf087e11d40118c7702f606ac0d281b30196016414840cba05a07dc01f8410817317dc05f844b087e11340c280530aca02e41dd834b0196163c04d817b08e9032e2fb80010196247c7de81bb01a1032e34d84b301fd02e62fb80bf089602e434980cb1f820a2a05cc55f017e05bc62c817306960f7c0b640478172011a0b9c001087e2fb462c81630b1e1334017c4bb076200bc0e98485036d05be2af8c59000240ec02d816d05a202820b6c2d70141058e04d8c38817f02fc2b2869b05ba026c02f80a0828700d40a14153832e081c164849108ba06c2014cd8d1b0a37240148dc3028714dc36b86bb0d9e1cb417881a1033e128c7ea413d8a6e1b5c35d82f103420cfc7ea4117820e169c63c840c80af09945e0827b095212c44a440538bee091c2b28001022e1f040298057027a31dc01d413d8002158c5fe85f70aca157c34d809b05ba0d2c34d801c822f091c465405f85ba1ad202cc47502020c5201fc1850ac615942af8001047e25ec03085f705ba1a6c23a891f00b217e40a1826b00ba054c7de803e80b311dc21f8ca52016071415640038aca08fc000800300be016400284770136018407583ba80b3159402c84770d360b742b2805908ee026c0308003047e0eea051c13d2231017e2b2856312f6157c08b88bf08ee11d40b18001008204c40e9805f00020b440514117800615942b1897b047e1a6c04d806105ba0a1a051c21d0b220f5411d405f8082083c0a88fd7012a078a001c117023e15942b1897b03fe00040018d8f00be25ac47b8ab503821a0454c820d002d017e2b2831b0472158c4bd855f052e016423b84730d36026c0518ca880b315942b1897b089a058a001c117047215942b1897b0002017c12b8295000604c48544003808200040b0847708e6026c15980592152073c001405f8082047c0ff800112d623dc55a800503821a0423b84731532026c10781511fae050c0f1805f0129045e11c85650ac625ec08b4119862a11dc0558232813f05b408c400d801a029c04f844b00021a440b1400d82de027c2258245089e1104000861f05360a5412b87f90322003424589170bf211d20b7c0a70a5e187c15d409f8c3e05cc0b7869b048a00040b0852f0b3e3fa42c5834f05da16cc03a8227046a027a176c5650bcd0bae7738dd904a60884413424985fe0c141244159853a05641ae4075929e0bac03a806501ad0bae2c7807500ca19b433c84bd051703fc1a54237846e1ab47114237807200d46eb40d781ae3bb41458ef481af035c76783c51da5035e1e080d68127078c049422f859a086a109c21304bd0806037823681f7080407d891084231644108822f00cd0ba616b82d085cf14c40ca42e59f163e0c89b8e04858314bc16082a485c7192455b88ff00e225e202fc1cf20f5009600981612152017c00a80410306061c0124223805a088c0f542df84c608b40f542d985b2179a16ec31b0b3d0b6634982d8842b0b941c6415f85d208540d182e502bd085617384a482a708540a9407b842a01ea148c215052102ae10a80aa832f08540cb42d9842a101216bc2150cbd009610a8024814708540514121842a0482103c215040d03d610a80f4803b085400e40e3842a038a07fc21501fd02b610a80ac85ab085430242cf842a0d12166c2150b850b2610a8424858b08542d14095842a0252161c2150b2d0b0610a8594857f08541ad42af842a14ea154c2150a4506de10a81b68547085433742a1842a1a4c31b8554851b08540b08fe50a9605a20b2cff10012059213bc21505520f9a0eac41303a909ae0d987c884bf08542d541ad885a06b412e42558b620d4a11bcd371a820f0469d41c583e63dfc1d98f9081bb163c5b280dc8213169c21a8108835b096419081ad0389089e12b87f90535085633f86710b3d04fe2a3813e8167077c1a78591042202ca0fcc44b03f1035612185028037116c00d404d809a14fc1138558803710fc06a801b0429027604e840c845310f4114423194b20af449041b9857a06e2114c529020a16a4354420b848643820fec1bd026e35741e78d0283df098c2ee8a1a827b149c399872d0db21d940f785810e350146028903c8007000c09e4051800601420f9c3c1046107c6001836481371a6c7e0405980b2026a0f0c95703e1028e0f080a2824314bc09040ab808202aa0cbc197040d06fe0fe8250818b078406240178002005a075c31b037d005e075801703e60c6c105894f0fc5082e15b8339129e2bba075c0eb121d07ce17b801682332c7458c83f70231003e12f81610d2619542ed800e83b3000448f41cd862a07cc18c41a39c1a38441e08dfa812307fc04882d100b2017432f416d99f60fd41ff8b24817f159423b40bd889e307c043908b046d001605f8041017a2ff404c844d02c2110c280848d000605b40d98bff030e113c214807f121a245c4ef891f000a0734105830300cd0596848806682a740b415781a3043904de7af8d7b06fe3dd2052ceb11a660dfc756409785460a82044c61f0bcd) (q (ReplayFast.packedGroup 6 0xa41e78361004a0f2c1da86cf0e5a1b6c01180530ac615942af803908a211dc239869b0136114c1728fbd002619a406181b5005602942e0803f1d1235d40268f728027118481d8013003900e60148019043e00cc1e083610796008c029856501ae0b746b7869b06fe11d422d8f6a8067009401185650852208c0758476804b00a400c83cb0046061400c8029076a00040128f8b079e01646e340258046087c00c8029076a05840cc856507820f3c012893706c100960298023030a00640008025005600e4020809b017235ac1bf8f68805736bc1bf81fc804b008c0128dbc8053061414780190046014c2b185650abe087c014802b1dea383c6bd8f9d0636000c0198e8f1f32012c21886c51f2100962af80010072009404d903a805700a410f8019044a1b543a9802b086e0f341b083bf1c1600641d983bf0046014c2b185650abe080c02480330b1e06246434049830a00046e180390136370c7c28041017100ce0b084430226027423b402b8052061414780190046014c2b185650abe058477c81a30636000c749802b085210ac23b8f9b0d36022a015cd7f01523e5a014c21f0032089436a87530dae1aec0118185051200a401583bf1f2e0efc783873f0962111a015c11f044a1b543a986d70d761b3c07e8f9d04d208a47854029843e006411286d50ea61b3c3968185051e008c2b185650abe00ac23b869b006600a47ce8f9905e20422019c161023a27cc2c581528053006410f802305120f342b2802b08ee026c34d811f030a014c02f80288057047c00c8023043e10a422883610066006401180530aca11d422d8137077e00aa019c5630abe008c22889f30b1616ec08e818500a615940b0869b08d208641d682a9049209d2015c0530aca11d422d8c86803300cc00c802b000205840118097033206141478f5f1eca10ec722821f02863d6c0248c7d0d9e1b6c06880531ac21594027869b1eae32940748264809f3c6c11e8e791eca061472285650636047c01185630abe058416a82a5009e05f415480e30aee3d3403c8eae809f014c6b085650abe087c23481631e8601340278eaf05e602b2068c0531ac2159418d85630abe058423984771e36117422d845f0d3608f47a182c5055239e402682a50aee3aba04ec69b02a5025e0158f1b006606140158e45006a008c7af80190aca0c6c024811f043e02fc065842908821a6477f88f51eb6079c36786d70e5a1aec08584a1025900ae10f855f0092025c04e8033006a159400c831b005602fc068823d0ac615940b082cf0d3607844e9912681a3058432281690ad20552065c023028a130205fc56505b1027601181850139025e0118185012e027672183c51c81025e0c2828f00020584011819900321594024803300a6087c63e86d50ea6027404b80bf01963d847a980e913022462065c3c508763d6204ec02305e2027205fc033043e0614147804918fa1b4c3ae80350046032c2be80be819700cc10f8185051e012463e86d50ea600d4011815509ee174c04ecf61078a3d6204bc0351ac6025c6ae402b804600ea00cc0490066047c01181850ac6159410f8ed31c463b5c11b852703d61b3c3968019013a00ac75e409d80460512015ced3023e01a401584c101f63b441cd8eb88033388c293811f046e07ac36a87531db2006404bc6490ef613dc0aa402b9c46047c03484c101f600ac1424049804606142b1856504da098c1698ed7009225ec75e40499da6093c3984033830a000404b803304da098c02482d31bae01045ff4097804606140008e431b9e391460c83d11b12016601c8041013602e2019c023030a014c2b185650abe058402c869b013602740018067017a066414780331dae3d7c6b08f651cf20c6c11186d50ea6080c7ad84430117044c0a94033851e087c04b803303d61b3c371811b00020a5c04583d1037a0b8c6d6408b9da6022c6d44097843e01040658ed31a6e025c01683b902aa44d476640cb851e087c0008161063602e40b5802d03d61b5436987530eba02fc2b4856b054a3d2c7a782c301c102fe0aa89c901b102e67de829518d5027602c869b0aca0b746eb4059805e00e46fc802f0072008c6fb83c51be500e60c280530aca00040b0800300ce11dc0028257023242a2017c10f0047061401780391c8a390427180b9030a00e405f855f004631642b282dd0d361a4c18d8bed0002032a01cc02f017e11340298039005a115201cc02f0abe008c62c856501720b7434d869304c6061405f844b051e10fc2268429043e07ac367872d00723d647b281a31eba041c23a8453081611e41d7839f00b23d3a01cc56500a602fc214844d087e112c05c826305ba1a6c017821f030a0a3c0f586cf0e5a00e436a87530abe008c1b18563013a37d409e8df8813b098c10f81eb0da61bac367872d0daa154c178809d1ea23d6c07483af01063d2414e8f15047a39cc14f8eab2086451c40682aa813b169c083809c807334346ad81171ac500be2af802318b20d8c2b280b905ba1a6c349831b04c62fb40c280bf08960a3c21f844d0852014c10f80010aa6034411286cf0daa1cb40788039076a0f3c017816d08520e7c7c081a300b2041c23c84bb08160b4407f416d8ea604f62d3877881ff114c88d402f887e3dec0178dba807300e47c78e0b1f2e0bc40e140f184c600e41b083c10712) (ReplayFast.packedGroup 6 0x8200dc02704f2006c01a40278042090c02c40219d9e00c400c8429004e00840198eef087a376401b8041007100de0188ecf003210a4013802100663bbc21e90d51bb100ce30f802f03aa0a8426c4021803200fc0188429004e00cc01081130296376401b80571d9e247421e8eef049601ea01fc019006210a401f811308e600de013861f006d00fe01884290032108c013805d208216dc209825f0c520842019c54508b644741b98015208216dc209858f04bd009e013801b80360062013c033004e00de6ec8031040a3bba013c033004e09e401aceeb1c4e148402e81e91a763b6c1c28cb905e900ce761803300ba07a405e86c3041228f2019c019008a4352018c0591d8601740188dd90032110c20486291dde00cc1dd808700ea2612019c4130ea900c600c8ec300b218a4018854508b60dcc04d84748063017469d8059003200cc018853103f60eec21f80f700dd00ce02e8ecf077600d4713825301dd00c60ae8398804f006412a8ec280330064013803f1ddd009e2df80190f6e3bac0188dd9089a035a00ccee700ba34ec0198eef0b4e00dc713802d0a5600646ec80cf020e10d401386cf0dae1b5439686bb0ea60fc4096871b08f205e42518645099e3ba2013c0191bb200dc71380331dde017429b803103d1006602e8d3b006e389c01680331dde006477581e9004e44cc37c8ebb022204ec13f402780323bac0198eef1dce017469d86d70e221b2c767401980ba34ec01b8e2700663bbc7738ecf0862009c75d80191cc202bc367872d1d864464314855a80333b0c05083010c52151c000847708e6035c2fb809b0032119a013c193004d00e60608d92806f3b3c776807f079e364a019cec300663b9c05e82211bb100ce02e8033043e3b0c01b819d00b607a201bc0bd1bb214cc0fd8037007100ce01980471bb100ce01980590c3e173c2d982e11d7500ce7618ecf0066389c3db8eeb04862902019c05d03ca11940bb80330775017676180a700b31edc775401b8696006c06b4047817a3b0a01fc44b01ad00e607982551dce14cc311844b03f2408c75d807505c208844f7403782fe364a01ac11f04f100c67738035023e3bbc76180311c4e0bc4776803707760baa01bceef00623b3c01a855306c600dc10f8038806f3bbc71382f10b4e3b3c219803703da06842c089828073389c1788433006e067480a83511d76114c0514031806a3b3c2988243028e07ec1dd8d9302561c4c35e8030806b029c7614027819a364a012c293081e234a009c08700720094072400b8016004c02e854700061e9c10d40138016016c01a826d00be016402e8301036606942a381df0c1a000400186970ac20214848821b0b2205440a4902d18b2097c151836b04b603141d6802703ae16941f1803f07b6260c61b815d009e01b2005c003001601742a3821b02a2424487384748017017402f80350006151c10d81490366062c84881ab00c6077c064902d0b22084c34b8561018a002c237854703be011c16a801304e1018e2a3805d0006086c181830100be077c0d29091035614c40ae80b30426063c0d64035806a000c09c40358316151c02e800304360c0c17980290002017c02c83011a6a00e475b81051c4200d40178ec9009e264c163405f80ba000c84883010366069481681f111950166001805880b7151c01740598a8e017410d83030602016406981b300be14c4031805d00b6424202fc30100b2151c031805d04360c0c84881b300be057a031c54700ba086c181830100d23fcc0318fa280d3151c02e821b0606424418080d30b22151c0ef812105b1018e04380750111017e297805ba0b214bc02d405980b2151c7f9805d04360c0c180844f1f45016e13b85d902b21d6202cc5471fe6017410d830302920c04043813b00ea01640148089093501667f9829a80af141427e80488027189430c801280a718a40018318809f23044ca401d842e0074536404d8b7a29bc2568a64809705d40a040498006159a01fc0b50462080201ccdeb1bce0f046f740338a8a00be00183688053000401481a90d36098c09781ee80530194014806b063200a605a802903521a4c131806314520ce428d40298e1a25642ce8bc305cd0096012802912a5003e001847d128e003a015c0030b3900a6092812913150096092812713d5008e001824c803b129c535401986ee016c0a782e880270aa41d680f4800700bc0198019003a14b40098025019608f4001802b0046014c2af821f000200a405f842908820d842fb8bed01ae167c146869b00720efc02b8e0b1ae63c1c038821480733a3c7c880a91af500ce015821f0032007411286cf0e5a004c01280cb004615941e583c1005202fc21484411f1a3c142cf91190d3631e2014c5650cda163c02f401d8052061400c802307960072014c019004606140148e58804b00940c28e3b004a008c0c28e3907960062012c019004a0f2c0128019077e3cca012c0231e76000c00c80230782382400c821f00561594012831b0026157c29682250da61d7401980530046019c2b180691e6e1b3c396803f013611d422984c70b4a1792019c1610c8a1a4c16085690b05000e0098053000602f40334013802600ae13180258046035a009c1850032004c01283cb00530efc72a40258032061400980231cb200761e08e508027006410f8033044a))) (q (q (ReplayFast.packedGroup 5 0x42442c88fe912b20dac866841300861124046402f8062167200ec005005604541334005802a0114000802f003a01dc0f9809900090076000801d00ee3e42002c041000202ec002803a803b12542ce802f0796007472a80d50075007601783cb092a0072023c015008b00e414d401d803200ac7c8801d045a02d46b940278002009c2ce40398b3a2e4c01c80d5007b000c0b24039972614c4001895900a6065200bc001002e00f42c98038807b00ac01e82bd067228f201ec339121d00e60158a61057a249a018c00d03b900be2ce80531e25005600c802b00510036029802f0a8e0032008c5ff206d001e00380030a8e00442c98031082640dc848814d002a069c16d85030d4900c600180070a8e00440188593212200040b085610c3a05c4048829a80230584008801b0b1600e2018c0030052001c349859f00060dbc46783ba800f00c4001800100ea014c003400d801a019a01cc161078e0aba018c0310c52000c3498fc10b3e163410580a1020600a2018c03100cd0046008801a800f001c03340378002012a01ac003083a00da00ec03500ea007401a804d092a245a00ec01d094e055c3dd8034803b00d424a8917000200744768a6f07fa072434784ef0e9a1c1c7fc81c7005228dc1b68273149500d60008035008a072c4db84b114cd00d60228241008e25342378039119211a401a89b3088a1b7401e81b8808f011425883371495011624a8047008a076a023c495008e12840c0832f21b2294a023c9b3009226dc24e89bb008e26f44a689b706be01f404282b10246021c6864049808e26f4024881f006a26cc46483fb129a0ac4042869501da06e4839809b00ae0c6464d4049808e11bc4de4047892a18f4022c63703e900f606f89b4807311a44dc40239fd24242002c005007211cc0118187031a189c26e4023800a00e42384005830e06340b381610306000400280b1057e04c403f802300e500e601c803d007f0004002403d80020a0c01cc04121aa00e42368315008211a458f81870306058420f81b706ae04040cd8061047a259a01cc0b102c200e423580ab018e0c5201cc0b700a201fc0c3818302c2107c0db80b100822c7c23b8629057200e40cd831080730c3c12681bf054e036a004c00901cd00de00180dc805b00b416f4035806a01d47268a70806b0b2c4df4033809e264c51e400f8082003c022829a801f00a40198133089a003c12e403380ca00a4022803d00660004043803522020734137807504c60be201ac003005100ce01e80450052000c12840318002009e0018084804342443d58598803714bc02440198036006406b822b0141006e761801b0006) (ReplayFast.packedGroup 4 0x8b401686d30dd6020c0748004801300a4003808f04b200040048fa2803335145eb8d50802b163c07c803a802702d400b8042801f007c009400980aa0984007800903c5001e00c859d000e005419c826680330ad400c4007800e005a00cc01d002e00640138339005d007615e802500ea007419b8a2a804b005419c8a2a80472e4c01e401d935e0adc0184019800e167200aca37056e0052005c697000a3fa47e0801700160ad415e83ed0031002e002801d002d000e0298003016a001403380250c32189401b800b00463fa4237803503b1002e02085470006061c0c1800b045e025416680928047000c7d88022804b00dc0128003016a019c2a38041007e04c409a87170a160434352821a804b000c05a80670a8e015c23984770d36074404384f90dda086c1d38024806f00dc31488ca806f043c226883b006e162c2c7827c806f043c226868b0b3d00ce0158072803b00dc1f683fb01360072000c0010065010e00082008077000404f403980020242018c001119100be0008900804f0004484401d800223a200cc001120d005600088ec8023004409f4005804e00e4002859d00a60a02002c59d001a1674029804717da0064017859d002a00040188005218e056c040801c800b0014017802b111206ba018c02b00020b441ea80b500ce)) (q (ReplayFast.packedGroup 2 0xc00680050056002c2c880230029001e000846d08de00ac005869700ce0d440038fe900423ec4007800d0022108c14c83bb0025001e00086970056245c01c89590041000600380670b3a151c015801920b2006c2988fa10001001e00c80670056001c2c88bcd0b3a003414e9059002e14642988009186e) (ReplayFast.packedGroup 0 0xcc465802b016a167402980010d2e167c00380010b3a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23875 : (runProg 6 (evenMask 217) (s23875,get4 s23875 0) p23875).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h28 h30 h32 h38 h76 h88 h90 h96 h98 h100 h102 h104 h108 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u94 := (R u30 Z1500 30)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s23875 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4224,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z922,(R Z5156 u100 100),Z922,Z922⟩,⟨(R Z2055 u56 56),(R Z6131 u98 98),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u127 Z3056 127),(R Z7145 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4572 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1089,Z5323,Z1089,Z1089⟩,⟨Z2328,Z6446,Z2328,Z2328⟩,⟨(R u127 Z3263 127),Z7374,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4799 u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1375,Z5502,Z1375,Z1375⟩,⟨(R u113 Z2528 113),(R Z6724 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3616,(R Z7596 u98 98),Z3616,Z3616⟩⟩,⟨⟨(R u30 Z690 30),(R Z4958 u76 76),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1824,Z5834,Z1824,Z1824⟩,⟨(R u38 Z2773 38),Z6884,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3882,(R Z7802 u104 104),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4292,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z971,Z5202,Z971,Z971⟩,⟨Z2131,(R Z6194 u98 98),Z2131,Z2131⟩,⟨Z3112,(R (R Z7203 u28 28) u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z238 65),Z4672,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1136,Z5347,Z1136,Z1136⟩,⟨(R u38 Z2357 38),(R Z6539 u98 98),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3320,(R Z7425 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z463,(R Z4861 u100 100),Z463,Z463⟩,⟨(R Z1494 u94 94),(R (R Z5550 u90 90) u100 100),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2545 49),Z6761,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3682,(R (R Z7653 u28 28) u104 104),Z3682,Z3682⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z5032 u76 76),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1918 u102 102),Z5951,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u120 (R (R Z2910 u88 88) u104 104) 120),(R (R Z6980 u28 28) u118 118),(R u120 (R (R Z2910 u88 88) u104 104) 120),(R u120 (R (R Z2910 u88 88) u104 104) 120)⟩,Z4048⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4356,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1010,(R Z5228 u90 90),Z1010,Z1010⟩,⟨(R u108 Z2165 108),(R Z6287 u118 118),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3165 127),(R (R Z7250 u98 98) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4737 u76 76) u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1235,Z5402,Z1235,Z1235⟩,⟨Z2387,Z6591,Z2387,Z2387⟩,⟨Z3434,(R (R Z7504 u28 28) u88 88),Z3434,Z3434⟩⟩,⟨⟨Z512,Z4893,Z512,Z512⟩,⟨(R u30 Z1519 30),Z5649,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u113 Z2621 113),(R (R Z6804 u88 88) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3758,(R Z7738 u98 98),Z3758,Z3758⟩⟩,⟨⟨(R u15 Z763 15),Z5072,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1936 38),Z6006,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2966,(R Z7021 u104 104),Z2966,Z2966⟩,(R Z4096 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4440,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1064,(R Z5276 u100 100),Z1064,Z1064⟩,⟨(R u108 Z2223 108),(R (R Z6363 u88 88) u98 98),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3233 63),(R (R Z7313 u88 88) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z349,Z4768,Z349,Z349⟩,⟨(R u30 Z1294 30),Z5436,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6667 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3505,(R (R Z7537 u88 88) u118 118),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4923 u76 76) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1736,(R Z5778 u100 100),Z1736,Z1736⟩,⟨(R u120 Z2684 120),(R (R Z6846 u98 98) u118 118),(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3823,(R Z7765 u98 98),Z3823,Z3823⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5095,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2019,Z6070,Z2019,Z2019⟩,⟨Z3008,(R Z7095 u28 28),Z3008,Z3008⟩,(R Z4152 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4252,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z940,Z5168,Z940,Z940⟩,⟨Z2104,Z6146,Z2104,Z2104⟩,⟨(R u127 Z3063 127),(R Z7154 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z194,(R Z4586 u100 100),Z194,Z194⟩,⟨(R u30 Z1093 30),(R Z5328 u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2340,(R Z6462 u28 28),Z2340,Z2340⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7384,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4812,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1390,(R (R Z5511 u90 90) u100 100),Z1390,Z1390⟩,⟨(R u113 Z2532 113),Z6735,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3620,(R Z7617 u104 104),Z3620,Z3620⟩⟩,⟨⟨Z710,(R (R Z4966 u76 76) u90 90),Z710,Z710⟩,⟨Z1831,Z5864,Z1831,Z1831⟩,⟨(R u63 Z2826 63),(R Z6907 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨(R Z3976 u76 76),(R Z7813 u118 118),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4308,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z977,Z5207,Z977,Z977⟩,⟨Z2136,(R Z6206 u104 104),Z2136,Z2136⟩,⟨(R u108 Z3117 108),(R Z7212 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u38 Z263 38),Z4688,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1168,Z5362,Z1168,Z1168⟩,⟨(R u38 Z2363 38),(R Z6554 u98 98),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3352,(R (R Z7446 u98 98) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z478,Z4876,Z478,Z478⟩,⟨Z1499,(R Z5565 u90 90),Z1499,Z1499⟩,⟨(R u49 Z2549 49),(R Z6767 u28 28),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3688,(R Z7659 u28 28),Z3688,Z3688⟩⟩,⟨⟨(R u79 Z745 79),(R Z5050 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1923,Z5966,Z1923,Z1923⟩,⟨(R u49 Z2921 49),(R Z6997 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4060 u76 76)⟩⟩,⟨⟨⟨Z88,(R Z4374 u90 90),Z88,Z88⟩,⟨(R Z1017 u88 88),(R Z5233 u90 90),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2172,(R Z6302 u28 28),Z2172,Z2172⟩,⟨Z3194,Z7264,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z309 15),Z4751,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1259,Z5414,Z1259,Z1259⟩,⟨(R Z2396 u102 102),Z6607,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3460,(R (R Z7511 u28 28) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z550 79),Z4900,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5704,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),(R Z6821 u28 28),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3762,(R Z7742 u98 98),Z3762,Z3762⟩⟩,⟨⟨(R u15 Z767 15),Z5076,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1940 38),(R Z6023 u118 118),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2981,(R Z7036 u118 118),Z2981,Z2981⟩,(R Z4106 u76 76)⟩⟩,⟨⟨⟨Z150,Z4464,Z150,Z150⟩,⟨Z1074,Z5299,Z1074,Z1074⟩,⟨(R u108 Z2269 108),(R Z6378 u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3248 127),(R (R Z7333 u28 28) u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z372,Z4776,Z372,Z372⟩,⟨Z1298,Z5453,Z1298,Z1298⟩,⟨(R Z2476 u44 44),(R Z6695 u118 118),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3542,(R (R Z7548 u88 88) u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z647 79),(R Z4939 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1786,(R Z5788 u100 100),Z1786,Z1786⟩,⟨Z2700,(R Z6856 u104 104),Z2700,Z2700⟩,⟨Z3848,Z7772,Z3848,Z3848⟩⟩,⟨⟨Z886,(R Z5103 u90 90),Z886,Z886⟩,⟨(R Z2028 u104 104),Z6086,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3015 u90 90),(R Z7110 u28 28),(R Z3015 u90 90),(R Z3015 u90 90)⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4260 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z960,Z5189,Z960,Z960⟩,⟨Z2109,(R Z6162 u118 118),Z2109,Z2109⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z7172 u118 118),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z213 1),Z4634,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1108,(R Z5335 u90 90),Z1108,Z1108⟩,⟨Z2345,(R Z6478 u28 28),Z2345,Z2345⟩,⟨(R u127 Z3291 127),Z7396,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4818 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5526 u90 90),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2537 113),Z6744,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3639,(R (R Z7644 u28 28) u98 98),Z3639,Z3639⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4977 u76 76) u90 90),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1844 u44 44),Z5879,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u127 (R u120 Z2841 120) 127),(R (R Z6949 u88 88) u98 98),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩,⟨Z4004,(R (R Z7828 u104 104) u118 118),Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4316 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z986,(R Z5212 u100 100),Z986,Z986⟩,⟨Z2144,(R Z6226 u118 118),Z2144,Z2144⟩,⟨(R u63 Z3140 63),(R Z7220 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z281,Z4704,Z281,Z281⟩,⟨(R Z1180 u88 88),(R Z5377 u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u38 Z2368 38),(R (R Z6562 u98 98) u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3392,Z7457,Z3392,Z3392⟩⟩,⟨⟨Z492,Z4882,Z492,Z492⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z5572 u90 90),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u113 Z2571 113),(R Z6779 u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3703,(R (R Z7669 u28 28) u104 104),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z750 79),(R Z5059 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1928 38),(R Z5975 u88 88),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2946 113),(R Z7009 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4068 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4396 u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1022 u88 88),(R Z5248 u100 100),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R Z2187 u98 98),Z6326,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3209,(R Z7274 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z331 79),Z4756,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1277,(R (R Z5421 u90 90) u100 100),Z1277,Z1277⟩,⟨(R Z2400 u102 102),(R Z6622 u118 118),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3489,(R (R Z7525 u88 88) u98 98),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z557 79),(R Z4906 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5767 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),(R (R Z6827 u28 28) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3767,(R (R Z7748 u98 98) u104 104),Z3767,Z3767⟩⟩,⟨⟨(R u79 Z793 79),Z5082,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1944 38),Z6034,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2989,Z7044,Z2989,Z2989⟩,Z4126⟩⟩,⟨⟨⟨Z159,Z4488,Z159,Z159⟩,⟨(R u30 Z1078 30),Z5312,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6398 u88 88),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u127 Z3252 127),(R (R Z7355 u98 98) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z380,(R Z4785 u90 90),Z380,Z380⟩,⟨Z1308,Z5484,Z1308,Z1308⟩,⟨(R u108 Z2492 108),Z6706,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3572,(R Z7553 u88 88),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z658 79),(R Z4946 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1808,Z5822,Z1808,Z1808⟩,⟨(R u113 Z2738 113),(R Z6866 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3861,(R Z7781 u104 104),Z3861,Z3861⟩⟩,⟨⟨Z902,(R Z5111 u90 90),Z902,Z902⟩,⟨(R u38 Z2034 38),Z6098,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u63 Z3024 63),(R Z7117 u28 28),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4268,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z966,Z5196,Z966,Z966⟩,⟨Z2115,Z6174,Z2115,Z2115⟩,⟨(R u108 Z3105 108),Z7185,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z227 65),Z4648,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z5342 u100 100),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2351,(R Z6490 u28 28),Z2351,Z2351⟩,⟨(R u127 Z3296 127),(R Z7402 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4825 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5543 u90 90) u100 100),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2541,(R Z6750 u88 88),Z2541,Z2541⟩,⟨Z3649,(R (R Z7649 u28 28) u98 98),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5015 u76 76) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1875 38),(R Z5915 u98 98),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u120 (R (R Z2906 u104 104) u118 118) 120),(R (R Z6972 u28 28) u98 98),(R u120 (R (R Z2906 u104 104) u118 118) 120),(R u120 (R (R Z2906 u104 104) u118 118) 120)⟩,⟨Z4028,(R Z7838 u118 118),Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4332 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1000,(R Z5222 u90 90),Z1000,Z1000⟩,⟨Z2154,(R Z6246 u28 28),Z2154,Z2154⟩,⟨(R u127 Z3154 127),(R Z7234 u28 28),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z290,Z4732,Z290,Z290⟩,⟨(R u32 Z1193 32),Z5391,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2380,Z6570,Z2380,Z2380⟩,⟨Z3417,(R (R Z7491 u88 88) u98 98),Z3417,Z3417⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4888,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z5582 u90 90),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u49 Z2595 49),(R Z6797 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3735,(R Z7677 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u15 Z759 15),Z5067,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1932 38),(R Z5991 u98 98),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2956 113),Z7015,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4084 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4414 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1051,(R Z5270 u100 100),Z1051,Z1051⟩,⟨(R Z2214 u44 44),Z6346,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3226 u94 94),(R Z7288 u118 118),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z341 79),Z4762,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1285 u90 90),(R Z5429 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6642 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3496,(R (R Z7530 u88 88) u98 98),Z3496,Z3496⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4919 u76 76),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5773 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2670 u56 56),(R (R Z6841 u98 98) u104 104),(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3794,(R (R Z7753 u98 98) u104 104),Z3794,Z3794⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5087,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2001,(R Z6054 u28 28),Z2001,Z2001⟩,⟨Z2994,(R (R Z7088 u88 88) u104 104),Z2994,Z2994⟩,(R Z4136 u90 90)⟩⟩,⟨⟨⟨Z173,Z4512,Z173,Z173⟩,⟨(R u30 Z1085 30),(R Z5317 u100 100),(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨Z2295,Z6426,Z2295,Z2295⟩,⟨(R u127 Z3257 127),(R (R Z7360 u98 98) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4791,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5493,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u49 Z2524 49),Z6714,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3602,(R (R Z7566 u88 88) u118 118),Z3602,Z3602⟩⟩,⟨⟨Z671,(R Z4951 u76 76),Z671,Z671⟩,⟨(R Z1815 u100 100),Z5827,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2745 113),Z6873,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3868,Z7795,Z3868,Z3868⟩⟩,⟨⟨Z913,Z5137,Z913,Z913⟩,⟨(R u38 Z2041 38),(R Z6114 u88 88),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u127 Z3045 127),(R (R Z7135 u98 98) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4228,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z934,Z5165,Z934,Z934⟩,⟨Z2083,Z6138,Z2083,Z2083⟩,⟨(R u127 Z3057 127),Z7146,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4574 u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u30 Z1090 30),Z5325,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2329,(R (R Z6454 u28 28) u98 98),Z2329,Z2329⟩,⟨Z3264,(R Z7375 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u1 Z411 1),Z4801,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1381,Z5505,Z1381,Z1381⟩,⟨(R u113 Z2529 113),Z6727,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3617,Z7604,Z3617,Z3617⟩⟩,⟨⟨Z702,(R Z4962 u76 76),Z702,Z702⟩,⟨Z1825,Z5843,Z1825,Z1825⟩,⟨(R Z2775 u56 56),(R Z6889 u28 28),(R Z2775 u56 56),(R Z2775 u56 56)⟩,⟨Z3885,Z7804,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4298,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,Z5203,Z973,Z973⟩,⟨Z2133,(R Z6195 u98 98),Z2133,Z2133⟩,⟨(R u108 Z3113 108),(R (R Z7205 u88 88) u98 98),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u65 Z239 65),Z4676,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1153 u31 31),Z5348,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2358,(R (R Z6542 u98 98) u104 104),Z2358,Z2358⟩,⟨Z3323,(R Z7426 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z471,(R Z4864 u100 100),Z471,Z471⟩,⟨(R Z1495 u94 94),(R Z5560 u90 90),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2546 49),(R Z6762 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3683,(R Z7654 u28 28),Z3683,Z3683⟩⟩,⟨⟨(R u79 Z742 79),(R Z5037 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1919 u102 102),Z5954,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 (R (R (R Z2911 u88 88) u104 104) u118 118) 120),(R Z6981 u28 28),(R u120 (R (R (R Z2911 u88 88) u104 104) u118 118) 120),(R u120 (R (R (R Z2911 u88 88) u104 104) u118 118) 120)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4364,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1011,(R Z5229 u90 90),Z1011,Z1011⟩,⟨(R u108 Z2166 108),Z6290,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3166 127),(R Z7253 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4739 u76 76),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1236,Z5406,Z1236,Z1236⟩,⟨Z2390,(R Z6594 u118 118),Z2390,Z2390⟩,⟨Z3437,(R (R (R Z7505 u28 28) u88 88) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z518 15),Z4894,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u30 Z1525 30),(R Z5670 u100 100),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u113 Z2622 113),Z6817,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3759,(R (R Z7739 u98 98) u118 118),Z3759,Z3759⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5073,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u38 Z1937 38),Z6014,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2976,(R Z7025 u118 118),Z2976,Z2976⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨Z139,Z4444,Z139,Z139⟩,⟨Z1070,Z5288,Z1070,Z1070⟩,⟨(R u108 Z2224 108),(R Z6370 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3235 63),(R Z7317 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z353,Z4769,Z353,Z353⟩,⟨(R u30 Z1295 30),Z5441,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6670,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3517,(R (R Z7539 u88 88) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4927 u76 76) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1765,(R Z5779 u100 100),Z1765,Z1765⟩,⟨(R u120 Z2686 120),(R Z6847 u98 98),(R u120 Z2686 120),(R u120 Z2686 120)⟩,⟨Z3830,(R Z7767 u98 98),Z3830,Z3830⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5100,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2024 u104 104),Z6071,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3012,Z7098,Z3012,Z3012⟩,Z4158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4254,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,Z5176,Z941,Z941⟩,⟨Z2105,Z6147,Z2105,Z2105⟩,⟨Z3068,(R (R Z7156 u104 104) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z200 1),(R Z4588 u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u30 Z1094 30),(R (R Z5330 u90 90) u100 100),(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨Z2342,(R (R Z6466 u28 28) u104 104),Z2342,Z2342⟩,⟨(R u63 Z3270 63),Z7385,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4813 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1392,(R Z5515 u90 90),Z1392,Z1392⟩,⟨(R u113 Z2533 113),(R Z6736 u28 28),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3632,(R Z7628 u118 118),Z3632,Z3632⟩⟩,⟨⟨Z712,(R (R (R Z4969 u76 76) u90 90) u100 100),Z712,Z712⟩,⟨Z1834,Z5868,Z1834,Z1834⟩,⟨(R u127 (R u120 Z2834 120) 127),(R Z6910 u104 104),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩,⟨Z3980,Z7814,Z3980,Z3980⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4310,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,(R Z5208 u90 90),Z980,Z980⟩,⟨Z2141,Z6210,Z2141,Z2141⟩,⟨Z3119,(R (R Z7213 u88 88) u118 118),Z3119,Z3119⟩⟩,⟨⟨Z268,Z4692,Z268,Z268⟩,⟨(R Z1176 u88 88),(R Z5374 u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2364,(R Z6555 u98 98),Z2364,Z2364⟩,⟨Z3357,(R Z7447 u98 98),Z3357,Z3357⟩⟩,⟨⟨Z483,Z4877,Z483,Z483⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z5568 u90 90),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R u49 Z2550 49),Z6771,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3690,(R (R Z7660 u28 28) u104 104),Z3690,Z3690⟩⟩,⟨⟨(R u79 Z747 79),(R Z5053 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1925 38),Z5967,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2932 49),(R (R Z6999 u98 98) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4376 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1018 u88 88),(R Z5234 u90 90),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u108 Z2174 108),(R Z6310 u98 98),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u30 Z3195 30),(R Z7265 u104 104),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u15 Z314 15),Z4752,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1260,Z5417,Z1260,Z1260⟩,⟨Z2397,Z6614,Z2397,Z2397⟩,⟨Z3465,(R (R Z7522 u88 88) u98 98),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z551 79),Z4903,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 (R u30 Z1621 30) 32),(R Z5761 u100 100),(R u32 (R u30 Z1621 30) 32),(R u32 (R u30 Z1621 30) 32)⟩,⟨(R u113 Z2633 113),(R (R Z6822 u28 28) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3763,(R Z7744 u98 98),Z3763,Z3763⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5078 u100 100),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u38 Z1941 38),Z6026,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2984,(R Z7039 u88 88),Z2984,Z2984⟩,(R Z4108 u76 76)⟩⟩,⟨⟨⟨Z155,Z4468,Z155,Z155⟩,⟨Z1075,Z5303,Z1075,Z1075⟩,⟨(R u108 Z2271 108),(R Z6390 u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3249 127),(R Z7334 u28 28),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z377,Z4780,Z377,Z377⟩,⟨(R u30 Z1305 30),(R Z5469 u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2477 u44 44),Z6698,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3547,(R (R Z7549 u88 88) u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4942 u76 76) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1787,Z5817,Z1787,Z1787⟩,⟨(R u49 Z2706 49),Z6859,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3854,(R Z7778 u104 104),Z3854,Z3854⟩⟩,⟨⟨Z887,(R (R Z5105 u90 90) u100 100),Z887,Z887⟩,⟨Z2029,Z6091,Z2029,Z2029⟩,⟨(R Z3016 u90 90),(R (R Z7111 u28 28) u104 104),(R Z3016 u90 90),(R Z3016 u90 90)⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4262,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,Z5193,Z961,Z961⟩,⟨Z2110,(R Z6163 u118 118),Z2110,Z2110⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z7174 u88 88),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z221 65),Z4636,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5336 u90 90),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2347,(R Z6482 u28 28),Z2347,Z2347⟩,⟨(R u127 (R u120 Z3292 120) 127),(R Z7397 u118 118),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4819 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5528 u90 90),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u113 Z2538 113),(R Z6746 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3641,(R (R (R Z7645 u28 28) u98 98) u104 104),Z3641,Z3641⟩⟩,⟨⟨(R Z721 u94 94),(R Z4983 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1871,Z5883,Z1871,Z1871⟩,⟨(R u127 Z2847 127),(R (R Z6952 u88 88) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨(R Z4012 u100 100),(R Z7829 u104 104),(R Z4012 u100 100),(R Z4012 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4320,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,Z5215,Z989,Z989⟩,⟨Z2145,(R Z6227 u118 118),Z2145,Z2145⟩,⟨(R u127 Z3151 127),(R (R Z7228 u28 28) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z284,Z4708,Z284,Z284⟩,⟨(R u32 Z1184 32),(R Z5378 u100 100),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2375,(R (R Z6563 u98 98) u118 118),Z2375,Z2375⟩,⟨Z3393,(R Z7470 u104 104),Z3393,Z3393⟩⟩,⟨⟨Z503,Z4883,Z503,Z503⟩,⟨(R u30 Z1510 30),(R Z5577 u90 90),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u113 Z2576 113),Z6789,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3706,(R (R (R Z7671 u28 28) u104 104) u118 118),Z3706,Z3706⟩⟩,⟨⟨(R u79 Z751 79),(R Z5063 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1929 38),Z5978,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2947 113),Z7010,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4400 u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1023,Z5253,Z1023,Z1023⟩,⟨Z2189,Z6334,Z2189,Z2189⟩,⟨Z3215,(R Z7275 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z334 79),(R Z4758 u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1280,(R Z5423 u90 90),Z1280,Z1280⟩,⟨Z2401,(R Z6623 u118 118),Z2401,Z2401⟩,⟨Z3491,(R (R Z7527 u88 88) u98 98),Z3491,Z3491⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4911 u76 76) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5768 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,(R Z6828 u28 28),Z2647,Z2647⟩,⟨Z3773,(R (R Z7750 u98 98) u104 104),Z3773,Z3773⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5083,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u38 Z1950 38),Z6042,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2990,(R Z7046 u104 104),Z2990,Z2990⟩,Z4128⟩⟩,⟨⟨⟨Z160,Z4496,Z160,Z160⟩,⟨Z1080,(R Z5313 u90 90),Z1080,Z1080⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6402 u28 28),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u127 Z3253 127),(R Z7356 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z390,Z4786,Z390,Z390⟩,⟨Z1341,Z5486,Z1341,Z1341⟩,⟨(R u108 Z2493 108),(R Z6710 u118 118),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3575,(R Z7556 u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z659 79),(R Z4947 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1812 u100 100),Z5823,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2739 113),(R (R Z6867 u104 104) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3863,Z7783,Z3863,Z3863⟩⟩,⟨⟨Z903,(R Z5113 u90 90),Z903,Z903⟩,⟨Z2035,Z6102,Z2035,Z2035⟩,⟨(R u63 Z3025 63),(R (R Z7130 u98 98) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4189⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4286,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z967,(R Z5198 u100 100),Z967,Z967⟩,⟨Z2121,(R Z6178 u88 88),Z2121,Z2121⟩,⟨Z3108,(R Z7188 u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z232 65),Z4652,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),Z5344,(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨Z2352,(R Z6534 u98 98),Z2352,Z2352⟩,⟨(R u127 (R u120 Z3298 120) 127),(R (R Z7404 u88 88) u104 104),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4837,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u30 Z1452 30),(R (R Z5544 u90 90) u100 100),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u49 Z2542 49),Z6751,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3654,(R (R (R Z7650 u28 28) u98 98) u118 118),Z3654,Z3654⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5020 u76 76) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1879 38),Z5931,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u120 (R (R Z2907 u88 88) u118 118) 120),(R Z6974 u28 28),(R u120 (R (R Z2907 u88 88) u118 118) 120),(R u120 (R (R Z2907 u88 88) u118 118) 120)⟩,⟨Z4034,(R Z7842 u118 118),Z4034,Z4034⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4340,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1004,(R Z5223 u90 90),Z1004,Z1004⟩,⟨Z2155,(R Z6254 u98 98),Z2155,Z2155⟩,⟨(R u127 Z3162 127),(R (R Z7236 u28 28) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4733 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u32 Z1196 32),Z5393,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2381,(R Z6574 u104 104),Z2381,Z2381⟩,⟨Z3418,(R (R Z7494 u88 88) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4889,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u32 (R u30 Z1514 30) 32),(R Z5583 u90 90),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨(R u49 Z2597 49),(R (R Z6799 u88 88) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3739,(R (R Z7683 u28 28) u118 118),Z3739,Z3739⟩⟩,⟨⟨(R u15 Z760 15),Z5068,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1933 38),Z5994,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2958 113),(R Z7016 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4090 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4416 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1052,(R Z5272 u100 100),Z1052,Z1052⟩,⟨(R u108 Z2217 108),(R Z6350 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7292 u118 118),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z343 79),Z4764,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1286 u90 90),(R Z5430 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6662,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3498,(R (R Z7532 u88 88) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4920 u76 76),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5774 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2671,(R Z6842 u98 98),Z2671,Z2671⟩,⟨Z3800,(R (R Z7757 u98 98) u118 118),Z3800,Z3800⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5088 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2002,(R Z6062 u98 98),Z2002,Z2002⟩,⟨Z2997,(R Z7089 u88 88),Z2997,Z2997⟩,Z4140⟩⟩,⟨⟨⟨Z179,(R Z4560 u100 100),Z179,Z179⟩,⟨Z1086,Z5319,Z1086,Z1086⟩,⟨Z2316,Z6434,Z2316,Z2316⟩,⟨(R u127 Z3259 127),(R Z7361 u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4795,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1369,Z5497,Z1369,Z1369⟩,⟨(R u113 Z2525 113),(R Z6719 u28 28),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3613,(R Z7577 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u30 Z677 30),(R (R Z4952 u76 76) u90 90),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1819,Z5828,Z1819,Z1819⟩,⟨(R Z2750 u118 118),(R Z6879 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3875,(R Z7797 u104 104),Z3875,Z3875⟩⟩,⟨⟨(R Z914 u90 90),(R Z5150 u100 100),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u38 Z2043 38),Z6118,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u127 Z3049 127),(R Z7136 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4232,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z935,Z5166,Z935,Z935⟩,⟨Z2084,Z6139,Z2084,Z2084⟩,⟨(R u127 Z3061 127),Z7148,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4576 u100 100),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u30 Z1091 30),Z5326,(R u30 Z1091 30),(R u30 Z1091 30)⟩,⟨Z2330,(R (R Z6455 u28 28) u98 98),Z2330,Z2330⟩,⟨(R u63 Z3265 63),Z7376,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4803 u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1382,Z5508,Z1382,Z1382⟩,⟨(R u113 Z2530 113),(R Z6729 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3618,(R Z7614 u104 104),Z3618,Z3618⟩⟩,⟨⟨Z706,(R Z4964 u76 76),Z706,Z706⟩,⟨Z1828,Z5845,Z1828,Z1828⟩,⟨Z2806,(R Z6899 u118 118),Z2806,Z2806⟩,⟨(R Z3918 u90 90),(R Z7806 u118 118),(R Z3918 u90 90),(R Z3918 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4300,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z974,Z5204,Z974,Z974⟩,⟨Z2134,Z6198,Z2134,Z2134⟩,⟨(R u108 Z3114 108),(R Z7206 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z247,Z4678,Z247,Z247⟩,⟨(R Z1154 u31 31),Z5355,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u38 Z2359 38),(R Z6546 u98 98),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3324,(R (R Z7427 u28 28) u104 104),Z3324,Z3324⟩⟩,⟨⟨Z472,(R Z4866 u100 100),Z472,Z472⟩,⟨(R Z1496 u94 94),(R Z5562 u90 90),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2547 49),Z6763,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3684,(R Z7657 u28 28),Z3684,Z3684⟩⟩,⟨⟨(R u79 Z743 79),(R Z5040 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1920 u102 102),Z5958,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2912,(R Z6993 u98 98),Z2912,Z2912⟩,(R Z4056 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4368,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1012,(R Z5230 u90 90),Z1012,Z1012⟩,⟨Z2168,(R Z6294 u88 88),Z2168,Z2168⟩,⟨Z3177,(R (R Z7255 u98 98) u118 118),Z3177,Z3177⟩⟩,⟨⟨Z300,(R Z4745 u76 76),Z300,Z300⟩,⟨Z1248,Z5410,Z1248,Z1248⟩,⟨Z2393,(R Z6595 u118 118),Z2393,Z2393⟩,⟨Z3439,(R (R Z7506 u28 28) u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z519 15),Z4897,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5685,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2623 113),(R (R Z6819 u28 28) u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3760,(R Z7740 u98 98),Z3760,Z3760⟩⟩,⟨⟨(R u15 Z765 15),(R Z5074 u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1938 38),Z6019,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2977,(R Z7032 u118 118),Z2977,Z2977⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨Z141,Z4452,Z141,Z141⟩,⟨Z1071,Z5294,Z1071,Z1071⟩,⟨(R u108 Z2225 108),(R (R Z6374 u88 88) u104 104),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3242 63),(R (R Z7318 u88 88) u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z359,(R Z4770 u90 90),Z359,Z359⟩,⟨Z1296,Z5442,Z1296,Z1296⟩,⟨Z2454,Z6691,Z2454,Z2454⟩,⟨Z3536,(R (R Z7544 u88 88) u118 118),Z3536,Z3536⟩⟩,⟨⟨Z643,(R Z4937 u76 76),Z643,Z643⟩,⟨Z1770,(R Z5784 u100 100),Z1770,Z1770⟩,⟨(R u120 Z2691 120),(R Z6849 u104 104),(R u120 Z2691 120),(R u120 Z2691 120)⟩,⟨Z3842,(R (R Z7768 u98 98) u118 118),Z3842,Z3842⟩⟩,⟨⟨Z864,Z5101,Z864,Z864⟩,⟨(R Z2025 u104 104),Z6078,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z3013 u90 90),(R Z7100 u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4256,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z948,Z5186,Z948,Z948⟩,⟨Z2107,Z6158,Z2107,Z2107⟩,⟨Z3071,(R Z7157 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z207 1),Z4624,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1095,(R Z5332 u90 90),Z1095,Z1095⟩,⟨Z2343,(R (R Z6467 u28 28) u104 104),Z2343,Z2343⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7387,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4814 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,(R (R Z5522 u90 90) u100 100),Z1393,Z1393⟩,⟨(R u113 Z2534 113),(R Z6738 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3633,(R Z7632 u118 118),Z3633,Z3633⟩⟩,⟨⟨Z715,(R (R Z4971 u76 76) u90 90),Z715,Z715⟩,⟨Z1837,Z5871,Z1837,Z1837⟩,⟨(R u127 (R u120 Z2837 120) 127),(R Z6915 u118 118),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩,⟨Z3984,(R Z7819 u104 104),Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4312,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z982,Z5209,Z982,Z982⟩,⟨Z2142,Z6218,Z2142,Z2142⟩,⟨(R u63 Z3127 63),(R Z7215 u28 28),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z275,Z4694,Z275,Z275⟩,⟨(R Z1177 u88 88),(R Z5375 u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u38 Z2365 38),(R Z6558 u98 98),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3359,(R Z7449 u98 98),Z3359,Z3359⟩⟩,⟨⟨Z484,Z4879,Z484,Z484⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z5570 u90 90),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R u49 Z2551 49),(R Z6772 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3697,(R (R Z7665 u28 28) u118 118),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z748 79),Z5057,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1926 38),Z5970,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2940 113),(R Z7000 u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4384 u90 90) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1019 u88 88),(R Z5237 u100 100),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u108 Z2175 108),Z6318,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u30 Z3196 30),Z7268,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4754 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1273,(R Z5418 u90 90),Z1273,Z1273⟩,⟨(R Z2398 u102 102),Z6615,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3467,(R (R Z7523 u88 88) u98 98),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z555 79),(R Z4904 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 (R (R Z1631 u28 28) u31 31) 32),(R Z5762 u100 100),(R u32 (R (R Z1631 u28 28) u31 31) 32),(R u32 (R (R Z1631 u28 28) u31 31) 32)⟩,⟨(R u113 Z2634 113),(R Z6823 u28 28),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3764,(R (R Z7746 u98 98) u118 118),Z3764,Z3764⟩⟩,⟨⟨(R u79 Z786 79),Z5080,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1942 38),Z6030,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2986,(R Z7041 u28 28),Z2986,Z2986⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨Z156,(R Z4476 u100 100),Z156,Z156⟩,⟨Z1076,Z5306,Z1076,Z1076⟩,⟨(R u108 Z2274 108),(R (R Z6394 u88 88) u118 118),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3250 127),(R (R Z7336 u28 28) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z378,Z4783,Z378,Z378⟩,⟨(R u30 Z1306 30),(R Z5471 u100 100),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2478,(R Z6702 u118 118),Z2478,Z2478⟩,⟨Z3553,(R (R (R Z7550 u88 88) u104 104) u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z656 79),(R Z4944 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1788,Z5818,Z1788,Z1788⟩,⟨(R u49 Z2707 49),(R Z6861 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3858,(R Z7779 u104 104),Z3858,Z3858⟩⟩,⟨⟨Z888,(R Z5107 u90 90),Z888,Z888⟩,⟨(R u38 Z2031 38),(R Z6094 u118 118),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R Z3017 u90 90),(R Z7112 u28 28),(R Z3017 u90 90),(R Z3017 u90 90)⟩,Z4176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4264,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z964,(R Z5194 u90 90),Z964,Z964⟩,⟨Z2112,Z6166,Z2112,Z2112⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z7176 u28 28),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z225 65),Z4644,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z5338 u90 90),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨Z2348,(R Z6483 u28 28),Z2348,Z2348⟩,⟨(R u127 Z3293 127),(R (R Z7399 u28 28) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4822 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5530 u90 90),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2539 113),Z6747,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3642,(R (R Z7646 u28 28) u98 98),Z3642,Z3642⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z5013 u76 76) u100 100),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u38 Z1873 38),(R Z5899 u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2850 127),(R Z6955 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z4020,(R Z7831 u104 104),Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4322,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z998,Z5218,Z998,Z998⟩,⟨Z2146,Z6230,Z2146,Z2146⟩,⟨(R u127 Z3152 127),(R Z7229 u28 28),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z285,Z4716,Z285,Z285⟩,⟨(R u32 Z1187 32),(R Z5380 u100 100),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2377,(R Z6566 u98 98),Z2377,Z2377⟩,⟨Z3395,(R (R Z7472 u104 104) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4884,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z5579 u90 90),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R (R Z2593 u98 98) u118 118),(R (R Z6794 u28 28) u88 88),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3716,(R (R Z7672 u28 28) u104 104),Z3716,Z3716⟩⟩,⟨⟨(R u79 Z754 79),Z5065,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1930 38),(R Z5982 u28 28),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2952 113),Z7012,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4404 u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1046,Z5257,Z1046,Z1046⟩,⟨(R Z2211 u44 44),(R Z6342 u118 118),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3224 u118 118),(R (R Z7276 u104 104) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z335 79),Z4760,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1282 u90 90),(R Z5424 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6626,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3493,(R (R Z7528 u88 88) u98 98),Z3493,Z3493⟩⟩,⟨⟨(R Z587 u44 44),(R Z4916 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5769 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2668 u56 56),(R Z6839 u98 98),(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3774,(R (R Z7751 u98 98) u104 104),Z3774,Z3774⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5084,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1977,(R Z6046 u88 88),Z1977,Z1977⟩,⟨Z2991,(R (R Z7083 u28 28) u88 88),Z2991,Z2991⟩,Z4130⟩⟩,⟨⟨⟨Z161,Z4500,Z161,Z161⟩,⟨(R u30 Z1081 30),Z5314,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6410 u98 98),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u127 Z3254 127),(R Z7358 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4787,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1355,Z5487,Z1355,Z1355⟩,⟨(R Z2504 u104 104),(R Z6711 u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3578,(R (R Z7562 u88 88) u118 118),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z660 79),(R Z4948 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1813 u100 100),Z5824,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2743 113),Z6870,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3864,(R Z7792 u118 118),Z3864,Z3864⟩⟩,⟨⟨(R Z911 u90 90),(R Z5114 u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z2037,Z6106,Z2037,Z2037⟩,⟨(R u63 Z3031 63),(R Z7131 u98 98),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4288,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,Z5200,Z969,Z969⟩,⟨Z2125,Z6182,Z2125,Z2125⟩,⟨(R u108 Z3109 108),(R Z7195 u104 104),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u65 Z233 65),Z4656,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1129,Z5345,Z1129,Z1129⟩,⟨(R u38 Z2353 38),(R Z6535 u98 98),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3317,(R (R Z7409 u88 88) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z452 65),Z4848,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u30 Z1454 30),(R (R Z5547 u90 90) u100 100),(R u30 Z1454 30),(R u30 Z1454 30)⟩,⟨(R u49 Z2543 49),(R Z6752 u28 28),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3672,(R (R Z7651 u28 28) u98 98),Z3672,Z3672⟩⟩,⟨⟨(R u15 Z735 15),(R Z5030 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1911,Z5943,Z1911,Z1911⟩,⟨(R u120 (R (R (R Z2908 u88 88) u104 104) u118 118) 120),(R (R Z6975 u28 28) u104 104),(R u120 (R (R (R Z2908 u88 88) u104 104) u118 118) 120),(R u120 (R (R (R Z2908 u88 88) u104 104) u118 118) 120)⟩,⟨Z4036,(R Z7851 u118 118),Z4036,Z4036⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4344,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1005,(R (R Z5225 u90 90) u100 100),Z1005,Z1005⟩,⟨Z2156,Z6270,Z2156,Z2156⟩,⟨(R u127 Z3163 127),(R Z7237 u28 28),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4735 u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u32 Z1199 32),Z5395,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2384,Z6578,Z2384,Z2384⟩,⟨Z3420,(R (R (R Z7502 u28 28) u88 88) u98 98),Z3420,Z3420⟩⟩,⟨⟨(R Z510 u90 90),Z4890,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5586 u90 90),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R u49 Z2598 49),(R Z6802 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3741,(R (R Z7687 u28 28) u118 118),Z3741,Z3741⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5069,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u38 Z1934 38),Z5995,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2961,(R Z7018 u104 104),Z2961,Z2961⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4420 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1053,(R Z5273 u100 100),Z1053,Z1053⟩,⟨(R u108 Z2218 108),(R (R Z6354 u28 28) u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R Z7308 u28 28) u88 88),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z344 79),Z4766,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1287,(R Z5433 u100 100),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6663,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3500,(R Z7535 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z618,(R Z4921 u76 76),Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5775 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 Z2678 120),(R Z6844 u98 98),(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3813,(R Z7758 u98 98),Z3813,Z3813⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5089,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2015,(R Z6063 u98 98),Z2015,Z2015⟩,⟨Z3002,(R Z7091 u88 88),Z3002,Z3002⟩,Z4144⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4564 u100 100),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u30 Z1087 30),Z5320,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2319,Z6438,Z2319,Z2319⟩,⟨(R u127 Z3260 127),Z7367,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4797,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1370,Z5498,Z1370,Z1370⟩,⟨(R u113 Z2526 113),(R Z6721 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3614,(R Z7591 u98 98),Z3614,Z3614⟩⟩,⟨⟨(R u30 Z683 30),(R Z4953 u76 76),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨Z1821,Z5830,Z1821,Z1821⟩,⟨(R u38 Z2761 38),Z6880,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3880,(R Z7799 u104 104),Z3880,Z3880⟩⟩,⟨⟨(R Z915 u90 90),(R Z5151 u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 Z2045 38),(R Z6122 u28 28),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3050 127),Z7141,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4208⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4240,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z938,Z5167,Z938,Z938⟩,⟨Z2099,(R Z6142 u104 104),Z2099,Z2099⟩,⟨(R u127 Z3062 127),Z7151,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4584 u100 100),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1092,(R Z5327 u90 90),Z1092,Z1092⟩,⟨Z2338,(R Z6458 u28 28),Z2338,Z2338⟩,⟨(R u63 Z3267 63),(R (R Z7381 u104 104) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4805,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1389,(R Z5509 u90 90),Z1389,Z1389⟩,⟨(R u113 Z2531 113),Z6731,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3619,(R (R Z7616 u104 104) u118 118),Z3619,Z3619⟩⟩,⟨⟨Z708,(R Z4965 u76 76),Z708,Z708⟩,⟨Z1830,Z5853,Z1830,Z1830⟩,⟨(R u63 Z2820 63),(R Z6903 u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨(R Z3934 u100 100),Z7807,(R Z3934 u100 100),(R Z3934 u100 100)⟩⟩⟩,⟨⟨⟨Z35,Z4306,Z35,Z35⟩,⟨Z976,Z5206,Z976,Z976⟩,⟨Z2135,Z6202,Z2135,Z2135⟩,⟨(R u108 Z3116 108),(R (R Z7208 u88 88) u104 104),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u38 Z262 38),Z4680,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1167,Z5358,Z1167,Z1167⟩,⟨(R u38 Z2362 38),(R Z6547 u98 98),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3325,(R (R Z7432 u28 28) u118 118),Z3325,Z3325⟩⟩,⟨⟨Z475,(R Z4867 u100 100),Z475,Z475⟩,⟨(R Z1497 u94 94),(R Z5564 u90 90),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2548 49),(R Z6765 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3686,(R (R Z7658 u28 28) u118 118),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z744 79),(R Z5047 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1922 u102 102),Z5962,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2920 49),(R (R Z6994 u98 98) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4058 u76 76)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4372 u90 90),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1016,(R Z5231 u90 90),Z1016,Z1016⟩,⟨Z2169,Z6298,Z2169,Z2169⟩,⟨(R u30 Z3190 30),(R Z7256 u98 98),(R u30 Z3190 30),(R u30 Z3190 30)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4750 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1254,Z5413,Z1254,Z1254⟩,⟨(R Z2395 u102 102),Z6598,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3446,(R (R (R Z7510 u28 28) u88 88) u118 118),Z3446,Z3446⟩⟩,⟨⟨(R u15 Z531 15),Z4899,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5703,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2624 113),(R Z6820 u28 28),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3761,(R (R Z7741 u98 98) u104 104),Z3761,Z3761⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5075,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u38 Z1939 38),(R Z6022 u118 118),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2978,Z7033,Z2978,Z2978⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨Z149,Z4456,Z149,Z149⟩,⟨Z1072,Z5297,Z1072,Z1072⟩,⟨Z2241,(R (R Z6376 u88 88) u104 104),Z2241,Z2241⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7329,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z365,(R Z4774 u100 100),Z365,Z365⟩,⟨Z1297,Z5447,Z1297,Z1297⟩,⟨(R Z2475 u44 44),(R Z6694 u118 118),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3539,(R (R Z7546 u88 88) u104 104),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4938 u76 76) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1771,(R Z5785 u100 100),Z1771,Z1771⟩,⟨(R Z2697 u100 100),Z6853,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3847,(R Z7769 u104 104),Z3847,Z3847⟩⟩,⟨⟨Z885,(R Z5102 u90 90),Z885,Z885⟩,⟨(R Z2027 u104 104),Z6079,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3014 u90 90),(R (R Z7108 u28 28) u98 98),(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z4164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4258 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z951,Z5188,Z951,Z951⟩,⟨Z2108,Z6159,Z2108,Z2108⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z7168 u118 118),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z212 1),Z4628,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u30 Z1096 30),(R Z5333 u90 90),(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨Z2344,(R Z6470 u28 28),Z2344,Z2344⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7393 u118 118),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4816 u90 90) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1429,(R Z5525 u90 90),Z1429,Z1429⟩,⟨(R u113 Z2535 113),Z6742,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3637,(R (R Z7643 u28 28) u98 98),Z3637,Z3637⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4973 u76 76) u90 90),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1840 u44 44),Z5875,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u127 (R u120 Z2840 120) 127),(R (R Z6947 u28 28) u88 88),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩,⟨(R Z3996 u90 90),(R (R Z7821 u104 104) u118 118),(R Z3996 u90 90),(R Z3996 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4314 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z983,Z5210,Z983,Z983⟩,⟨Z2143,Z6222,Z2143,Z2143⟩,⟨(R u63 Z3128 63),Z7218,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z276,Z4696,Z276,Z276⟩,⟨(R Z1179 u88 88),(R Z5376 u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u38 Z2366 38),(R Z6559 u98 98),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3372,(R (R Z7451 u98 98) u118 118),Z3372,Z3372⟩⟩,⟨⟨Z485,Z4881,Z485,Z485⟩,⟨(R u32 (R u30 Z1503 30) 32),(R Z5571 u90 90),(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨(R u113 Z2569 113),Z6776,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3699,(R Z7666 u28 28),Z3699,Z3699⟩⟩,⟨⟨(R u79 Z749 79),Z5058,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1927 38),Z5971,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2943 113),Z7005,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z4066 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4392 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1021 u88 88),Z5243,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u108 Z2178 108),(R Z6322 u104 104),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u30 Z3197 30),(R Z7270 u118 118),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u79 Z328 79),Z4755,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1274,(R Z5419 u90 90),Z1274,Z1274⟩,⟨(R Z2399 u102 102),Z6619,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3488,(R (R (R Z7524 u88 88) u98 98) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z556 79),(R Z4905 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1659,(R Z5764 u100 100),Z1659,Z1659⟩,⟨(R u113 Z2635 113),(R Z6826 u28 28),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3765,(R Z7747 u98 98),Z3765,Z3765⟩⟩,⟨⟨(R u79 Z788 79),Z5081,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1943 38),Z6031,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2987,(R Z7043 u98 98),Z2987,Z2987⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨Z158,Z4484,Z158,Z158⟩,⟨Z1077,Z5309,Z1077,Z1077⟩,⟨(R u108 Z2280 108),(R (R Z6395 u88 88) u118 118),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3251 127),(R (R Z7341 u28 28) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z379,Z4784,Z379,Z379⟩,⟨(R u30 Z1307 30),(R Z5472 u100 100),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R Z2479 u44 44),(R Z6703 u118 118),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3555,(R (R Z7551 u88 88) u104 104),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z657 79),(R Z4945 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1789,Z5819,Z1789,Z1789⟩,⟨(R u49 Z2719 49),(R Z6865 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3860,(R (R Z7780 u104 104) u118 118),Z3860,Z3860⟩⟩,⟨⟨Z889,(R Z5108 u90 90),Z889,Z889⟩,⟨(R u38 Z2032 38),(R Z6095 u118 118),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z3018,(R (R Z7116 u28 28) u118 118),Z3018,Z3018⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4266,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z965,Z5195,Z965,Z965⟩,⟨Z2113,Z6170,Z2113,Z2113⟩,⟨Z3099,(R Z7181 u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z226 65),Z4646,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5339 u90 90),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u38 Z2350 38),(R (R Z6486 u28 28) u118 118),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 (R u120 Z3295 120) 127),(R (R Z7401 u88 88) u98 98),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4824 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5531 u90 90),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u113 Z2540 113),Z6748,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3644,(R (R Z7648 u28 28) u98 98),Z3644,Z3644⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z5014 u76 76) u100 100),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u38 Z1874 38),(R Z5907 u28 28),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2852 127),(R (R Z6957 u88 88) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z4022,(R (R Z7832 u104 104) u118 118),Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4324,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z999,Z5221,Z999,Z999⟩,⟨Z2153,Z6242,Z2153,Z2153⟩,⟨(R u127 Z3153 127),(R (R Z7231 u28 28) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z287,Z4720,Z287,Z287⟩,⟨(R u32 Z1190 32),(R Z5381 u100 100),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2378,(R Z6567 u98 98),Z2378,Z2378⟩,⟨Z3412,(R (R Z7489 u28 28) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R Z507 u76 76),Z4887,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u32 (R u30 Z1512 30) 32),(R Z5580 u90 90),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨Z2594,(R (R Z6796 u88 88) u98 98),Z2594,Z2594⟩,⟨Z3719,(R Z7674 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u79 Z757 79),Z5066,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1931 38),(R Z5990 u98 98),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2955 113),(R Z7014 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4082 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4408 u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1048,(R Z5269 u100 100),Z1048,Z1048⟩,⟨(R Z2212 u44 44),(R Z6343 u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7277 u104 104),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z340 79),Z4761,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1283 u90 90),(R Z5427 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6630 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3495,(R (R (R Z7529 u88 88) u98 98) u118 118),Z3495,Z3495⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4917 u76 76),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5772 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2669 u56 56),(R Z6840 u98 98),(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3793,(R (R (R Z7752 u98 98) u104 104) u118 118),Z3793,Z3793⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5086,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1978,Z6050,Z1978,Z1978⟩,⟨Z2992,(R (R Z7085 u88 88) u98 98),Z2992,Z2992⟩,Z4132⟩⟩,⟨⟨⟨Z164,Z4508,Z164,Z164⟩,⟨Z1083,Z5315,Z1083,Z1083⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6414,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u127 Z3256 127),(R Z7359 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4789 u100 100),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5492,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u49 Z2518 49),Z6713,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3579,(R Z7563 u88 88),Z3579,Z3579⟩⟩,⟨⟨Z669,(R Z4950 u76 76),Z669,Z669⟩,⟨(R Z1814 u100 100),Z5826,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2744 113),(R Z6872 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3866,Z7793,Z3866,Z3866⟩⟩,⟨⟨(R Z912 u90 90),Z5134,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z2039,Z6110,Z2039,Z2039⟩,⟨(R u63 Z3037 63),(R Z7133 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4290,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z970,Z5201,Z970,Z970⟩,⟨Z2130,(R Z6186 u28 28),Z2130,Z2130⟩,⟨(R u108 Z3111 108),(R Z7200 u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u65 Z237 65),Z4668,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1130,Z5346,Z1130,Z1130⟩,⟨(R u38 Z2356 38),(R Z6538 u98 98),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3318,(R (R Z7424 u28 28) u98 98),Z3318,Z3318⟩⟩,⟨⟨Z459,(R Z4860 u100 100),Z459,Z459⟩,⟨Z1490,(R (R Z5549 u90 90) u100 100),Z1490,Z1490⟩,⟨(R u49 Z2544 49),(R Z6757 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3680,(R Z7652 u28 28),Z3680,Z3680⟩⟩,⟨⟨(R u15 Z737 15),(R Z5031 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1912,(R Z5947 u118 118),Z1912,Z1912⟩,⟨(R u120 (R (R (R Z2909 u88 88) u104 104) u118 118) 120),(R Z6978 u28 28),(R u120 (R (R (R Z2909 u88 88) u104 104) u118 118) 120),(R u120 (R (R (R Z2909 u88 88) u104 104) u118 118) 120)⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4348,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1006,(R Z5227 u90 90),Z1006,Z1006⟩,⟨(R u108 Z2163 108),Z6282,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3164 127),(R Z7249 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4736 u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1205 u56 56),Z5401,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2386,Z6590,Z2386,Z2386⟩,⟨Z3432,(R (R Z7503 u28 28) u88 88),Z3432,Z3432⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4892,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u32 (R u30 Z1516 30) 32),(R Z5611 u100 100),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨(R u49 Z2610 49),(R Z6803 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3756,(R (R Z7734 u98 98) u104 104),Z3756,Z3756⟩⟩,⟨⟨(R u15 Z762 15),Z5071,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1935 38),Z5998,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2965,(R (R Z7020 u104 104) u118 118),Z2965,Z2965⟩,(R Z4094 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4432 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1057,(R Z5275 u100 100),Z1057,Z1057⟩,⟨(R u108 Z2219 108),(R (R Z6362 u88 88) u98 98),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7311 u88 88),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z346 79),Z4767,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u30 Z1293 30),Z5435,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6666 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3501,(R Z7536 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z621 15),(R Z4922 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u38 Z1723 38),(R Z5777 u100 100),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u120 Z2680 120),(R Z6845 u98 98),(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3817,(R (R Z7764 u98 98) u118 118),Z3817,Z3817⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5090,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2016,Z6067,Z2016,Z2016⟩,⟨Z3005,(R Z7094 u88 88),Z3005,Z3005⟩,(R Z4150 u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4568 u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1088,Z5321,Z1088,Z1088⟩,⟨Z2326,(R Z6442 u118 118),Z2326,Z2326⟩,⟨(R u127 Z3261 127),(R Z7370 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z406,Z4798,Z406,Z406⟩,⟨Z1371,Z5499,Z1371,Z1371⟩,⟨(R u113 Z2527 113),Z6723,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3615,(R (R Z7595 u98 98) u118 118),Z3615,Z3615⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4956 u76 76) u100 100),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1822,Z5833,Z1822,Z1822⟩,⟨(R u38 Z2770 38),(R Z6883 u118 118),(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3881,(R (R Z7801 u104 104) u118 118),Z3881,Z3881⟩⟩,⟨⟨Z917,(R Z5153 u100 100),Z917,Z917⟩,⟨Z2048,(R Z6130 u98 98),Z2048,Z2048⟩,⟨(R u127 Z3051 127),Z7144,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4216 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23875 ok23875)
