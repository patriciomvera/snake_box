import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s27563 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1134986279256424464) (lf 90117) (lf 90117)) (node (lf 100617059377319) (lf 16912449588) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027415693) (lf 8707691946493453205524) (lf 14027415693) (lf 14027415693)) (lf 140754200477912)) (node (node (lf 7453250302387237781643) (lf 119852807651352) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737416622097) (lf 860285394489851912) (lf 35737416622097) (lf 35737416622097)) (node (lf 119311307530389) (lf 945857082320945200) (lf 119311307530389) (lf 119311307530389)) (lf 8658034753)) (node (node (lf 12013723795) (lf 92362466754600) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542169) (lf 81372987424776) (lf 35737953542169) (lf 35737953542169)) (node (lf 1135028616763703452) (lf 8707800054874742849596) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3391803)) (node (node (lf 85837127663781805736280084) (lf 1135012667535654956) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1135012671898730652) (lf 7969660049559096819724) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 1135039063399416036) (lf 3359103))) (node (node (node (lf 172037) (lf 9150404794865009737744) (lf 172037) (lf 172037)) (node (lf 10920724719606218145800) (lf 105565599039546) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 100949364644900102929432590) (lf 990873288862040084) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16846250203)) (node (node (lf 702640716170477700) (lf 14227767320) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 91882494649641645356941328) (lf 105014769811498) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 118211661586583) (lf 990900775847247920) (lf 118211661586583) (lf 118211661586583)) (lf 3195149)) (node (node (lf 116558702747794) (lf 1134999473396023336) (lf 116558702747794) (lf 116558702747794)) (node (lf 136351858475176) (lf 891787497708060680) (lf 136351858475176) (lf 136351858475176)) (node (lf 1990891) (lf 8707836089169320017990) (lf 1990891) (lf 1990891)) (lf 3342661)) (node (node (lf 6936696433977169445004) (lf 837765192095268910) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 96718788228421268288176160) (lf 76972793659404) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 62129722695761) (lf 1597492))) (node (node (node (lf 13355901063) (lf 9150666003643397701648) (lf 13355901063) (lf 13355901063)) (node (lf 128654538793098) (lf 117660629778496) (lf 128654538793098) (lf 128654538793098)) (node (lf 7583965201) (lf 93465468076074) (lf 7583965201) (lf 7583965201)) (lf 139104127525053)) (node (node (lf 7600842263877932630150) (lf 1080949679992438812) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538930286613) (lf 1062954527768805432) (lf 33538930286613) (lf 33538930286613)) (node (lf 8120901657) (lf 14764703792) (lf 8120901657) (lf 8120901657)) (lf 3490077)) (node (node (lf 48929945329673) (lf 9298239969427482083368) (lf 48929945329673) (lf 48929945329673)) (node (lf 7010609527555859234970) (lf 7453331357280361742344) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1108016365720617126) (lf 129756868477016) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3244381)) (node (node (lf 1564833) (lf 8855392014166615818286) (lf 1564833) (lf 1564833)) (node (lf 118211393151111) (lf 108861046964236) (lf 118211393151111) (lf 118211393151111)) (lf 140753663525072) (lf 9663873040))) (node (node (node (lf 92368641532038) (lf 95660598984728) (lf 92368641532038) (lf 92368641532038)) (node (lf 91277957943850287122137102) (lf 131955623329876) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410953375891) (lf 936842187961401386) (lf 120410953375891) (lf 120410953375891)) (lf 2105583)) (node (node (lf 114908697043081) (lf 8855274910680699322396) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653869361651925158) (lf 7674476113383164837896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605909) (lf 7969930289725995352120) (lf 68725718605909) (lf 68725718605909)) (lf 3408175)) (node (node (lf 10537361547) (lf 138546787024940) (lf 10537361547) (lf 10537361547)) (node (lf 35738221977645) (lf 7969930263337716285448) (lf 35738221977645) (lf 35738221977645)) (lf 16040943787) (lf 3506545)) (node (node (lf 12953329821) (lf 954865381221548084) (lf 12953329821) (lf 12953329821)) (node (lf 860241) (lf 828743699055116308) (lf 860241) (lf 860241)) (lf 16712130743) (lf 7600815242275805528080)))) (node (node (node (node (lf 1204357) (lf 7822203192758487072784) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 105565330604086) (lf 127005875314855) (lf 127005875314855)) (node (lf 15906611409) (lf 103364025614356) (lf 15906611409) (lf 15906611409)) (lf 1153058410315055288)) (node (node (lf 9887580933094851559428) (lf 138546787024920) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 26941055115281) (lf 990896930509520904) (lf 26941055115281) (lf 26941055115281)) (node (lf 118761551708308) (lf 1062950674377408560) (lf 118761551708308) (lf 118761551708308)) (lf 17249050817)) (node (node (lf 14161436819) (lf 11274649640) (lf 14161436819) (lf 14161436819)) (node (lf 66524279119897) (lf 91268592222216) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827035) (lf 972880880585080892) (lf 1827035) (lf 1827035)) (lf 3350935)) (node (node (lf 86322065875085) (lf 1080980466318344236) (lf 86322065875085) (lf 86322065875085)) (node (lf 532543) (lf 765688905688498188) (lf 532543) (lf 532543)) (lf 7449731119) (lf 3506559))) (node (node (node (lf 10000375941) (lf 105562780467216) (lf 10000375941) (lf 10000375941)) (node (lf 101716168335497) (lf 9150539925943575281722) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405666967751) (lf 129752305074196) (lf 131405666967751) (lf 131405666967751)) (lf 2072701)) (node (node (lf 5301723147) (lf 16107044888) (lf 5301723147) (lf 5301723147)) (node (lf 92487031319405306755432466) (lf 12818645040) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798002144061472918) (lf 972891874627551280) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3440913)) (node (node (lf 3691192343) (lf 7822284270745919422504) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487979) (lf 972852292208689160) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315726437) (lf 13288407110) (lf 7315726437) (lf 7315726437)) (lf 3293515)) (node (node (lf 8117414155484147122316) (lf 7084369475098456277038) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197728417) (lf 7305739392490930634764) (lf 141300197728417) (lf 141300197728417)) (lf 62129454063665) (lf 14631329882))) (node (node (node (lf 13745036271623) (lf 864776894657298456) (lf 13745036271623) (lf 13745036271623)) (node (lf 26941055131661) (lf 138551351017536) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174948497) (lf 97867943788586) (lf 16174948497) (lf 16174948497)) (lf 1139548160517701820)) (node (node (lf 26939175837705) (lf 7084333436405832597532) (lf 26939175837705) (lf 26939175837705)) (node (lf 1387141674337476628) (lf 14966898758) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 136354006221012) (lf 101167015591986) (lf 136354006221012) (lf 136354006221012)) (lf 3490079)) (node (node (lf 84628054144109948558278664) (lf 864786790262095916) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 9224227823600260169882) (lf 8117414143935113560072) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7584161833) (lf 3309923)) (node (node (lf 1237135) (lf 131953073193006) (lf 1237135) (lf 1237135)) (node (lf 1035941177349128326) (lf 8707836057283482812428) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16577880243) (lf 702640709660016656))) (node (node (node (lf 5033271307) (lf 116553870049304) (lf 5033271307) (lf 5033271307)) (node (lf 131403384938639) (lf 131955757547606) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 1062942977796407338) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2056431)) (node (node (lf 7674566190327676371080) (lf 9150449837458353291292) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1515577) (lf 8707493781512778776584) (lf 1515577) (lf 1515577)) (node (lf 1567320846287716436) (lf 115461069619256) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3211569)) (node (node (lf 14698111123) (lf 1080963973643681836) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311917) (lf 972852293282758664) (lf 68723839311917) (lf 68723839311917)) (lf 1941613) (lf 3408249)) (node (node (lf 352291) (lf 954868679756480564) (lf 352291) (lf 352291)) (node (lf 860169) (lf 990873288056373268) (lf 860169) (lf 860169)) (lf 16577781943) (lf 9150341744470226436112)))) (node (node (node (node (lf 1204363) (lf 819734300642934800) (lf 1204363) (lf 1204363)) (node (lf 1035923583082487942) (lf 116560447045686) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 129757137731786) (lf 8117504222524730900500) (lf 129757137731786) (lf 129757137731786)) (lf 8389615675)) (node (node (lf 9887652997286160605188) (lf 1116992771199516696) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 62125695672337) (lf 14966390792) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511432038939215151126) (lf 936852081955274800) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1157563659344281792)) (node (node (lf 29139004497941) (lf 7084333443002902364200) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279021593) (lf 7305676339897124077576) (lf 66524279021593) (lf 66524279021593)) (node (lf 13060808272824844976162) (lf 120958896275516) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3473729)) (node (node (lf 88521223348365) (lf 14630469676) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581247) (lf 765688909446594572) (lf 1581247) (lf 1581247)) (lf 16175194287) (lf 878297595318222876))) (node (node (node (lf 4765048839) (lf 113259361976336) (lf 4765048839) (lf 4765048839)) (node (lf 32438747504683) (lf 131953878499386) (lf 32438747504683) (lf 32438747504683)) (node (lf 8191291231262545068174) (lf 828753597881057318) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 114852675792889672121417788)) (node (node (lf 9731956871) (lf 756690502258327580) (lf 9731956871) (lf 9731956871)) (node (lf 102266796662930) (lf 105015306682418) (lf 102266796662930) (lf 102266796662930)) (node (lf 66526426882133) (lf 13959299120) (lf 66526426882133) (lf 66526426882133)) (lf 3408153)) (node (node (lf 14429642899) (lf 9298023796645367906344) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648939) (lf 97865662087176) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892455) (lf 8707836094666878156880) (lf 1892455) (lf 1892455)) (lf 3539279)) (node (node (lf 270351) (lf 102266258800686) (lf 270351) (lf 270351)) (node (lf 1153027620231151776) (lf 101164465455116) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 111225898279995991998988336) (lf 702640708586242064))) (node (node (node (lf 1677860873) (lf 92361929850904) (lf 1677860873) (lf 1677860873)) (node (lf 59926403964941) (lf 117661569302606) (lf 59926403964941) (lf 59926403964941)) (node (lf 12470512453668838203410) (lf 8707691958588081111082) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 1056879)) (node (node (lf 82209907429028706310520840) (lf 864776894657495068) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 101717107957927) (lf 1826920) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278219) (lf 114361155321906) (lf 51133398278219) (lf 51133398278219)) (lf 3424553)) (node (node (lf 84628054252200188107194376) (lf 1116988373152940076) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 35738222026781) (lf 7674737322161552801800) (lf 35738222026781) (lf 35738222026781)) (lf 7315742795) (lf 3195245)) (node (node (lf 1318945) (lf 9298239972726016966702) (lf 1318945) (lf 1318945)) (node (lf 729159) (lf 9396092940) (lf 729159) (lf 729159)) (lf 1126035163082014898) (lf 7822122127965194256400))) (node (node (node (lf 10403029131) (lf 95661001654296) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664227982) (lf 131956025983066) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5973385299) (lf 846774590507466800) (lf 5973385299) (lf 5973385299)) (lf 1958111)) (node (node (lf 936836693155217544) (lf 9298113862040845713436) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 66524279136309) (lf 6789068426640514777096) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733455517) (lf 1062950674377801784) (lf 121510733455517) (lf 121510733455517)) (lf 3391797)) (node (node (lf 8043618171440365453450) (lf 12482723884) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570810909) (lf 120955406614536) (lf 68723570810909) (lf 68723570810909)) (lf 13429734148749317144620) (lf 3539321)) (node (node (lf 1867944) (lf 1135012667535654964) (lf 1867944) (lf 1867944)) (node (lf 1663051) (lf 97866467393556) (lf 1663051) (lf 1663051)) (lf 66527500640313) (lf 819734300642869264)))) (node (node (node (node (lf 1409359877) (lf 1080943082922737680) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 136351656640566) (lf 26940786663433) (lf 26940786663433)) (node (lf 129757137731724) (lf 115458653700116) (lf 129757137731724) (lf 129757137731724)) (lf 16980599003)) (node (node (lf 86321394720901) (lf 1080969471201902616) (lf 86321394720901) (lf 86321394720901)) (node (lf 62126769446929) (lf 12818939916) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311441748119) (lf 1062952873400696880) (lf 119311441748119) (lf 119311441748119)) (lf 3260675)) (node (node (lf 46732801187861) (lf 819747494782468136) (lf 46732801187861) (lf 46732801187861)) (node (lf 136902151184553) (lf 8707628889501600137224) (lf 136902151184553) (lf 136902151184553)) (node (lf 1876163) (lf 7969930297422576746566) (lf 1876163) (lf 1876163)) (lf 3178821)) (node (node (lf 103914386137229) (lf 1117024657037197356) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581121) (lf 891789696731316236) (lf 1581121) (lf 1581121)) (lf 16040911023) (lf 107214061076526))) (node (node (node (lf 13355786375) (lf 119856431841296) (lf 13355786375) (lf 13355786375)) (node (lf 102816082649227) (lf 116561118134336) (lf 102816082649227) (lf 102816082649227)) (node (lf 1712209) (lf 828755793683021866) (lf 1712209) (lf 1712209)) (lf 139105067049149)) (node (node (lf 13892706443) (lf 85765396987932) (lf 13892706443) (lf 13892706443)) (node (lf 1089973376620322962) (lf 891817741928415288) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 66526426882073) (lf 118754235842608) (lf 66526426882073) (lf 66526426882073)) (lf 3244315)) (node (node (lf 963870385950048390) (lf 131952670539816) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001394393259) (lf 7969822176946659196936) (lf 138001394393259) (lf 138001394393259)) (node (lf 16040911015) (lf 14093713490) (lf 16040911015) (lf 16040911015)) (lf 3359063)) (node (node (lf 86441664369572614215221262) (lf 8855301942174068244526) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728707) (lf 846753702739410956) (lf 1728707) (lf 1728707)) (lf 141303419347153) (lf 79168327057424))) (node (node (node (lf 92918464454789) (lf 11274616856) (lf 92918464454789) (lf 92918464454789)) (node (lf 59927477723149) (lf 138552290541646) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605361361107) (lf 8707709972986590625834) (lf 133605361361107) (lf 133605361361107)) (lf 974959)) (node (node (lf 79724190736521) (lf 7084369465202851627036) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802102669479) (lf 6272523563778688778248) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 846777891995222072) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195179)) (node (node (lf 6107144219) (lf 105557411659820) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860085) (lf 8707754990291166740488) (lf 68723570860085) (lf 68723570860085)) (lf 16846266603) (lf 3408241)) (node (node (lf 2214797329) (lf 1080963973643681844) (lf 2214797329) (lf 2214797329)) (node (lf 7047159879) (lf 6936741465019331723284) (lf 7047159879) (lf 7047159879)) (lf 7986667575) (lf 756683905188560912))) (node (node (node (lf 13624270987) (lf 1080959575597105176) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688749) (lf 138554572243056) (lf 62125695688749) (lf 62125695688749)) (node (lf 51133264076821) (lf 846777889042399280) (lf 51133264076821) (lf 51133264076821)) (lf 8658067577)) (node (node (lf 10134659219) (lf 136349911810076) (lf 10134659219) (lf 10134659219)) (node (lf 31339772715033) (lf 7969660047360073564168) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980353237) (lf 8707755018878469062716) (lf 16980353237) (lf 16980353237)) (lf 3424567)) (node (node (lf 51129237020685) (lf 954868679756480556) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021021) (lf 666609713886167052) (lf 139100906021021) (lf 139100906021021)) (lf 139104396091621) (lf 3391869)) (node (node (lf 1368103) (lf 1135023662652096564) (lf 1368103) (lf 1368103)) (node (lf 14698504331) (lf 7748461254658811691028) (lf 14698504331) (lf 14698504331)) (lf 113643749955258445145505848) (lf 954842291477250064))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 783705503489703952) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 96218610196615) (lf 1135039055815114804) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906611403) (lf 101165002326036) (lf 15906611403) (lf 15906611403)) (lf 140754200477880)) (node (node (lf 1155085) (lf 426008) (lf 1155085) (lf 1155085)) (node (lf 62126769446959) (lf 860290892048072712) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510330785941) (lf 972878680487821360) (lf 121510330785941) (lf 121510330785941)) (lf 8657969217)) (node (node (lf 14161207443) (lf 864783491727196200) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023605) (lf 6789149491433807593480) (lf 66524816023605) (lf 66524816023605)) (node (lf 778331) (lf 114361826410556) (lf 778331) (lf 778331)) (lf 3440955)) (node (node (lf 85837127663781805736280076) (lf 13825065004) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135012671898730652) (lf 666609717644263436) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 1957999) (lf 3383707))) (node (node (node (lf 9463472261) (lf 102264245534736) (lf 9463472261) (lf 9463472261)) (node (lf 10920940896786848227336) (lf 8855301948771138011194) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 114912858300615) (lf 120956211920916) (lf 114912858300615) (lf 114912858300615)) (lf 16846250171)) (node (node (lf 1171471) (lf 1117009263874179096) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 12819185706) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 108858631045168) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293453)) (node (node (lf 116558232961156) (lf 7084369471799921393704) (lf 116558232961156) (lf 116558232961156)) (node (lf 1116998273120780456) (lf 909801896485978120) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1990851) (lf 990900776652734534) (lf 1990851) (lf 1990851)) (lf 3490121)) (node (node (lf 8117288054694580748428) (lf 864786790262145070) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96718788228421268019740704) (lf 1062926485121531916) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 62129722695729) (lf 13087719478))) (node (node (node (lf 13356032135) (lf 9298239956233342550032) (lf 13356032135) (lf 13356032135)) (node (lf 128655344099466) (lf 119859653066816) (lf 128655344099466) (lf 128655344099466)) (node (lf 16174948559) (lf 1062942977795948586) (lf 16174948559) (lf 16174948559)) (lf 1153060609606910172)) (node (node (lf 1187857) (lf 1116978477548273692) (lf 1187857) (lf 1187857)) (node (lf 11363464596172608782356) (lf 105015977771068) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 136903762043093) (lf 129749620686896) (lf 136903762043093) (lf 136903762043093)) (lf 3522845)) (node (node (lf 48932092846101) (lf 95661001654316) (lf 48932092846101) (lf 48932092846101)) (node (lf 9224227824150620029098) (lf 7674692286165279014920) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7584161895) (lf 14764802140) (lf 7584161895) (lf 7584161895)) (lf 3277149)) (node (node (lf 1269911) (lf 9150539919346505515054) (lf 1269911) (lf 1269911)) (node (lf 127008023044231) (lf 8117504218126684389388) (lf 127008023044231) (lf 127008023044231)) (lf 1990771) (lf 1080943082922508304))) (node (node (node (lf 92368641532036) (lf 3490021400) (lf 92368641532036) (lf 92368641532036)) (node (lf 96218744414351) (lf 136353669906516) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605092909203) (lf 972870984980430890) (lf 133605092909203) (lf 133605092909203)) (lf 2105567)) (node (node (lf 114909770817677) (lf 7822284264148849655836) (lf 114909770817677) (lf 114909770817677)) (node (lf 9076653869361651925142) (lf 7969624018563054534664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398294557) (lf 936849884542795832) (lf 51133398294557) (lf 51133398294557)) (lf 3440943)) (node (node (lf 12550643867) (lf 864791188308672556) (lf 12550643867) (lf 12550643867)) (node (lf 35738221977629) (lf 936823496263729160) (lf 35738221977629) (lf 35738221977629)) (lf 16846250187) (lf 3539313)) (node (node (lf 12953329809) (lf 12482723892) (lf 12953329809) (lf 12953329809)) (node (lf 663561) (lf 846758097833033748) (lf 663561) (lf 663561)) (lf 16577880279) (lf 7822176171160722800656)))) (node (node (node (node (lf 1597573) (lf 95667175669776) (lf 1597573) (lf 1597573)) (node (lf 100617059360903) (lf 8855301946572114755638) (lf 100617059360903) (lf 100617059360903)) (node (lf 14832771213) (lf 891794097059708948) (lf 14832771213) (lf 14832771213)) (lf 140754200232120)) (node (node (lf 9887652990688889487364) (lf 864791188308672536) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695672361) (lf 105012488110088) (lf 62125695672361) (lf 62125695672361)) (node (lf 120960574963860) (lf 12348489776) (lf 120960574963860) (lf 120960574963860)) (lf 17249018097)) (node (node (lf 7748434236364146507923) (lf 1080956277062205480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953443865) (lf 765686706665242632) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827031) (lf 8707836083671761879100) (lf 1827031) (lf 1827031)) (lf 3375425)) (node (node (lf 103914386186389) (lf 1117009263874179116) (lf 103914386186389) (lf 103914386186389)) (node (lf 516155) (lf 6789167508031340363788) (lf 516155) (lf 516155)) (lf 16175194347) (lf 3539327))) (node (node (node (lf 1155205) (lf 8855301925681393827856) (lf 1155205) (lf 1155205)) (node (lf 12416524425) (lf 9298113878533520130106) (lf 12416524425) (lf 12416524425)) (node (lf 114912858267791) (lf 828753594659766310) (lf 114912858267791) (lf 114912858267791)) (lf 68726792364093)) (node (node (lf 5301723143) (lf 16643981336) (lf 5301723143) (lf 5301723143)) (node (lf 102816619585683) (lf 1564720) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798001593970114710) (lf 990906273405468720) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490065)) (node (node (lf 5838675991) (lf 105564391079976) (lf 5838675991) (lf 5838675991)) (node (lf 94902964506261946789871642) (lf 74773770403848) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 860261) (lf 13556842570) (lf 860261) (lf 860261)) (lf 3359055)) (node (node (lf 8117414157133615890572) (lf 100067235512366) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 869299194305118368) (lf 7969822179145682452492) (lf 869299194305118368) (lf 869299194305118368)) (lf 111225898279995991999184976) (lf 16107724912))) (node (node (node (lf 1140924423) (lf 10469212184) (lf 1140924423) (lf 1140924423)) (node (lf 59926672416811) (lf 9150666030031676768320) (lf 59926672416811) (lf 59926672416811)) (node (lf 131955422773392) (lf 7305739408983605051434) (lf 131955422773392) (lf 131955422773392)) (lf 1153060608667254972)) (node (node (lf 44533509398541) (lf 7822203199355556839452) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339772796967) (lf 990906280049344592) (lf 31339772796967) (lf 31339772796967)) (node (lf 136354006221012) (lf 846774593460338738) (lf 136354006221012) (lf 136354006221012)) (lf 3162407)) (node (node (lf 84628054252200188107210772) (lf 954858784151683116) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548349) (lf 846751503716155400) (lf 1548349) (lf 1548349)) (lf 8121032745) (lf 3342691)) (node (node (lf 1564823) (lf 136351119769646) (lf 1564823) (lf 1564823)) (node (lf 1035945575395639430) (lf 118756651761676) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16846315731) (lf 6420169578360718196752))) (node (node (node (lf 5033385995) (lf 360472) (lf 5033385995) (lf 5033385995)) (node (lf 855780147877691534) (lf 136353804124246) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206032956583854226) (lf 11409358890) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 2056383)) (node (node (lf 936828446616682632) (lf 113260167282716) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737953558581) (lf 76974940848136) (lf 35737953558581) (lf 35737953558581)) (node (lf 12839492372788973043740) (lf 972878681561825336) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3326257)) (node (node (lf 12550627467) (lf 1116992771199516716) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311901) (lf 8707836055084459556872) (lf 68723839311901) (lf 68723839311901)) (lf 68727060930605) (lf 3424633)) (node (node (lf 417827) (lf 12885426228) (lf 417827) (lf 417827)) (node (lf 7047094281) (lf 81370840170516) (lf 7047094281) (lf 7047094281)) (lf 16577650871) (lf 9297915697060171284496)))) (node (node (node (node (lf 1597587) (lf 864770297587728400) (lf 1597587) (lf 1597587)) (node (lf 1035927981128999046) (lf 9150539923744552026166) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 120960239353996) (lf 936830093333495828) (lf 120960239353996) (lf 120960239353996)) (lf 8255135803)) (node (node (lf 86321394720907) (lf 12482723864) (lf 86321394720907) (lf 86321394720907)) (node (lf 35737416572945) (lf 860288693293219852) (lf 35737416572945) (lf 35737416572945)) (node (lf 103367511432038939215052822) (lf 945859281344233520) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3162371)) (node (node (lf 46731190542357) (lf 7822203205952626606120) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115288719529) (lf 7674611221371986198536) (lf 106115288719529) (lf 106115288719529)) (node (lf 1892581) (lf 1062952873401057340) (lf 1892581) (lf 1892581)) (lf 3506497)) (node (node (lf 103914654638229) (lf 16107044908) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564859) (lf 8707628891700623392780) (lf 1564859) (lf 1564859)) (lf 16040943823) (lf 13087506460))) (node (node (node (lf 9597689991) (lf 116557896908816) (lf 9597689991) (lf 9597689991)) (node (lf 90067113590792198824411146) (lf 136351925076026) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8781650092566125297806) (lf 846767996390572070) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 14020102025498287898684)) (node (node (lf 11745239183) (lf 6420223628153316507676) (lf 11745239183) (lf 11745239183)) (node (lf 133053390700723) (lf 12819251250) (lf 133053390700723) (lf 133053390700723)) (node (lf 48934106603545) (lf 990907372917112880) (lf 48934106603545) (lf 48934106603545)) (lf 3424537)) (node (node (lf 12282159239) (lf 116559507521576) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648923) (lf 6936804508817045258248) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047274535) (lf 13959495760) (lf 7047274535) (lf 7047274535)) (lf 3162451)) (node (node (lf 221207) (lf 9297996778346138517550) (lf 221207) (lf 221207)) (node (lf 1153027620231119008) (lf 7305757406889440149516) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 111225898279995991730552880) (lf 756683904919994384))) (node (node (node (lf 2751602697) (lf 92362466721816) (lf 2751602697) (lf 2751602697)) (node (lf 33538393350157) (lf 119860592590926) (lf 33538393350157) (lf 33538393350157)) (node (lf 120410953392339) (lf 101166478721066) (lf 120410953392339) (lf 120410953392339)) (lf 1056863)) (node (node (lf 82209907429036952849072140) (lf 954848888547082268) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 101717107957911) (lf 15839256684) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855819) (lf 118759201898546) (lf 138003407855819) (lf 138003407855819)) (lf 3506473)) (node (node (lf 1269787) (lf 1135002771930857516) (lf 1269787) (lf 1269787)) (node (lf 68723839311931) (lf 7969885227341442498568) (lf 68723839311931) (lf 68723839311931)) (lf 7315742763) (lf 3244397)) (node (node (lf 2214830105) (lf 864791188308672564) (lf 2214830105) (lf 2214830105)) (node (lf 860231) (lf 129751768203276) (lf 860231) (lf 860231)) (lf 2023543) (lf 85771570872336))) (node (node (node (lf 11476770955) (lf 819750793317302296) (lf 11476770955) (lf 11476770955)) (node (lf 26941189365801) (lf 136354072559706) (lf 26941189365801) (lf 26941189365801)) (node (lf 6241820755) (lf 97863514603568) (lf 6241820755) (lf 6241820755)) (lf 1958079)) (node (node (lf 1204243) (lf 117658213859356) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 6936642379230459625480) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353243) (lf 12348883000) (lf 16980353243) (lf 16980353243)) (lf 3424565)) (node (node (lf 1286173) (lf 1080966172666970156) (lf 1286173) (lf 1286173)) (node (lf 68723570745373) (lf 1062924286098735112) (lf 68723570745373) (lf 68723570745373)) (lf 139104396091627) (lf 3187075)) (node (node (lf 15302197380) (lf 13825065012) (lf 15302197380) (lf 15302197380)) (node (lf 1486246156383641610) (lf 7305739396888977145876) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 13872528070710259417144) (lf 837748699420786704)))) (node (node (node (node (lf 73733) (lf 7084369458605781860368) (lf 73733) (lf 73733)) (node (lf 57727649128487) (lf 138550679928886) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695823) (lf 8117540251321749930004) (lf 1695823) (lf 1695823)) (lf 16980598971)) (node (node (lf 9731940485) (lf 1116998268757737496) (lf 9731940485) (lf 9731940485)) (node (lf 91880723694654925561987088) (lf 860288693830090772) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 135804250415303) (lf 12616958000) (lf 135804250415303) (lf 135804250415303)) (lf 3285391)) (node (node (lf 117108525670547) (lf 864783491727261736) (lf 117108525670547) (lf 117108525670547)) (node (lf 105565532897448) (lf 801715503818473480) (lf 105565532897448) (lf 105565532897448)) (node (lf 1925351) (lf 936857581124190278) (lf 1925351) (lf 1925351)) (lf 3195205)) (node (node (lf 121506572181645) (lf 1135039055815114796) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738222010417) (lf 936825693676109836) (lf 35738222010417) (lf 35738222010417)) (lf 16040714415) (lf 11677319203))) (node (node (node (lf 11208351879) (lf 131951059927056) (lf 11208351879) (lf 11208351879)) (node (lf 129205167055019) (lf 8855392024062220468288) (lf 129205167055019) (lf 129205167055019)) (node (lf 7583965263) (lf 846770192460939306) (lf 7583965263) (lf 7583965263)) (lf 141304224653533)) (node (node (lf 11745222791) (lf 864776894657429532) (lf 11745222791) (lf 11745222791)) (node (lf 33538930286643) (lf 936853738202202168) (lf 33538930286643) (lf 33538930286643)) (node (lf 8120901717) (lf 14496235568) (lf 8120901717) (lf 8120901717)) (lf 3375389)) (node (node (lf 13745439023113) (lf 136350717116456) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001394393243) (lf 828737105206640648) (lf 138001394393243) (lf 138001394393243)) (node (lf 16577781959) (lf 120960775323736) (lf 16577781959) (lf 16577781959)) (lf 3424599)) (node (node (lf 1319067) (lf 9150449847353957941294) (lf 1319067) (lf 1319067)) (node (lf 178127595274244) (lf 8707709956493916209164) (lf 178127595274244) (lf 178127595274244)) (lf 140753663541484) (lf 819734300642705424))) (node (node (node (lf 756683911430455428) (lf 1080956277062172696) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1433647) (lf 9150666037728258162766) (lf 1433647) (lf 1433647)) (node (lf 120410819158163) (lf 103365502009386) (lf 120410819158163) (lf 120410819158163)) (lf 115457138689183988937637950)) (node (node (lf 114908697059469) (lf 100066027552796) (lf 114908697059469) (lf 114908697059469)) (node (lf 100617327796375) (lf 630578717843881992) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 103366441533496) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3309867)) (node (node (lf 6107389979) (lf 116553870114860) (lf 6107389979) (lf 6107389979)) (node (lf 33539064438813) (lf 108860778528776) (lf 33539064438813) (lf 33539064438813)) (lf 15906726091) (lf 3441009)) (node (node (lf 4362346521) (lf 1116992771199516724) (lf 4362346521) (lf 4362346521)) (node (lf 5973270537) (lf 7969759133148945661972) (lf 5973270537) (lf 5973270537)) (lf 16712130803) (lf 6420223621556246741008))) (node (node (node (lf 11476885643) (lf 100059182432280) (lf 11476885643) (lf 11476885643)) (node (lf 35737416622121) (lf 138555109113976) (lf 35737416622121) (lf 35737416622121)) (node (lf 5973385237) (lf 891813885987192880) (lf 5973385237) (lf 5973385237)) (lf 8658067569)) (node (node (lf 10403094675) (lf 138548935098396) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136297) (lf 8117233999950018412552) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832803997) (lf 909830485801779260) (lf 14832803997) (lf 14832803997)) (lf 3506487)) (node (node (lf 51131384569877) (lf 12885426220) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472861) (lf 6789068428839538032652) (lf 139101174472861) (lf 139101174472861)) (lf 16175177957) (lf 3416479)) (node (node (lf 56628540203047) (lf 14630469684) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478159274122) (lf 7969822183543728963604) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 13872528070709319761976) (lf 9664036880))))) (node (node (node (node (node (lf 1106053) (lf 6715398548333900709904) (lf 1106053) (lf 1106053)) (node (lf 127005338443943) (lf 102266795671606) (lf 127005338443943) (lf 127005338443943)) (node (lf 14832722061) (lf 7674692292762348781588) (lf 14832722061) (lf 14832722061)) (lf 1153058410315055288)) (node (node (lf 24740957921293) (lf 131948911951896) (lf 24740957921293) (lf 24740957921293)) (node (lf 62125695688721) (lf 891817738707189768) (lf 62125695688721) (lf 62125695688721)) (node (lf 121510599237781) (lf 990893079265738800) (lf 121510599237781) (lf 121510599237781)) (lf 17249050873)) (node (node (lf 12013756563) (lf 927833887449907240) (lf 12013756563) (lf 12013756563)) (node (lf 31339638497305) (lf 7969741112153366380552) (lf 31339638497305) (lf 31339638497305)) (node (lf 778327) (lf 945859282820808764) (lf 778327) (lf 778327)) (lf 3473723)) (node (node (lf 85837127663780156267462668) (lf 1117005965339246636) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 138551150198940) (lf 81373255860236) (lf 138551150198940) (lf 138551150198940)) (lf 7584211023) (lf 3408255))) (node (node (node (lf 10000343173) (lf 7600923328666862616592) (lf 10000343173) (lf 10000343173)) (node (lf 12416524455) (lf 9298023806540972556346) (lf 12416524455) (lf 12416524455)) (node (lf 131405666967755) (lf 1062930883168501780) (lf 131405666967755) (lf 131405666967755)) (lf 16846119099)) (node (node (lf 3154255887) (lf 14362001432) (lf 3154255887) (lf 3154255887)) (node (lf 32439284441139) (lf 105015708942384) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191327264458147414166) (lf 13288128560) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326221)) (node (node (lf 954848892909928580) (lf 9150404808059149271080) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328261800) (lf 936823494652854280) (lf 136352328261800) (lf 136352328261800)) (node (lf 1089999768121016514) (lf 120959567364166) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3162443)) (node (node (lf 8117414157133615939732) (lf 11677368366) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557171361) (lf 9395634188) (lf 106115557171361) (lf 106115557171361)) (lf 70926084186161) (lf 13087752250))) (node (node (node (lf 7305658333200028598407) (lf 85764859985944) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053944579064422538) (lf 131954281152576) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14027448465) (lf 11408900138) (lf 14027448465) (lf 14027448465)) (lf 1153060609606910140)) (node (node (lf 26939175854093) (lf 783712100559470620) (lf 26939175854093) (lf 26939175854093)) (node (lf 1387141674337476658) (lf 1062954528037240892) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 136354006221012) (lf 852016) (lf 136354006221012) (lf 136354006221012)) (lf 3359007)) (node (node (lf 48932092846089) (lf 819750793317302316) (lf 48932092846089) (lf 48932092846089)) (node (lf 9224227824150620029082) (lf 7748479262460251439112) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8121098345) (lf 129757136912476) (lf 8121098345) (lf 8121098345)) (lf 3318163)) (node (node (lf 1269903) (lf 117659421818926) (lf 1269903) (lf 1269903)) (node (lf 1035945575865442498) (lf 936825695286984716) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 7718199347) (lf 1116971880478343184))) (node (node (node (lf 1138699) (lf 100059182366744) (lf 1138699) (lf 1138699)) (node (lf 131403384971431) (lf 138552693194836) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206034056162730178) (lf 8707836073776157229098) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 2105535)) (node (node (lf 114909770817673) (lf 105563585773596) (lf 114909770817673) (lf 114909770817673)) (node (lf 9076653869361651826838) (lf 8117197971152999383048) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605853) (lf 8707800052675719594040) (lf 68725718605853) (lf 68725718605853)) (lf 3506479)) (node (node (lf 14698127515) (lf 954863182198259756) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311925) (lf 8707800026287440527368) (lf 68723839311925) (lf 68723839311925)) (lf 16846250155) (lf 3252619)) (node (node (lf 105563922071696) (lf 1080966172666970164) (lf 105563922071696) (lf 105563922071696)) (node (lf 860249) (lf 945837291111579668) (lf 860249) (lf 860249)) (lf 16577880247) (lf 92368640737296)))) (node (node (node (node (lf 1138823) (lf 8855220860888101011472) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 9150449851752004452406) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906513037) (lf 108861583835156) (lf 15906513037) (lf 15906513037)) (lf 8389615723)) (node (node (lf 9887652997286160605194) (lf 12214255640) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 35737416605713) (lf 1062954524547579912) (lf 35737416605713) (lf 35737416605713)) (node (lf 120960776315028) (lf 891816085010481200) (lf 120960776315028) (lf 120960776315028)) (lf 17249018049)) (node (node (lf 1220629) (lf 1116985074618040360) (lf 1220629) (lf 1220629)) (node (lf 66524816023593) (lf 6789167505832317108232) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827023) (lf 118759872987196) (lf 1827023) (lf 1827023)) (lf 3408193)) (node (node (lf 121506572230805) (lf 1135023662652096556) (lf 121506572230805) (lf 121506572230805)) (node (lf 516151) (lf 6936741460621285212172) (lf 516151) (lf 516151)) (lf 16175194343) (lf 79167790276624))) (node (node (node (lf 1220741) (lf 9150449830861283524624) (lf 1220741) (lf 1220741)) (node (lf 101166412513416) (lf 119859250413626) (lf 101166412513416) (lf 101166412513416)) (node (lf 131405532717255) (lf 11140464678) (lf 131405532717255) (lf 131405532717255)) (lf 14020102025499227553852)) (node (node (lf 5301985295) (lf 16912449560) (lf 5301985295) (lf 5301985295)) (node (lf 133603213631667) (lf 860288695843356722) (lf 133603213631667) (lf 133603213631667)) (node (lf 1777753) (lf 114356189265968) (lf 1777753) (lf 1777753)) (lf 3522833)) (node (node (lf 5838921751) (lf 8855301938875533361192) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 1062924286098276360) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 893029) (lf 115462680232016) (lf 893029) (lf 893029)) (lf 3440975)) (node (node (lf 270363) (lf 8855256906177794457646) (lf 270363) (lf 270363)) (node (lf 1153027620231151800) (lf 828739304229896204) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 111225898279995991999184944) (lf 16644595832))) (node (node (node (lf 1677795333) (lf 1080949679992307736) (lf 1677795333) (lf 1677795333)) (node (lf 33538124898317) (lf 9298239982621621616704) (lf 33538124898317) (lf 33538124898317)) (node (lf 1728595) (lf 7969822195638356869162) (lf 1728595) (lf 1728595)) (lf 1056891)) (node (node (lf 26940249612297) (lf 95667980976156) (lf 26940249612297) (lf 26940249612297)) (node (lf 93696104730989123407855638) (lf 14497079384) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16644776150) (lf 103366038880306) (lf 16644776150) (lf 16644776150)) (lf 3211559)) (node (node (lf 84628054252196339615170568) (lf 11677319212) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738222026805) (lf 8707709954294892953608) (lf 35738222026805) (lf 35738222026805)) (lf 108807751488355205487820840) (lf 3211625)) (node (node (lf 1564815) (lf 138550143057966) (lf 1564815) (lf 1564815)) (node (lf 8486466157489704943750) (lf 990868890815528972) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16846315699) (lf 702640710196887568))) (node (node (node (lf 5033517067) (lf 131948911886360) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176664260774) (lf 138552827412566) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206034056095482002) (lf 129753781469226) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2023663)) (node (node (lf 936836693155233932) (lf 116558702215196) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 31339772813353) (lf 6272559592575707807752) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832853205) (lf 118759604551736) (lf 14832853205) (lf 14832853205)) (lf 3326259)) (node (node (lf 14698111115) (lf 864793387331960876) (lf 14698111115) (lf 14698111115)) (node (lf 33538661785629) (lf 118756383326216) (lf 33538661785629) (lf 33538661785629)) (lf 68726792429613) (lf 3449251)) (node (node (lf 15369314437) (lf 1080969471201902644) (lf 15369314437) (lf 15369314437)) (node (lf 7047159817) (lf 9932505108) (lf 7047159817) (lf 7047159817)) (lf 9150697582724241866934) (lf 783705503087034384)))) (node (node (node (node (lf 873778601320824964) (lf 954842291477315600) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1035927981531652230) (lf 119858981978166) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129756332376204) (lf 8707800032884510294036) (lf 129756332376204) (lf 129756332376204)) (lf 16980599027)) (node (node (lf 9731940491) (lf 954868679756480536) (lf 9731940491) (lf 9731940491)) (node (lf 62126769446953) (lf 860290892316508172) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311441748167) (lf 990895278289027120) (lf 119311441748167) (lf 119311441748167)) (lf 3219847)) (node (node (lf 29138736029701) (lf 95668786282536) (lf 29138736029701) (lf 29138736029701)) (node (lf 136902151184567) (lf 7969759126551875895304) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925349) (lf 12617318460) (lf 1925349) (lf 1925349)) (lf 3522881)) (node (node (lf 121506840682645) (lf 16643981356) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564855) (lf 828739301008605196) (lf 1564855) (lf 1564855)) (lf 16040943791) (lf 360483))) (node (node (node (lf 10134560903) (lf 8855391997673941401616) (lf 10134560903) (lf 10134560903)) (node (lf 90068884478223274941366282) (lf 138550948364346) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125265038) (lf 11140923430) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 139105067180253)) (node (node (lf 13892722831) (lf 8855193845887406506012) (lf 13892722831) (lf 13892722831)) (node (lf 133053122240658) (lf 11946156082) (lf 133053122240658) (lf 133053122240658)) (node (lf 8120901719) (lf 115455700910128) (lf 8120901719) (lf 8120901719)) (lf 3490073)) (node (node (lf 14429642887) (lf 8855392010868080934952) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393267) (lf 7305739390291907379208) (lf 138001394393267) (lf 138001394393267)) (node (lf 6912794663) (lf 118761349382226) (lf 6912794663) (lf 6912794663)) (lf 3227987)) (node (node (lf 221199) (lf 7822284274044454305838) (lf 221199) (lf 221199)) (node (lf 1630403) (lf 7674692288364302270476) (lf 1630403) (lf 1630403)) (lf 111225898279994892218925104) (lf 79167790186512))) (node (node (node (lf 2751668233) (lf 819747494782369816) (lf 2751668233) (lf 2751668233)) (node (lf 59927477755949) (lf 131955220676686) (lf 59927477755949) (lf 59927477755949)) (node (lf 133605092925651) (lf 7453331375972059414570) (lf 133605092925651) (lf 133605092925651)) (lf 1007735)) (node (node (lf 82209907429036952849072136) (lf 10469408796) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135802102669491) (lf 5460866824533992112136) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 11946229810) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3522857)) (node (node (lf 1946378259) (lf 100059182432300) (lf 1946378259) (lf 1946378259)) (node (lf 33539064504365) (lf 8117459179931387346952) (lf 33539064504365) (lf 33539064504365)) (lf 7181262891) (lf 3285391)) (node (node (lf 2214830097) (lf 954863182198259764) (lf 2214830097) (lf 2214830097)) (node (lf 581641) (lf 747678905225494548) (lf 581641) (lf 581641)) (lf 8121147479) (lf 8855139796094808195088))) (node (node (node (lf 13624254603) (lf 864786790262095896) (lf 13624254603) (lf 13624254603)) (node (lf 35737416622125) (lf 138553095848026) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704933397) (lf 1062947375842476080) (lf 5704933397) (lf 5704933397)) (lf 9445859000902036996286)) (node (node (lf 1812111379) (lf 119857237147676) (lf 1812111379) (lf 1812111379)) (node (lf 35737953558553) (lf 7305577260705321746440) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832853149) (lf 129754720993336) (lf 14832853149) (lf 14832853149)) (lf 3359031)) (node (node (lf 51129237069845) (lf 1116994970222805036) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115557187741) (lf 9127657480) (lf 106115557187741) (lf 106115557187741)) (lf 16175177963) (lf 3219847)) (node (node (lf 15302197380) (lf 14227767348) (lf 15302197380) (lf 15302197380)) (node (lf 14698537163) (lf 7453313349478921994260) (lf 14698537163) (lf 14698537163)) (lf 13872528070710259286072) (lf 864770297587662864)))) (node (node (node (node (lf 1409392645) (lf 100065222246416) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 9150666024534118629430) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523139655) (lf 972858890352525332) (lf 44535523139655) (lf 44535523139655)) (lf 16846315739)) (node (node (lf 10537279629) (lf 1135012667535654936) (lf 10537279629) (lf 10537279629)) (node (lf 91882494649641645491191848) (lf 12819152934) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 119311441649815) (lf 936857579513495600) (lf 119311441649815) (lf 119311441649815)) (lf 3318163)) (node (node (lf 117108525670533) (lf 11274715176) (lf 117108525670533) (lf 117108525670533)) (node (lf 1116998273120780456) (lf 828737101985349640) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1990887) (lf 114362497499206) (lf 1990887) (lf 1990887)) (lf 3227973)) (node (node (lf 121508719730837) (lf 1135043453861691436) (lf 121508719730837) (lf 121508719730837)) (node (lf 96716463925156082222497824) (lf 972854491231944716) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 8855513644349823500462) (lf 13087653934))) (node (node (node (lf 13355835527) (lf 136349106503696) (lf 13355835527) (lf 13355835527)) (node (lf 102266259726474) (lf 9150539929242110165056) (lf 102266259726474) (lf 102266259726474)) (node (lf 5436465169) (lf 909820588183650346) (lf 5436465169) (lf 5436465169)) (lf 141304224653501)) (node (node (lf 13892706439) (lf 954848888547016732) (lf 13892706439) (lf 13892706439)) (node (lf 31339638579221) (lf 990896933730746424) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973385241) (lf 120953259130928) (lf 5973385241) (lf 5973385241)) (lf 3391773)) (node (node (lf 18143619751945) (lf 138549740404776) (lf 18143619751945) (lf 18143619751945)) (node (lf 138001260109995) (lf 8707691939896383438856) (lf 138001260109995) (lf 138001260109995)) (node (lf 16577781927) (lf 1062968266563846232) (lf 16577781927) (lf 16577781927)) (lf 3490135)) (node (node (lf 1319063) (lf 113261375242286) (lf 1319063) (lf 1319063)) (node (lf 5839118407) (lf 103363488743436) (lf 5839118407) (lf 5839118407)) (lf 132507124990160) (lf 864770297587499024))) (node (node (node (lf 79174032212100) (lf 1116985074618007576) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941189349415) (lf 117661971955796) (lf 26941189349415) (lf 26941189349415)) (node (lf 133604958691475) (lf 891806191687614506) (lf 133604958691475) (lf 133604958691475)) (lf 2105595)) (node (node (lf 114908697059465) (lf 9150404801462079504412) (lf 114908697059465) (lf 114908697059465)) (node (lf 135801968418983) (lf 6789032397843495747592) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 7674737348549831868472) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326251)) (node (node (lf 85232590957988797898440714) (lf 426028) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570860077) (lf 7969903241739952013320) (lf 68723570860077) (lf 68723570860077)) (lf 15906726059) (lf 3457393)) (node (node (lf 4362346513) (lf 1135007169977434164) (lf 4362346513) (lf 4362346513)) (node (lf 7047012361) (lf 765693307493105684) (lf 7047012361) (lf 7047012361)) (lf 16712130791) (lf 756683905725431824))) (node (node (node (lf 13624369291) (lf 105557411659800) (lf 13624369291) (lf 13624369291)) (node (lf 26941189333009) (lf 860280996443275272) (lf 26941189333009) (lf 26941189333009)) (node (lf 6241820693) (lf 909828284765110320) (lf 6241820693) (lf 6241820693)) (lf 8658067521)) (node (node (lf 12013707411) (lf 9298239962830412316700) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 666607518621007880) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053717661) (lf 8117504244514963456060) (lf 139103053717661) (lf 139103053717661)) (lf 3522871)) (node (node (lf 51131384569869) (lf 1080969471201902636) (lf 51131384569869) (lf 51131384569869)) (node (lf 105565801365660) (lf 6936642381429482881036) (lf 105565801365660) (lf 105565801365660)) (lf 16980517101) (lf 3506557)) (node (node (lf 88859811120685952419553314) (lf 16107044916) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14832771275) (lf 8117396136133673811988) (lf 14832771275) (lf 14832771275)) (lf 136905775325369) (lf 1080943082922672144))))) (node (node (node (node (node (lf 1138821) (lf 7084333429808762830864) (lf 1138821) (lf 1138821)) (node (lf 100616656707719) (lf 7822284278442500816950) (lf 100616656707719) (lf 100616656707719)) (node (lf 15906463885) (lf 846758100785922068) (lf 15906463885) (lf 15906463885)) (lf 136905708208312)) (node (node (lf 80999653353768227677749252) (lf 136347495333912) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416605737) (lf 909832137216704520) (lf 35737416605737) (lf 35737416605737)) (node (lf 120960776315090) (lf 101162049536048) (lf 120960776315090) (lf 120960776315090)) (lf 17249050865)) (node (node (lf 14161240211) (lf 954855485616783400) (lf 14161240211) (lf 14161240211)) (node (lf 66524279119913) (lf 8707610875103090622472) (lf 66524279119913) (lf 66524279119913)) (node (lf 778319) (lf 115461338054716) (lf 778319) (lf 778319)) (lf 3506491)) (node (node (lf 85837127663781805736230924) (lf 14227767340) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138551351550108) (lf 747674510937079820) (lf 138551351550108) (lf 138551351550108)) (lf 7584210991) (lf 3441023))) (node (node (node (lf 1122437) (lf 7822284257551779889168) (lf 1122437) (lf 1122437)) (node (lf 11342766217) (lf 113262180548666) (lf 11342766217) (lf 11342766217)) (node (lf 114912858300559) (lf 9932963860) (lf 114912858300559) (lf 114912858300559)) (lf 9298289549712696230074)) (node (node (lf 5301739535) (lf 14630469656) (lf 5301739535) (lf 5301739535)) (node (lf 30240126951443) (lf 120959097602096) (lf 30240126951443) (lf 30240126951443)) (node (lf 9076798002144061571222) (lf 111057654333488) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3375377)) (node (node (lf 116558702747780) (lf 102265856147496) (lf 116558702747780) (lf 116558702747780)) (node (lf 1531963) (lf 945830694041813000) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 1062958370959196230) (lf 1876069) (lf 1876069)) (lf 3244363)) (node (node (lf 8117414157133615939724) (lf 1080959575597154350) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 141300197728441) (lf 97865930522636) (lf 141300197728441) (lf 141300197728441)) (lf 62129722499121) (lf 13087801408))) (node (node (node (lf 1122313) (lf 819740897712504856) (lf 1122313) (lf 1122313)) (node (lf 33538393350187) (lf 136352327729216) (lf 33538393350187) (lf 33538393350187)) (node (lf 132505178595473) (lf 6936777505910978658346) (lf 132505178595473) (lf 132505178595473)) (lf 1153060609606779068)) (node (node (lf 26939175854089) (lf 6862972507520915324956) (lf 26939175854089) (lf 26939175854089)) (node (lf 11363464596172608782356) (lf 108864469794886) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14564376788) (lf 15838576688) (lf 14564376788) (lf 14564376788)) (lf 3440927)) (node (node (lf 84626873552489231146975240) (lf 837765192095219756) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9224227824150619963546) (lf 7969840191345168711688) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66528037642281) (lf 15838576744) (lf 66528037642281) (lf 66528037642281)) (lf 3514795)) (node (node (lf 1564827) (lf 119858445107246) (lf 1564827) (lf 1564827)) (node (lf 963883583311200390) (lf 972854492306014220) (lf 963883583311200390) (lf 963883583311200390)) (lf 16577880275) (lf 6198808649475800924176))) (node (node (node (lf 2885787659) (lf 105557411594264) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971407) (lf 9150666041026793046100) (lf 131403384971407) (lf 131403384971407)) (node (lf 8043744303020015894674) (lf 118758665027626) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2056439)) (node (node (lf 720655664502898824) (lf 8855301932278463594524) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653868811560468630) (lf 630578721601978376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718556701) (lf 114361557975096) (lf 68725718556701) (lf 68725718556701)) (lf 3178801)) (node (node (lf 12550627475) (lf 12214255660) (lf 12550627475) (lf 12550627475)) (node (lf 35738221912093) (lf 115457848393736) (lf 35738221912093) (lf 35738221912093)) (lf 15772246187) (lf 3375481)) (node (node (lf 319523) (lf 1135009369000722484) (lf 319523) (lf 319523)) (node (lf 729097) (lf 972858889278455828) (lf 729097) (lf 729097)) (lf 16577781975) (lf 8855193839290336739344)))) (node (node (node (node (lf 1204359) (lf 9150368766067990708240) (lf 1204359) (lf 1204359)) (node (lf 819750800968704134) (lf 113261912113206) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 15906611341) (lf 909808495569223700) (lf 15906611341) (lf 15906611341)) (lf 8389615707)) (node (node (lf 9887652997285959254020) (lf 1080963973643681816) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 62126769446957) (lf 12818907144) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761367) (lf 909830483788398640) (lf 1761367) (lf 1761367)) (lf 17248952513)) (node (node (lf 29138736029715) (lf 1134999473395957800) (lf 29138736029715) (lf 29138736029715)) (node (lf 66524816023577) (lf 6936741458422261956616) (lf 66524816023577) (lf 66524816023577)) (node (lf 942187) (lf 990895279094595644) (lf 942187) (lf 942187)) (lf 3440961)) (node (node (lf 103914386186381) (lf 14362001452) (lf 103914386186381) (lf 103914386186381)) (node (lf 516143) (lf 7305676342096147333132) (lf 516143) (lf 516143)) (lf 16175194319) (lf 13087408144))) (node (node (node (lf 2617319431) (lf 9298023783451228373008) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 9150566947541339553850) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 97867675353126) (lf 113813078204559) (lf 113813078204559)) (lf 14020102025499227422780)) (node (node (lf 9731956875) (lf 1117024657037197336) (lf 9731956875) (lf 9731956875)) (node (lf 133603213598867) (lf 891817741525762098) (lf 133603213598867) (lf 133603213598867)) (node (lf 5973401685) (lf 1062963868517138480) (lf 5973401685) (lf 5973401685)) (lf 3375385)) (node (node (lf 12282159251) (lf 9150449844055423057960) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 9127198728) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1941733) (lf 972891875701358672) (lf 1941733) (lf 1941733)) (lf 3490127)) (node (node (lf 270359) (lf 7084387489496965791790) (lf 270359) (lf 270359)) (node (lf 9445602264933595545760) (lf 8707691942095406694412) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 111225344864161882050265136) (lf 16913031292))) (node (node (node (lf 22541666230281) (lf 1116978477548142616) (lf 22541666230281) (lf 22541666230281)) (node (lf 59927477723179) (lf 9298276011418640646208) (lf 59927477723179) (lf 59927477723179)) (node (lf 12470512451469814947858) (lf 828755796904312874) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 1056887)) (node (node (lf 82209907356971112272592904) (lf 8855220867485170778140) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 93696104730989123407757334) (lf 120959097700444) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16644776148) (lf 108863597101106) (lf 16644776148) (lf 16644776148)) (lf 3375401)) (node (node (lf 84628054252200188107210760) (lf 1080959575597105196) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35738222026797) (lf 103363220307976) (lf 35738222026797) (lf 35738222026797)) (lf 1925227) (lf 3178861)) (node (node (lf 8191210140627507527822) (lf 9150666020136072118318) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 663623) (lf 1062926485121990668) (lf 663623) (lf 663623)) (lf 16309182643) (lf 7084252365015470014480))) (node (node (node (lf 9597722763) (lf 136347495268376) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260750) (lf 9150666042126304673878) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 828760191729549360) (lf 1744981) (lf 1744981)) (lf 2023615)) (node (node (lf 936836693155233928) (lf 8855392004271011168284) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 31339772813337) (lf 666607514862911496) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103053766869) (lf 120958627840056) (lf 139103053766869) (lf 139103053766869)) (lf 3375413)) (node (node (lf 14698373275) (lf 954865381221548076) (lf 14698373275) (lf 14698373275)) (node (lf 68723570810925) (lf 990866691792273416) (lf 68723570810925) (lf 68723570810925)) (lf 13429788193594314408036) (lf 3506553)) (node (node (lf 1376388) (lf 1116998268757737524) (lf 1376388) (lf 1376388)) (node (lf 12101532535098593296392) (lf 801722104512135188) (lf 12101532535098593296392) (lf 12101532535098593296392)) (lf 2039929) (lf 79168327221264)))) (node (node (node (node (lf 1089541) (lf 9664102416) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 131953610063926) (lf 1384489) (lf 1384489)) (node (lf 129757137682572) (lf 114359142055956) (lf 129757137682572) (lf 129757137682572)) (lf 16980599019)) (node (node (lf 10537246859) (lf 12885426200) (lf 10537246859) (lf 10537246859)) (node (lf 62125695639569) (lf 105012756545548) (lf 62125695639569) (lf 62125695639569)) (node (lf 135804250415315) (lf 103361072824368) (lf 135804250415315) (lf 135804250415315)) (lf 3227907)) (node (node (lf 46732801155093) (lf 8855220874082240544808) (lf 46732801155093) (lf 46732801155093)) (node (lf 136901614297257) (lf 765686710423339016) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990885) (lf 129754989428796) (lf 1990885) (lf 1990885)) (lf 3547567)) (node (node (lf 103914654638221) (lf 16912449580) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564847) (lf 846753699786522636) (lf 1564847) (lf 1564847)) (lf 16040911055) (lf 1597484))) (node (node (node (lf 11208302727) (lf 117657408552976) (lf 11208302727) (lf 11208302727)) (node (lf 90068884532266470469812234) (lf 113262583201856) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092016033906830) (lf 801734195516145706) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 139105067180221)) (node (node (lf 11745222795) (lf 783712100156801052) (lf 11745222795) (lf 11745222795)) (node (lf 133053390676114) (lf 860290895269298232) (lf 133053390676114) (lf 133053390676114)) (node (lf 5973401625) (lf 14093533232) (lf 5973401625) (lf 5973401625)) (lf 3522841)) (node (node (lf 14429905047) (lf 9150539916047970631720) (lf 14429905047) (lf 14429905047)) (node (lf 103916399583387) (lf 7674674271766769500168) (lf 103916399583387) (lf 103916399583387)) (node (lf 16040911047) (lf 120960372670546) (lf 16040911047) (lf 16040911047)) (lf 3277139)) (node (node (lf 188431) (lf 105564793733166) (lf 188431) (lf 188431)) (node (lf 1663171) (lf 7969840193544191967244) (lf 1663171) (lf 1663171)) (lf 132507192107217) (lf 783705503086870544))) (node (node (node (lf 92918464454791) (lf 864783491727163416) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926672416781) (lf 136353267253326) (lf 59926672416781) (lf 59926672416781)) (node (lf 118211795902611) (lf 846770195413827626) (lf 118211795902611) (lf 118211795902611)) (lf 1007727)) (node (node (lf 82209907429036952849055752) (lf 1080949679992504348) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 101717107859607) (lf 6124949611188743929864) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 129754318340146) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3162411)) (node (node (lf 3959660571) (lf 102258474123308) (lf 3959660571) (lf 3959660571)) (node (lf 33539064504349) (lf 891787499989942280) (lf 33539064504349) (lf 33539064504349)) (lf 16040960235) (lf 3375473)) (node (node (lf 4362346525) (lf 12214255668) (lf 4362346525) (lf 4362346525)) (node (lf 7047094343) (lf 6789167512429386874900) (lf 7047094343) (lf 7047094343)) (lf 8121147447) (lf 9297861653864642740240))) (node (node (node (lf 11476787339) (lf 11677319192) (lf 11476787339) (lf 11476787339)) (node (lf 26941189365777) (lf 136355548954736) (lf 26941189365777) (lf 26941189365777)) (node (lf 6241853525) (lf 11945787440) (lf 6241853525) (lf 6241853525)) (lf 2105473)) (node (node (lf 5570453523) (lf 131951865233436) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023607) (lf 7674512142180183867400) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053766813) (lf 891816087292264508) (lf 139103053766813) (lf 139103053766813)) (lf 3408183)) (node (node (lf 33537050976269) (lf 1135009369000722476) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472891) (lf 129751499767816) (lf 139101174472891) (lf 139101174472891)) (lf 16980484331) (lf 3375485)) (node (node (lf 1867908) (lf 1080980466318344244) (lf 1867908) (lf 1867908)) (node (lf 13893197963) (lf 7674674278363839266836) (lf 13893197963) (lf 13893197963)) (lf 13872496543862660726840) (lf 927820693310373904)))) (node (node (node (node (lf 106501) (lf 8855256889685120040976) (lf 106501) (lf 106501)) (node (lf 57727649128457) (lf 7822284280641524072506) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929465358) (lf 118757188632596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16846315707)) (node (node (lf 10537246853) (lf 13825064984) (lf 10537246853) (lf 10537246853)) (node (lf 91882494582086001678942224) (lf 860288695306485802) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804116164807) (lf 972886377069330480) (lf 135804116164807) (lf 135804116164807)) (lf 3178765)) (node (node (lf 85771907383428) (lf 1080956277062271016) (lf 85771907383428) (lf 85771907383428)) (node (lf 136352328261814) (lf 846751500763267080) (lf 136352328261814) (lf 136352328261814)) (node (lf 1892547) (lf 972886378143219782) (lf 1892547) (lf 1892547)) (lf 3260741)) (node (node (lf 121508719730829) (lf 819750793317351470) (lf 121508719730829) (lf 121508719730829)) (node (lf 96718788228421268288241696) (lf 990868890009862156) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1974385) (lf 426019))) (node (node (node (lf 11208417415) (lf 138548129792016) (lf 11208417415) (lf 11208417415)) (node (lf 128655344124075) (lf 9298113881832055013440) (lf 128655344124075) (lf 128655344124075)) (node (lf 62127843434513) (lf 990885382684278826) (lf 62127843434513) (lf 62127843434513)) (lf 141304224522429)) (node (node (lf 13892968591) (lf 10469343260) (lf 13892968591) (lf 13892968591)) (node (lf 33538661834773) (lf 105015709335608) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526426865689) (lf 1062970465587003440) (lf 66526426865689) (lf 66526426865689)) (lf 3440925)) (node (node (lf 31337759285257) (lf 9150666016837537234984) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260109979) (lf 7305757404690416893960) (lf 138001260109979) (lf 138001260109979)) (node (lf 15503777959) (lf 14496366680) (lf 15503777959) (lf 15503777959)) (lf 3539287)) (node (node (lf 1319055) (lf 116559910174766) (lf 1319055) (lf 1319055)) (node (lf 127008023109831) (lf 8707754992490189996044) (lf 127008023109831) (lf 127008023109831)) (lf 140753663541456) (lf 954842291477086224))) (node (node (node (lf 92368171745412) (lf 1134999473395925016) (lf 92368171745412) (lf 92368171745412)) (node (lf 91277957943850287122169870) (lf 119860995244116) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133605361377491) (lf 909820590197129258) (lf 133605361377491) (lf 133605361377491)) (lf 2105591)) (node (node (lf 88520417976457) (lf 102265050841116) (lf 88520417976457) (lf 88520417976457)) (node (lf 7010591510958326464662) (lf 6936606350433440595976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 891813888269008952) (lf 1810525) (lf 1810525)) (lf 3359023)) (node (node (lf 10537361555) (lf 131948911951916) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 8707773004689676255240) (lf 68723570860061) (lf 68723570860061)) (lf 16040943819) (lf 3482023)) (node (node (lf 10805813393) (lf 864793387331960884) (lf 10805813393) (lf 10805813393)) (node (lf 729169) (lf 93468420816916) (lf 729169) (lf 729169)) (lf 16712130775) (lf 7084306408210998558736))) (node (node (node (lf 13624500363) (lf 116553870114840) (lf 13624500363) (lf 13624500363)) (node (lf 62125695688745) (lf 105012487651336) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510599237843) (lf 936849882931986480) (lf 121510599237843) (lf 121510599237843)) (lf 8658034801)) (node (node (lf 14161191059) (lf 783718697226567720) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542185) (lf 8707529810309797806088) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980353181) (lf 936852083566051388) (lf 16980353181) (lf 16980353181)) (lf 3359035)) (node (node (lf 85835946946058649289785356) (lf 1116998268757737516) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138551351550138) (lf 7674512144379207122956) (lf 138551351550138) (lf 138551351550138)) (lf 16980484325) (lf 3539325)) (node (node (lf 88859811084653856798556166) (lf 16643981364) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906513099) (lf 828743702276407316) (lf 15906513099) (lf 15906513099)) (lf 141303956054201) (lf 1116971880478507024))))))
set_option maxRecDepth 524288 in
private def p27563 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bc63bd86f08d8f1e0c36346998f061a6239cc7830e711cae3c1872a8dff1e0c37f46f58f061bd23a1c7550e8505763b2815c8e831d943a047278eca1c9a374c7750dd11a4e3b986928e671dcc399465b8f16196a3a5c7850cb51d263c4865a8d931e1c32d46c78f02196a288c74b0a211b163a4851083731b240dc46b98d8e06e234cc6c50371057635c815c80071a6400146978d2e000a349c6930005380e1fd842308310cae1c5832a865b0e2c196432f87160cba248c5050921124e28284928843141c21041278a12049a6f0c3911bc1378e1c98de2977702745dd4de9877237a26e9c5551ba537160f18dc49b6b173c6da4d99807236626d1c38b1b45369e2848da69aef0e5c6bb4d6789ee359a6b8c02d1ae109b61cb826c886f143421b44d58a1213521fdc3b707f510c62868430886b143421a42e1872a0b82172c39505c90b9e1ca82e688cb0ee4232434987260d221a1c39306850d061c9834088db0ee423644678772119a1e5c3b5079512ae28584aa8953142c25444a78a16129a16fc39505bd0b8e1ca82e29ac70e4c6b143cd876a0f321e4c3b507910f161da83c4878f0ed41e3446b877211aa251c50b0945129628584a4875b0e441d643af87220eba1d5c3910755137628484dc89b3142426c44d78a12135a26dc50909b537ce1da8df29c0314bc6d84dc383c2370a6c1c50b1b05363e1ca8d8e9bff02746e24dfd81de00ec10846b38eda1aca092c0ff0249016e059805a8da31db4368473d8e8e1cf237cc76d0df137ee2c885ba9bf307841d84df78a7a180a6fac5730af21492134c67504d2073a6f9c0430a7e0f326f8c0bb016e00526f7cbe9192a05dc5cf4ded85120a2c41542f987720be257dc397016635da361c7170d85248e49187d9051e1f9a491c28d0532242a258c4bf09622292445c58d0b1614923b5c76d0ed5215e445892310ae0bdc42a4923861e0bf4491488b86220bec186888a95cb37b4572817b02fa2b52572cafb02ee2b926f6caf315be05e45a44deb984611d469b44698cbe199c32142f98b9e11a2179c2f905e5341e60484751a0d28365f68475196d11a60848468913722ac49d804f10790d161c983448dbb1c2436e42f985f20c2c17a892485f324bc17c8a0c85e7224442e82f3113537a607f846a9bcf00dc1094de58a7a14e433a4de38c360d126f0c689075d098605282609777077c1bc84ff17250d1e1c9834697470e4c30d83469727058c0d34b8d8ace01fc121462f8cf218ba138c39704e127be1c881e1075508de4f78236849f093c5c48b8d04962eea5c4cd49048e2e4a127cb89172e093c5d14c5984a63162119c1e900ce08ca6efc26d1bbb16642ca8524846f07a403382369bb7265441e808511f1357611282e3042910961fd8425083127be3a6869e93b72f8458e81411905274e5868bd702823132443cd5d110e27bc4e9830f13b527be17a82fd13dd221e6ae888710f60bdc43e4dd9805a047a5c3c21f04322e1a6ebcb07165a086c5b94dd5803e37426e9c1e900da08da6e8c52d0775373e01581ee9b9b00ac0fb4dcb8a3614743134d658a7e35926e4c1190301371e2c3838f050a029412f47598ef21dec3ac4dc5816603b26e1c37b1b831a241d84dbf8b0e15ac2d84dbd8cfa0e7a6ddc1e3076136e66d686850ce903c6036823481d703c40df80ea9b6f09fc14a880681d302d40744db5821211b2166c38d059936ce1da803d017e0f326d8c02b03e536be2858d6b002a057c0e746df8f061b7a35ec77b0d7936b630b86150a4936ae0f180b301dd0ece1c8868d062a0eca6d4c391076510ce28680bf0865369e30e845909b1369601480fb0029368e309815b0659188e1c986230b1619d26d0c02d0919367e2e78109056906ae05981e301cd06a60d481bb0355147e03d851f0a3609140b380148c17186c33a46078c16197c3034d9d8d0e190a6cdc7390f061aba6ccc5190a260f226cbc5510ae13656013805c9b2702840c48191039d1d4e19b81ce8e3b1c743b287529b23065c06f80a09b1f17ac09b82e29b1b145c19882b69b170f846754d89801a001c02e4d87801a001c6c2c0e100b9360e2f58137094d1c9639287730d3d360609585d51aff053c6bec5f91af71ad43a3876e9af306fc0de82710cda0b926bbc59104e135d61c681290bae0b3c2fc86f50f061d9a093c61909b1048609380090241018e03980a080c3018c00280609ae70b5c01f82128b8303ec08f45bd8b7a19842e040fb81f603e40e74d71844a07ba219c59b086509be1cb826e8c9714342cd84368c93192432e864a9adf35ac0e747298a1a10ca36bc7290dad35b63b987248e9b1dcc36b47378142004408f469b8d361cda34ac6950e991d3e39287298ee61d3a366c7750d9909ae1cb826a8d3b1a7439446cb8ee61b2a6b5c131026a00526b4c133025e00521d8c3910761359e30c816509b1359602182129ac70dd40f083b087430e241d04d6181fa0ad26afc05700b200526aecd5d1abe0c24178888a9abf357450682ef1135357618182eb0602224262cc257049231626adc355143d35662d485a719e1355e0df81c5034d35561e983e907ca2d4a6a9c51d055a08526a8c6650cba058c1a24d4f81fa005429182b69a9b35342d385a1192d353664c85a91a25198e33286631a9700ec01f81ce9a93096412a824f1711) (q (ReplayFast.packedGroup 6 0x2432282c505071617641528663859a196e37e865a82b7056c41e422f84e2080c105832082b713ec53b87ad02b60dd40b18d6317261dfc71381a50cba198404b811b068e265400a856b0cc632642ae8241044337c4138415b98de0ba433d8a330c2226542b5815b132a24ec1488a331156226c0ec8e2b02a607140b086e1139636f4110415b932a0a4451982e909f60e444ff831311562864152812902b629cc7388c750d9e059411746cf932a28cc4e582311c6230da117c4fb1c4e265414887ad1b7a08bc6ed415b932a0a44519815b1b461b84381870513961be43ae8dbd1c860b32117c16509f6046c22d8e0f034632bc26b42218dbe07e411086d30d9e1b4435586ff0eb603542d88583045d38ae27d8e2703dd383e0b284fb0236116c0d1840109ad376e2848df1039e376c334859517360054121803f04d5376e1378271171a080c26b8453027131be27d83ab1b520dd44ca8a3305221844356825f139631bc4554dc7817e09c2637c3ab06ea35e47428c6e8d5b28cc4ca8439087e36f452b89cb0d5a1b840ad8a729af327fc6bc893a98df28cc4ff8c6f143136f621c843f1956295a370c2311b8e1b841974caf880e32ba6bcc305009e1e1c58e4c6f89f60bbc1528c6f0562367c08d848a997f17641664cab88662e346c040d391f220f453b80d3148d2e6e1fc816d09b51d5e012805d0e93003c08f46ad87ea32aa069c0d30d591cc608c8c228e5b12f460f46ad94c6139c74046a99b7a05fa0c1ce2b0e59034e069818309be13945398e790306139453984df01a619ec5198611089627fc0ea8a3302ae1dfc21c83f50d5a272c05285871af224ec354873107560c4c7398a188d5307546d482e9062622ac50c811100a204a406a86a9028d1cc6519838b0cbe19741d384db09aa070c0b4845908a60adc53582e30a0a286409685d90e911ab61fa8d81017e166c1388437008614fc1e5845309aa135c310816d0485060e069877f0306376c4ca8b9f0ad6103465f418389da29cc0ac860f03062652069cb9b09ca137c0ea8a730eae383c3bf862502de295c26d843f014e16141f8841f0e62376c35680d28eaf2e6c2728a7303aa18a44ff8a3302ae1844220875714ae029c7448a191d0e0a5c142893b1d0a272a744c50707160a941968707037204a445547578c521d5c4e582851d0f0e146484cab8cba198426d81c50e512e6e220877f1956376c4ca8b9b0ad6103c6574a2f8c22183c5174e85862636a4741c65f0cc239da0c1c67b03aa15ac04281829d031dfc6608ddb132a2e942b5840f198d1dfe14889948dc31c0437041838efe060a067c1510d52033a73fc6b30d7139f614289509cf700a40504e799c1e112a73ac20104da09ac3368e749cef08041388e7583920b92739c327054a31c4738c2b3056204146d34e6f88a6360a736c53f00860f2a6c0c0bf1b0139ae0458e698d4a1c82733c54904451c6e34a871a81d302740744e6580fe0902731c0250f160052730c1c501dd397e2b387289cbb14ec1e54e5b81fa048a72cc5150481395e0138d758a5e07da3afc56b0cf635d43af4e558a2a3732729c1bf0761394610582ab002936ee3478dba9c9f057c0b08d5e9c9b02646d74e4b82be058400a4e498252053a6e0c1e31b81391e16d82b49af315240298d789c8b058c5d14e438cb216c2720c15f0236069271fc5e30ce916262c4841e9c7b172433a4e3b83c238e634783b09c6f00b40fb4e359c06105a719c03900b938c62ae823e9c5f1a3c2df4e2d84020b940e48d769c571cec2494e2980a20352117c0a3036a08ba713c09f023a068a3a8c6950ea11b7e13582710b2a090a354c6b30d511a9e36f86a69c4b0e7c6db814e9c4735a41724e218c4a137270fc5d9025a124a70ec61f02ce0abc1a44e1b8d7e1acc0a5477f8c621b0e361877e9c3300dc1084e178256053a70ac52f03e1384e0b284da9b270fdc040475787ea10ca12fc6110ebe161c11887570dbe1bfc6c9825e9c2302740764e0f87ea19460b7862509b516d633684a8845f0cbc117826e8b5f16d432885ae9c1b1a0c1d04e0b8d561c4a704c0b304dd07d601381f49c0f15fc3214e05816636426f6c57f03e1377e3ae85b29b7f186426d47638e2a1d8a6dec6bd0d6136de35a87129b2706d419747898f1203526c8c59104dd36062cd826e8dab1b543b14d7981aa1e242d94d758eb218c26aec09d03451b7636e851097131214090485783c236a23c5c033006a073a3a4c1b90e911e2635687628f0f009c0f7478595b62cb41288b0a8f072e84661825118811e062c8826c8ef704242e782b684d30e5c13447798052364a212c3b708491dd66ae82108ee70e5c6ef476d897236023b2c25317111d7e33d8dbe8e8f0bf46ba4745850e37b2130c38f04c10bce42b82f28e5f0a5c6db4389871236f2078c55501e11c5e0e08d788747008c6c842cf87120e8a12fc38f04bd08d60f4823483fb0e3416741e783ce07f20ffc1e703fd0aa60f582a8873f0e241cf439d87120e7220fc507083d1c5638b87148dfb1c5c37e46d58e2e1b5235bc7170d6d1ab638b86ac83731d1c0dc46c18e8e1b02391c7470e5d1aae3a386aa8e131d1c39146b58e8e1ad2375c7090dd51a9638486a48ddb1c2437646a38e8a1a8a3aec75f0eb91bce3b686f28e771db439d47558ef61de2380c77b0e01) (ReplayFast.packedGroup 6 0x381a11ac25104693d4e3478da89acf04cc7a940e9888a03a2078c1e901e114262848d669ee306ec0e280ec9edf0e1c0b183489edb002c445423580ce154c11a4f6b804a048a356c5eb0d593d962788f649ed3175c1664f6780e601bc1374f6588a63d8e0b284d89ebb19b433485d11115187630e8f5c9ec301041e34b5387c60f3c5a94f5f838606f40d14f5d82ca117c27a84d888c7003c0988462887b3d7421e844114a93d76418843b10753d6e27d84f508d53d6629b83c89eaf19cc336850b026a12a47aac03d039d3d4e10382e49ea3077c05881ce9e973d347a54f4f845601827a6c3e31e99347668e83d3079e34ca68ecd2907c234727a6c3e907aa346a7a5cf4b16c60f4c5a84f4b87c20f3c5ab47418a1a02d40e7473583b6052a275c3b50a7e36b2228c4d108a213ac3a08734912b3d2c7a689e9022222527a6c119022621f27a5c84911a2045c4714f49915612cc5354f479d5216f22c9c5930a493d162b5867b0b613d0e03982429e83198433486429e7f1a1430040e983be03a279ec1e1075d3cee14782990ff51cce1128e14889f1ccc2274d858046361279cc15f0e721d9a02fc22b00bd3cde1bc86469e6b003c15a4f07804e3c1a6f3c2291bcd3cce03982409e63144c71b4f2f82963cb66db839e9e5715f41c34f2981fa047a793c55d048539fe73f81488007114407b80029e4b15742c0445189a21142791c0fd056d1a6e01381f6811f09440478e691ba1000e34d80028e4f1a5c39383f29e4314541214f1f8a3a0ad278ec00d0ee91a4e03f856707f502ae00680a0815302a405586929e373c0475481a29e3315741218f17800e07da78ac33106fd3c4e198837c9e230b9c18f4f0f800a0f1a453c84b114e13944564f0d8afa112a785c57d0b75377e22485be8e97377c16746138c261d2c2824a5194a210ec5344ddf9bbe1c42784c4b509822292783c03700bd3c1607f846c9e0703f46ec4db5877236d2780c52f1c6d3bfe01c83c69dfb18940b783469df71544762c52d1d89182e343860a806300c40ff46638bae198a77cce9707f53bde19882429deb01a40454ef3899e3bc434586749de3133c2ef84c687e701a42a883f29ddf0b441094eed8c361912724c5eb1c913bae26088f89dd31a041cf8ee78a2217d2228c0f70b8a1142376c35312b1144638a877085530aa4376851095330e4c1ca82b30a2e373454c4ee595060fa456145718aa615c2762c3bb0e3a15c2563c393072a1b4a14ec25d05392a7623a83ba950b09dc14689b8841f2a741078a9d1d8a2b1c5424ee3850a0a6443a4ac7953a3b141f483d5158d374e17a87f08dbb0bd44a245558aaa1b746e94ee185fa0c3c4b14edf8fde250c14089589dbb0e4c1ca83971d8308fc760823c841f089c1074edb8df21ae276cc8ff0502240a76bc0e113853b56095815f1da735ec0a54a8b85320a144da4a8595160f4c5424ed1800a003c091431d872a0e4418e4ecf80ce022a766c56700fe0912765c55507e520de25c88369d93141c05681b89d8f1eec17b87bc9d8b0e541cb8ec38a7e010c10a4ec18a363afe00682149d7b00e41e54ebb892a131a75cc0391b093ade52582fd14153ad62df840d0b753a961c983971d493ace4bf82f512d53ac61c983971c613abe1be819f0c853ab64f68281134d3aae1c9839106fd3aa62978dcc811f019c0474ea78022048a752c07304793a8e07f8122863b0c7433283950cde0e4418d8602841f0e541cb8037041d3a861b283889d3f0e2c30886c68e171bd438544638a3a0f2423184aa9d3b1a2c2dd4e3d8b9a38f22c4c0ad0b113a6e32f866d0b753a6604e81df034d3a5e0b7862509b13a5605780b100293a4e70582ce9d2317a41734e8f83c63a3618c8e809d1709c436f86611ac53a261b9835f12e51c0e37c87028e971c043a54e8787aa328a740c68d1b5136960398da49cf313942718a6483fb0bf409485d703f939ce73888ab096a2292738c4b7098229aa72fc995098221aa724c1370955057e2ea85f4820f057c0d04103820e040c0e74e4788a6128a722c1db06ca19f4180839e9c870e4c0b181ce9c57058c1a34e0f80a239226a9cd531c8d376e27d8e270dc200526e4c2410b26397a6e3c43b14ad36f604e80ea9b47166c05f84349b27058405c8d92997f04b465f4d79832603ea657c07318eb157412046bb86f23912105c1631bc505fe0ac84e31b91031e05d820b04e103160ab838b03aa031c0bf80c501921ae43598146818f1afc35d86b30d32031c0a34c6f8b36371a61bc1c905cd2e4e028814e945f15941214a298222074c0c046318c1e18c20adc6b50df5034e069815b148d270e012805c913704bc16f477f84d608e46b4475f8f160172382c2ab1be11b860af811b0345056e0ad883c8a0b0a946d1415b82b60dd453b877f1935097e096850482b7056c12f89ff14ee265414888ab0dc2298c5198a19022e0a9463b86d317d91b864ff899511560a441898a631136045c5978bed004a07ba369c0fd05611ab609b84a884bf36a41d589ff14ee097c369877f115628641778c8a84bf197437089950ad622ac356870504be045c6638cb119822fb41ff84e10316136c539425f9452097c4e1470589be13d4517875f13951ab65318a33022e18445f6819d0d591b86142829112a11b4e74286cf1af222aa367c2970522))) (q (q (ReplayFast.packedGroup 6 0x250a4a8cd8d03da08ac11285a50b4e3f1c4ae89511f6221aa4a8c66d12fe0a0c4a88fd19a2a3c4a7d8c22b044a0ba41a586610cda180418b84ad12f6076c1cf870f0d663f440a581111f623f3c0484fd18252259a7d8c1111f9e145428986730ce234cc06d83d51f6234a27e7c1df117d3f361de84929f8f3f1c7e5c86705321ed27e3c0510ff536360f780271b1a0e947e38b749f930ddc15b4fc79b9e07bc01380911f8a1ed46e781ef004e3f1404880550fb13f160648bd08d9f1b3c3ff4d8d83de009c00480051b9e19b44c0831b1f2e02440de81df06fa3bbc1738d8d1f4a3f0e7e18283052a23fa7e1c90304fe25223f7c901052a09fc14b8959128606ac3f74fc18a96242a7decfbd0a8d3efe08881869f7b168c4c945478a8e351a7ddc9ff10c60bf44aa4fb188520f242ce800d00823e943a986de9a2b146428a86690ce2198433680b31a2a3ec47c04fb98ce619c40cc85c091870acc15a83751f0d034e46189ff0b36034a7bfc7ef05322562777c5130cd23dfc77783489f6f0444436409181223ed60e480e69f6736ac07780b50b39151e2a389929a2b02cc7d280ef1e860cc40de8f108a8f151c68a42698cd2198410082691f63102c3214faf83c636a268ac66d0cc2180c5bbc545132926161f48b3c92eb0a643ff426984ca19a433886610cda0dfc1c38163032e345413448c39cfa1ffa069c39906961ffc437896b130a034c094850706f60ddc4618b7712e93e8e4a182850fdd034e069899c9f3f102c6d54f99816a1114077473783321cda7c3c01101413c4e7d280b301ce0c7c0de81df1e260b9a7c1c4f90c853e061bf83870126065c7218d69063d3dd60888aff87d22bfa6ebc5170a2a19cc334837f070e058c0cb87410126090468acf930691248e491828505061fd2491c94905321fb22a3c547020d243e04e83868a8f3e042a348fd820611b22a3c5131b9e07bc002802711fa0e942a38211121e248a2a3cd151b9e07bc01388fd03563e1c14b85470ffd345628981ef000a009c47e83150426243c4844b7782220312491c5150a26167447f82850fb202d4073490f843e375a47ec8fd052a242247ec903043e2dda083c8fd1246243c47e8923020e3452695c20105c93456330866d0c0634541d68cf3073625fc4ac830910cd30d608b88bc953b0a5c3e440918a2a144c3398f9701ce1d04059859c811b175c2fc4001812200040464a4f82de1372526c28d051224b24c0c9810fea0a543ec4981852e0a644814107820e243e12a8d1491770f8c67f41078cd219843228d151f06041c4cb46a183be02740734107820e08ac5ba801b0b4e34cc68a82170cc218ac6a186a1076237e40f1840b17a2032452746a196ea1a8414182991f323e8a350c5150a2625641b8840b17a2032404887f50d421114374859d04b60a6a083c10704ae09546e78bb8820f3a2445d81071a2a243c14a8f9e9177198468a890f1eea29340f780270a4f30d410c8b74820f145c293897d1302240c2d382970fea34543158d431a66309c20583fd00422f446958ef502ee1a9445d872103be13ec27a8107153a11ac69c4fad8622219a7d5c5d70b5617e47d4c76b0eb53e96059826a9f330d941b587ef1f32027445c4fa392860d944a94a4f8f920dc43f749239a8e23f647e8923149e19b433086030b460eb47d18fa51f4f3e9c1818301115d3e9e4ff830f11093e9652589ed061222627d1c25519b53e7e4af836513353e6e140894e949f168c33083ad12fa19b430189991f06168c4af830319b523f67cf89230cda198430186690c8a0eb468b88fd051e3e6c1b78545149d3e861478279137524be49f828f125d3e7e491866d0cc2180c3348645075a345c7c18f9b1f3e0d942a2899c9f3f15144bf4f9d84ca16727cdc54513fd25de7cd8365069a25da7cdc96d06b22602001c06900053e660d580b312b2039c1b581df11713e5e0dd81c501cd3e561698f9382020ad27c7c1df03413dee1e98bb2921f1984487890106ca0dc44818df911612ef601c83c8949b145c28a86691efe3dec1a382d1020a0ad2491c9231f1e293412a8bbc949b3e044914a0387d22ba247ec8fd06de0da41b988d71bf227b247eca0306da0d8447e8df914993e462cd8f589f1f248c5de8f810b463e0e33486610c8a3e0a7c6c4450b393e262148f589f0308ac1f48b76977b08ac1f48b4e9247248c6e78bbd17a709541298bd2977b345c12b8bbc9eff14542898f809247248c7bf4f878a8a24327bfcf7f0436087c3c38b089eff242c2d183e90f0e2dda744c02d03dd248e6e78f870a2a144c33486610f0e1914491821f16ee168c7448f7f1ef5248e330890b121e3e244588df912060a0c49188ff01663e2e0ef80e69f130dc44804f879f0e168c485821f0f0e2d3a7c3c909043e1e1c5a64f85852625f27c1c99b1d12257c1b2837112fa358c4604e89933625cc74483531bf225f27c0c265042200341204f7f9dde3df600281ee9ef719a41a1834504ca3de603d82409eef099411f4f75876237e4744829703c61f243f9835f10013d2633486610c893a264608e891335000e0f580029dab12e476a422f817608ba212c55f084911462398450953b008454e4d53807e354a707c1d91c1d1cc62738730896312c47a4460b8726182a7b9c01f07753b261c78ec89c4f13ec7134e0789f2) (ReplayFast.packedGroup 6 0xc4444c4b0390b60c3c496421984322cec10d8b028433087c10c8c30925f24bc143828b14952c364c2824b189e0fa45864985930a33c20bfcf9902fd3eee3828f429c4b076c71249d193a209dc42147ef80e21fba7d5cf4306ea018a3afcd8900461fbc6c486730ce2008c1d1875e9f3f05840b58384949b00d42554a4394860a4413c828b0fb51d165268745051e0a443ef4f9984561e1a7c6c4f30c853e067cc828f04f20a2c4884f7582de0d226bec04304212dd62eb8d7d1c1d07fe34081db03fd1a5e08b84bf183d107e45484bf14c105765b6811587d234fa087cc2904ae2e1207ac1c5021e09aa035cb5b07a62dd2024c679014e141c0ec85f50ede1d9c35a872303723a7c363814b029e107c07a806b0c1e044408a804902ba1a5a6c6c16f02ca0e12521ca430fce09cc4064a4384ee0a2448b49a78f8609dc43c47c9903209dc4d3478d808212741e5477f86660ada382c70503921dfa382c6730ce219b40e7870505cd1cc64f6870b851a20620bfc17f020e006428a85131b1a08940f6870b0f1a290c1d283191f1a024406d8fb90a32145433986711f4a3e047a180731f3e0ddc19b81cf0f9212344fe88f714c21cc453c4a438f1a041c00c817f1b1a089438585150a26290c7c64d1586923aba521cd8d044a1c2c174834b0cd219843368f8114860e1c18b86010c8627f42568b8909be102c04881d11f56095c6a388f71eea22a23c6c107003205fc6c682250e1634541d2878c9a2b041c00c817f1b1a089438581ed1a2a3ece522827513913ec64f68275134d3456075808305d20d2c33486610cda02cc68a8f8101de0c5c300838703a212b432184df1f5722a44fe8a4511ee285c088818702521afc35987348e171c2c225859b150b20ec13b89c88ea72a14415827510191c2e2898eef074a20ec13b89c91e961b3e367870b0ea53bbe41d828d14893636289866d03de373c0028d8d01223e5c0de81bf03c6077c18d837d1dde0b9c198826b1f3324e41438273137136367cc87e704e636344064f9984ee0a246c689169c370f247a54a4d949a1d143f34c1589da114c2434bef8ed617d23a9c59b0ce619c41e68db3001a1d4a4a8cf99182905fe083801912a207b4112817f17de0e9470d878d0a2a144c7c6878d0122036c7dc85190a2a144c33986711f4a3e7c7a183370472073c3e48d6b0d9e1234784cd55096312c47848a629aab355469f4e1b8a2609e4148880b0b36112c7a583c50e161b3a698cd2f0b4634c2367c59b0d9d1c2e2cd86730ce212747ac800d01761c2a5f7c17f020e00644a8827905220a3c41289b7148707b4112866d1fa12096403882d0b3615145f7882f105a1ef42608825087615143348661089634bc70384ce82ff041c00c895103da089414782e906320c5c44b810700320a3c1488279105226dc33686610c0212b41a585190ce619a433880b31f4a3e041c3837d0c860cdc11c8e07098e35ac0e781d113d622542798a0911ca28e452181291c3605fa7ccc5a90b4e309260acc150b46304a7c0c1df013a02424a8c28b04f20a4414789509e27045c164495183de00146e7851312a20e9404887db1b1b166c1e48c6b88963d2a5f7c56b1a8d25460f78009000a373c28b85130cd2198433687df122202442cd81bd03be0f2419283870c02190c70384f3098e11ac25548ff8cf217d2055c005015522de09782b6819303244b582eb12fd1fde18489008fe312e44c747ef831e02822d2c5a504fe0a5c3f6473780521cda3e4c4cd013635aa3c6c5150a263eca3a9c0410e171b7c3a9826a8d9f3d641e2800d01763d5c36f833704d516963ec828511fd151e2148043079107fe0fe870b073d04f617b8864827719fc7d5410f866e01ec36f40d3866e090a00cc9931f7a151c330866d0032180c0698da91f5e06f40f0813b132a04f408787b5050a218467982f11a56219209ec5a70cda3e8c2cd813d1a563eea09ec44b19c504ee0f78dcf0d9e00b401387ef16ea3f143ec87b50f920c1c0888bfe81a700647de80d30276218c679830310cd04ee4ae810f861233ca069c66d0cc2180c4ca40c985e20c0c4b140198a8e3ef40838d8d045622dc00c80c916e903363398671056a0acc1998101039d03264358d8d04560c640f68225074a024428a85131f32167405980c91f72050461340c98a321454339867101663e947a18073066e34fc0e78d6b099900666c6822b16ea21ac17483a51b1a0c6418980d303da085c2d2895d003204f41a589510ece1da437a86f1059204ec0888bd101921fc43e4810f1ed1006628b873711860064066813d898234fa066c5151e66169425680cd050a1fc43a3825d18d5033602887ec803303342c1825b0b360f9c00c8d3e819b033409e81d30fe22fbc3e4810f854a0dd43f94019873216942d384ad12a21dbc35a872300a21e343f8829b0fee04a43a386e7029600bc3658019021e07fc05485350841254625685f90bae01443f848b7820e3ef46c6822b16ea041c2a38fbd1b1a07b411582250cda25442f78fc7116e219c1418fd110c122de7e381070a8e3ef46c68225045607b44a885ef1f620ba42d2834b0cda25ec14181db073e1c4c36088b71e26253245bc34b0a32145428986690ce219840418d150b3a02d47c0864309be067c7df88b69fa713ec2464fb18cda3dfc4ac82831fa2)) (q (ReplayFast.packedGroup 6 0x9ec3f64fd19db21f643ed82750fbd3b6676c8289052609f44a44ed99db20a3413b891093ef00644fb8fd1051209cc2c8880a98c30fa46304fd5826e0b9a7e8c01913ee1f942c88277122927de00c8591116b22d448449418af6006245ac7fb04fa25323eac7d51169210e4a08289108523be4fb88ef11ad27de088811313ed23be08b88ee986b3f4461a88b89fa30444089895a9f8f265417e89669f8b175c1c686610b06358c6e18a3114f23f0e15286110cf2196e32d8f688eef19842c18d631b86208c41f86111d3e1dda2f9c5d70cfe0d2c0ac861310460ddc41f84e50be60602309c38d0c252a165428992920b09e4148880291830c5430147d591820a243ea47e18fc20a444824fbf8cf21ac435a87550ede3eee31686550be91b3e04886ce8e8b1d143824bc58faa09dc4674ae195c20fa45e24fb98b563ea42fd4fb38cc219b418c8602901f09e4148880e9f5709e414888049f4f3e9c148828512993e9e40582790ff538460ef8e109f373e6c44c4183830610827cdc28d0f853e462608a76943b0c3c17a8a1c9f0b29545348f77825636cc6cdcd9b029d3cb6098846a8277282417e813a9b6713040958db29e3b070c1734df382523da26ebcdb70e6936ce1de8d7f8baa124a354c1d30d52052a491c1b708411d1e2a284c10e8d1ff63a989230ffa3e6c4be4187830e3e047e1897d04f6253a6bdc36d11cd006629780189ab3219c430c861050621b243acd5904f20a3c43a4d59913209d443c4d2781f604e209dca470276282268ac43b146d33be04d8d6898a3076c08883631e5a05325dfc5d7025235fa5d7cd7b029d255618082f512a92e3e3158cee9607133c22984cc95ff25ec574c28312992a760b7816708d526060a78d7b0be9242e09b82e492032b645c783dd17211d1e33f87468fe32ba41f48bce8eff24045e740498bae04a4024477d875a36a40f083848a6b2dcc1ea8d26806314d401846bf8fe226520d6c1050efd061e7c08fc31215051e0888146830b06140d681868be719ec35f86c10ed61df431786330caa17ca0a8c5fb0ede1ad40a6c151035e0532480c3d3177d22c60d981808e0b1c1448f47c795fe30923bbc7770c591be637c8f688be7168c2f9474592be0a2440c470592020a443ee45a58b4a0a2c54e45a58f8e0a4445842699486169448587fd04fa253a0bfc7451302242c7c287fc820f37cc6d9826a819b0f2405d826a812335f40218f908033041c00c817f012209a438280cc8f77137428047058cc236a40de8faf0cda089c30182e50e0a24bc3afc7bb05222092382c6611f5e1d7a066c269012205fc00c8107019a19843368027044e180c49788871ab203d438249d99f66230e1478279136d22de26784cd08fe12aa382c5190a2e19b438b82e50e0a22dc170473191861cc47d38bae91870a3c148841f10360bc440940cd84d202440bf80cd020d20461478291104d107e14782911059033601185190a2a144c113875f00ae038406c80df083e1674066818f00e20df4218c1671abd033628c85130ce619c40e780cd026e35a41e580750861033628a8f330a2e19a43308dd7019a345220fc0d901be008c7dc80e10cda198430185190a2619cc338859b01ea3e9436781cf102201cc4438d5f1ad630c408188c3099a33b4244841e927f067c1c348c394b629bc1de8cdf07c23372408c5190a2a3eec73a42698f0e02460bf8019020e198413480911b523ebc0de88c3045a19843368603127e276440888250402269c3e48309139f273c13b884090230a4413c87bb0402203c40183090f6d1eee58188110f720bc43dd481185fa0c244084b03904227fc17787c4927f145428986730cda099478e8f76918702443308faf0cda180c461893f10760a2449c493f930a095c2d18bac9187230c581828910b624fc184891e96071f9c42083110f85230e148828b0fd21ecc18487dc8123230c11685150a2619cc330866d0c062c0c04881bd03be0df46288d5913b23c761988f1d048131461008265110e2762581c75304020994581873113b22ebc14682eb103d2ebe52582f1141527664ec8baf04923142581c28f0522206c409882d05e224be5d8825719e9230e330866d0c0624bc4618b031717261412b8b0d95ba0fa45d649d984ae092c5c548c3851e0a2c495426982fe006408382691b9e08b43308faf1b5207840dd85170a2a19a4336802b0c063eac39b89d908163d041c28349118608047d089a70f923f145868277061221027d0c29104f2202a4ecc6611b5207847d787370cda180c4ec8fa1134e1f247e2827710823efc3ea4fc5939e233c7dfc3091f7b04446014fa1852209e44a88e1b8f961edc088880293b319846d481e11f5e00ac050800d0a26166c70d4825904a27fc4ec82fd11092096412830905e2223a412ca1d05de22ba134c17f0032041c1348dce8ea71d4c147829104f2201a134c66d0cc2180c11685170a2a144c7d082690b3a20942228752904b1454289859d051e0a4413c8445104935666ac8fbf1f61356614782791ab13e8633686610c0608b428a8fa11f7a08047998fb1161a3efe7df82750606273a7dfc8990612292a7dec66d0cc2180c28a88871f7a3ccc5864fbd8cda1984301888704ca2c327d0c28f04f230c444382011ab33e8443a8309134530c66ac8ce50b46338a581cb03050e) (ReplayFast.packedGroup 6 0x21ac09486690cc219b41d881bb037a0124357814b095a35bc35f40498dea1a641668157054601226b7c455094d194e0dd83b08bf7265433085fb03c236a41748d631b86196c01885831326253443588b5132e25742c7838f06263b622fdc9950bf61adc4358987117e044c4ae83090242133c5fd45fb8d6e25744ca8d6f06260ba401886690ff6253443588bf12ce0764052838f022217ec09486530cf2052c4cb86af0dea1a647b4815302ae0a8c4b88377068935be01888b495ff15f42de465b90d600c432d8afe8ee30f2472446718ce619c40738099031e024c6b7465b8062196c3b88e8f1d65196e018865b15fd3f1e0ef8fce8cb726543b880310cb614742cf85210b3a078c7e38fcf816a027422280ec9dc3074c08881b48cb700c457f86611dc23f3c6b182b3132a19843b88d631b863ebc17480310b06196a7e7c9951f8f3b8433087711f5e22fc4ae811112ce175c09481d30cfe0ba455ace5f03691b2e2ab85808cb719fc4a6897112ce25744cb838f054a184409485d7156a196a2fdc987117e259c4ae85fb0d953b860188ee115fd3cee2b08f329e5f19a433084f90c8d22c6458814a9dc31dc401886610fe63ace484827f129939fe4ac8cbf8506250a434c4cf0d2d1fce1898fae8b27165c2c94795855a0b8a3b8c0311f4d1db614287f28e2f19b473f4031806216444c944918602124222cc4591ec51bf62cd866d1bba118c6af46b78d6e21bc25e898a8d6f130435b46cb8252175c0e980a88d6f12ec434412d825a3f32248c1db092102a608b81b480633f8c2ca85990b360064336803112f63fac79d86cb10d602a425b84bd131e39fc4c340a98d961a0c2cc85951fd61c5c4c780a90bb301640fb40a98256076c2cd89830152259c17a85d91f9a1cfc37e87150d6e32fc1cf8eb30e691c5e34187970b32166c33686e71cfe118c4b3812905ea1db402380591abe38941a5895d0246314445f8fcf0e2d1db64c381db01661a8445f811302961acc387839f06c62572365ce5f10d626542a285990d06166c2ca8feb0cda076c18787710e121b2c4c780470ed91dc618781db0d06259c09487950ede1d9c3b886b50dea1c5439a8f69073e3ace15f895c8e2f024c0b081a0815302cc10083170e2e02a273fc4c30769002e00581f68f2b15147f4470984021b2c09b8bbd05ce013472446e784020c5c485449182220d8c797444d8bb204a4334866d0d5e1bd439c82cd09220a8c22685d08d9702cc1008dcd03ee039c00381bd0dbe0ab4173442184020c5c11643ef85de25621dac455054f129c251813507910a6e1dc83b5094507467708eb281533734073408d9b9a03aa026c3b90b9e1492018cfe3042e16542cc859b0032160c3368e8510d6260c4b38feb0a0e10ec1c6812900623a3c74687fb03a206f40f08051014e3fbc45f804d131e12dc0c1404d895612a422a845f095a261c4c8811302b239fa018c86b12ce04a421d87950732096c72f89951f8e151433f8747011a1dbc3b386b50e121c8c37a8e0f1ed20a6c37386cb12ba00c4153842107de01340544ff59b9a06aa7f9c2b10ba13a161898e851fe3080438b4fef87923fb600281f69fd71e5c2924fe985ee02327f3c995096a263a7f2ce49077211546ee4fc18a8a3f027f1c01903e1211661a886310d204644224fe19ad612a22fdc4bf10d517de2fd864f0bed3f7e27c8f409fbb11546c143f187e21fea2c4c589100d3f6e2bd8ed29fb303040e74fd789e6136a32ac6550c5d3cb62548f2d09453f0e03b82409da711242de4dfd9a5e0f4c68c4cdd898229ca60ec1c30955060e09681828553307413982a8983b26dc14389148c1b0da41878388855309d44954183877a17640c141fb8c1a07ec154494199c60f4c66e4049868a25c200cc941003216f40248449003127de70c8dfc8d530d2c387839e80931aa402480190ff61644403c8290e5709d440546bd82ca13d426d44f789ee384a354c049003216441f8828d0b1309dc4db43f192f60a044a640498032307402441b784620a9462441b59da617d20c2c331047d0126024881700921f0400c89f7009206d43fd818500923f5c41e4185871e163c3308583061206146b18dc303c236a41898831103a208c41f85070252175c7e14185861217bc33681850626359c7ac87d30982044467684cd099e39242408c02830b0c241c7866910621f4c40e84c10a0e02b40e9836d022204a40a586af0d621bd439586990d7a3da42c4815302b2055c15183f11072208c1a284db06ee137c41f818504ae3efa0dac0190b22202c024c019183a0122067c0cf06da04440da81b70d511e6e4d582a51361012640382770032164443b801913ee201c13b858f0b2219842c189a50f3626f40288fd7014e272c2608309019e23346b18dc303c226c44e68da907160c4c02489aa819f07640428111019d3f5e7d989f6900f00644038c1d887215ec2de480790d6201c4fb895d183a3ecc4ca4c1d871e00642c786610b0630746b18dc303c236a41898fd186123f4260ec4c1061217bc02880a50032163c33486610b06260c45f8111029a1abc39584211fae265c7038121099e0f4c60e4fd7861204440a686b10de20dc41644fd1932e3b6633c898312e2259c2838611054a198e0948662900f00642c8894c8fdb3b647e887ed050e09cc40347ed8fea)))) (q (q (q (ReplayFast.packedGroup 6 0x166c018801914ee291414381db0d020c3c49c8f910cb602a4797825f0d51196e187868103b629545348f851b66011c39f86a10e2a23dc1b3839e8153164453b8a611f220c3c34081db0f5637742ca85990b3619b43848a170bae04a405489fc8bb304ec02485911dde00c22d5c00d01761b7a1dac4bf061202a2161c13b00921644018801914ee29e4522867906d20a34143830f03b620ec49c839f0e1e097e39d85910f5637742cd8a5514ee16542cc866d1f2236cc53487090cb6285a09dc2c302763f7c018828f0092291c51c84bf0276006426783b50a8a095c6e68bc68277006412f8031051e01243d38ddd148e19fc2cd8a37051624ac2ca85990b0619b42b484c10a8a10ec2d5875b0e7636cc520870902750b0e018828f0516012400c82c304be02cc49581df013a176407343b5948e133c2a28d3c858700c414780490032164436588e514920dcc2b583871a2d097e0188291051e20a4024c019009219841618fae809301242c888a9009200c414887c080931644024825f14ed0b0e6e68f990355097e024803105860ed405986611bf227fc0f08da905d2358c6e1828b0b0624ec3d68a7b14663a1433d86111432097c535822b0ce10ed6018829110790b0e330869703c60ec41a58faf05d201244ff8031051616642cd80190cda24ec3d688f91d0a377450c86b10d9e0ddc51982a5058612b41da8e708de336ac20681aa8d9f012434b80190f5a166c52b8031051624ec33081e3076216442cc8a7b0d960e142b586cf14d613341e28e71077a3482367ce850cc23ebc2cc8ff51bce1ddc37e46b1809200c4145893b1d0a286434b89ff11f2044433081e307620d2c7d782e90b2200640908a630d620ddc51982a5097a0b0a358ca7b0d9615ac614469780620a44024883c8587044409481d302961ac4067c6f10585012602480cf0b22166c52a85070be61fac50b45f38cc227f40f08da905d204a47e240cf809216444fe8591009223dc0e98f910b3629543d58019006219841848111019e3ebc2f98697142e0c842eb812902961abc37a8739059a07f46d982a503f229a45188fa51fea08e437e46978cc2078c1d885910b32166c3f989390d9e01547f28f848be716440248a61099e048434b40cf887a20ec0288085019d012633080491f5e17cc19080190f2d1dde11c8fa48be719847dd804980620a442cd86610be607846e18da905d201247428776809319fc018828b0b22166c2c187e10092130421d85450ad63ee22f9c7eb00620a442cd80190f1e20746ee82fd0be51fae00c8e8503e11dde3308df90696370c33f8831103a20fc28385d70ad61dda2f9c67f00620a4433085830cda20c440e88170fa6141c0e981110d7212b425f88371066115425381c3037a0ec42f988390fab13b46d347978cc23ebc1158ff48e8b0bf41878a0a8e2f00ac031470598b2093a278c6690cc21914207864688b313c422c465b8bae2fba2d2c00b1bb9113600c81f683071c141458744829f16943ea404990860a2c14887ea8063012432d8fe30b1a163c2c58031003219842c1866d1f661e5c4358983129a3fac4bd81db015a1c5c4ae86010c060f144c78301095a0c5c0958967089a060c0a784391e991e5e00c80490cb63f8c7d986610cda3b9c7b6860910d6131c2c6858f0b1622c43cb895512f53db64358fb305d20c5c3cbc97b12ba261c4b381db022e12f4094814b0d661c3c7228797132d3c4e7b681f69dcf00c40248fe31f660fc2458c66d1ace363c09b8f59009a12aa2a3c5370a8d196e32d89928d87045c35c462f8a3a14842ce438992f2252c14087f883f7044c0ed836b09ce0e2438787130d661b0445841558bae04a41c7867903a61bd434c86c703fa3da40aa81fa83030604361862e8d7304a42eb81b4809321ac4ca80490cb61ae43cb8992916b13bc6d3479788922bfa35fc4ff0afa3d0235cc6b90092196c00c899312f61a044cb895d0d7e259c2eb8e5f11691afe4cb897b12ba391438687550e1e1dac1b2879711160c3c3408f130d7e3b9a789c99712f62574722870f0de60d941878f13130d3de6156888a9db30d0c7bc83448d731ae44354ab58cd219847c146b98d72265237cc4490dc11afe2568fdd0d7d1ae6330804903c60ec47d782e90cb600c44c9894d0b1e0e3c4c18507015a3f444b38129156a370c1bb895d117e25c40e98157054a1be435c4ab5929a0e3c3308faf05d2163c4cb867912ce175c094858312ba3b646b188bf03a6044455a4ff9839203ba7fbc7f303e11b8604e84fb01d603b47b886e10346009474a4fef839203b27c1c57d1f053fa63308fba9fa319840248fbb8fe63f8a773cfbb0ad23b4a6b7c44901d50126018804907e122d61878ee71c89012602489948bf70d5c06240498bf600c43fd886b116a01244ae86611b52078445f83ad069606f432d89930b1e260c28380190f2e222c0ec866d061204447e889670252175c062897106ee265c33c8ed5036a263c2568d6e9fa3196c4c9858f1306141c00c8797111616342c5866d1ace0b8c02682ad12e203140958771131d0126018894d071e196c4c9858f10d619842c1831312ba01246e18d631fa1012618989670bae21ac094895d05d2196c4c9858f1306141c00c8797111600c44a680a5071e076445f811100920d2c062897106ee265c33c8ab48093) (ReplayFast.packedGroup 6 0x212c08c8882815b06ec73040a982ea00c40a58275015229140ba80a9015a29da0bac1750062052c139812d127508c624380ff023d06e602684888027004c70e888a836f12f45314175815a00c402482a9025b04b42248174836b0fa45714175825a00640fb8dcd00b203aa0a9c4550999052e05480491392052c05681530afa3b4c09641538092054c4e54155837a3fba0a9c153025a11242c6858f009219b44db88cd137a1e740ed830f03be027437080ed01d613042678bbd0392011c7bb84a91389054e02481d3006226dc4e6830f06ce183438786f3134a0444164412d82a604b401882770f81054e024812d10ed052e02489ca825b0124018812d02960a342c4414b806201240968806827700341e4412d809202b44e580ad006209dc41e40c58222074c33c86b8815b00c433080c504e605546e181b50b1e06dc7d78dc105d20d2c1bb80ad11aa27cc48e89e303a61fcc118815713ae13040948ec90e0e0cbc3268174815b01240aa81b71b820ddc09d834b0cc23ebc17481b50b1e370c0628031003219a43368fe9098202b446d879311d6237c2eb82a5111637cc37d86f70e7a1c04096850511e623d4231845f1fe502b62608111015a08c40888ab5037102b60e9858f071e28143d28a270252222c28380ad0982052c35786f50d3207f40a9815904ba28b445a81b98242133c5ed41b7836a163c2c581550062031413b80491062141c05688171b8600c413b87d303a609cc3f2838f061204441b681b706ee04ec411823102ae09a4189881d02520a940dc8707065509a600c8e3717ad06de6e187d306da04441c786690cc20eb41d88313037620740db813b104608c41528bd90da6311a0dbc81d02520c240e983471bc6090403f82a31b3e13746f988390df605640dc41b582aa370c01880c504e602a40248661150a3ebc6e082e906960ddc49c88f713fa28c43f9823102ae285c1528df30e060caa0bac5d71d921dbc2fa4155897e012406281b51b7619847d782e903c6163c1c780310032160c7f481551ac605d44f98a0113c6275c28386790c22175c26086c90ed623fa0bac049027600c426084590df2004c29187a30f4a0ae40db415585d2163c2c5838f0cd20e140aa88fb14021ebc52c8a1b0982074c088888b0a0e02b4094814b0d5e1bd439c86991be636cc0a98159054629b453a834908be399426e4155864e0d2c174858f071e160c33c826911aa27cc3cf87a113ae13040e98507015a222c2eb81290b861ae42fa876f0ece1da476481550eaa05d42b6863284d319e41a582e90b1e160c13488db0f2623ac2eb888b0a0e3bac2fa876f0ece1cf437a86c71b6637cc30788f3054623d422f8f5c84d319a40e98111030209a41dc83b7149e1ea2134c6790222074c44582690bb21ae41c58cdc8bb30e2c50a41818c1e13940ac818084d319e408881d3024217644348a10836b00c413b82730fca163c418850700321e3c445883f0cf200c43308583102e0c241b78269103a175c0da8d6310460a9474f82c58dde0b120dac817061219e43e981d30369176626086b884d3198418982690ef912fe01880c504e602a40248661150a24e40f18faf0fe60ba450b89fd097e17cc2838fcf14a912fe0548a790cf223dc0e981111f221ae222cc0310032133c63382491b9a2f2a1c5c16f0fa90b362768e9684d319843368313055a033e6d481bd05c503161348dc301520124018801913921e7446689a50b16163c2c6852506120db408889bd0a0e03144d58129059a202c6e083770f363da406786f6859b370c46689a5022200c41b686690cc202142fd89b106ee0ec40dd8de3068e0abc1208073000e047c5be40c5809202a44e4858f04d2269401880190b1a162c330866d018a3fdc40540c5937a141c6e188cd02220db41848289122a0c4c6b38da9075a06f41bb82e313620134062812b0ee22712161c2fd133d09a602480a904d20b0c4e4858f0cc23ebc1748583139a23344de89a50cf2358c28389b10716184416689ab0f36198a166cfe904d10b0e33082691f5e02a402489c90586074c174804905990b0e2c681d302e619840f183b11f5e0ba400c866d0fe60e143ce89cd134a222c33c8111055a3b544e28449026e27dc17342698152012413482e906120bf433083ad1b5207840de803100321f244cf866d05c61e647bc838484d302a402480190cd219842c182c304d212fc4e4858f0f3a273446689bd1356222c33c8d631bf2141c2eb8459136226941a58613138d12fe13481d3059b27344d589a50cf206d62eb8129022213040da42698062198425f8269059a07846d483130bb10b3601880190cc219b43c882cd11160c4c6d483ad037a1e541c244bf806200640e989c90b16163c2c6880b139a269414486790222245476a831311622712161c049058626fc25f880b139a26ac4d281d90cf21b0a161c0490062198416185d9062636a40f088cc8bb32454144880a859b1f2c14488b284d3233c13481e1062636a2161c04902e626fc08981211fc60c4c60142879f5217da12fc24b172102a6024803104f202a44e5413b8ac208fa054c0490062230c26086611f4e3ebc174867f006209e414589150fe626ac4d285d7025217d43b386f5059a1e6c6b18ee1119901262c880a9115202a40248031051e225a054c5d901660b0c09d80490b22)) (q (ReplayFast.packedGroup 6 0x1ee250ec5e7095127de19c8a2e939b16446bb89cd04d9172e2e585c70ce927962f186750b9612aa4e6c0b70485272630d8348938f046c08e8df0938b17742ed8524938307744e047259dea1c941f949c19d2603524dbc2990f3d26c609584b91afd26ae3468fae935307645c9492d9b6e1e7a32cc6850c8516ce32c85b2922f077c7c789118c82068a3f3c4a100820f2a3d4c30118a11dde28d85210eed0a9e2898517054e3cb43bbc46b001e0f2225ac7a916520fa465c4281896a245c3f3828112591cf63bb873c8f530f943d447df8ab60fea3edc3c50c1e1c1e29d86748e071c1c38144b5896a0a6414187da896b244414287de84d312d413449a59cda09c42cd860e933f11cc69c491f802a37c401b82708f47151448f42878a8a0a1c39d476194de0ef452d475b86b20d9450f473b8cfe1e8a134c5850cfe15142d9875b0ec21cec13448119a0a0fa45a247239efe257a134c72304d11fe63fc881105320a344c447f98ff2209a420c841051a26624aac955133e256c1a6896e933f0d841a789e092ab25e46ad89e88ff320d414787f8902325e44088a3a928325fc20f8a4a911f223c65d470b8e1627b414888128e170a3c38549378a3a09ca425c84b1981248e289851b0b011bb64bb89570dda258248ac9370a8a24d2489ccb308ea2fa2485c5590b01240e334865d0b7523ce27c864891c3353464848dd8d1616fa46bcf53037e35da3cac17902fa2f8a2ecc7950bb123365388a7909ca23da463ccbd07a63282461c3e519c51e3e4a0878f079e337a45dc1011aa520fe2b0883e824b066c09246b98cfe1ae2373c5e10dcd22ce17e8df288c7178c23144f78c3213da458c5eb1215227e29f8d7c84170de4105453980722932048c5390121227625584cc8be332ec2f88cc4911f11ec5f646d580723d62111c6d5044521f61e883e507be346a43cc47b08e2306243bcdb7073921a6334866d0956070c26c48679a7211d4613484f8a5e07ca425c47d17d9212613d82951381211e18688aa908702cc07345b18b621e7a41fc5391f3920f658e8c87043a30aa41dc90310a20c3c486483999c22ce41f58cea8f3712340db459d8a6e10a42ce435b8f360d6a41bc4090c8d196e331865a906316c4706482d990e0fa458e482387aa34a23b1c54b0a92299a2d8c7630b6101b60368eca904311cc5b3481d922624a41418934903311d4674480b960211d45b341258052120c09248099c921332403c803100b2c941f48cac90070f841f18b2a8fd7170c05680ef0e8209ca3f2c7e516560f4c59047e587d23a1a3f0cb3707d2338a3eac859098224ea3e5c3e315f91ebe3d78b1707c22c4a3d7c3e318c11eb63d68b4b07c22d0a3d6c3e911751dc62e787708c5f1114317435b86b623923d5cc7b07aa2c723d0c7a107ca0f4465147a987ce2caa3d3c7a707c20f3c65147a7993a0f4c65647a59876094464c4797849a3524621456d8f2e15b20e8c1d110cd0d6e510835b12f504f60e8813d10dd1e3e1f089408d9f1e3c18786ce8f4715142d947a1993e0f4c65c44bb9a2a29120dbc1b7114212ec455479f8d060b3a2d8c6830b611e7650b82f511511e6e3cd88df069e22fa3cdc36706a225c23ccc09519dd1e5e0ed81d710951e563ca835306d6237a3caca3506a223ea3c9c4cf08ae13323c7c8dd05ea213a2fbcdc714ed0cb6256878e83673da40d9832c89df13bc32145119c8a14442fb47918982383a38ac77b1c91057e0958baf02bd1c2638a87088e03225c38087c08f1f0a6c739418186e2060232ac65511fd1df614289be8eef2a2c51d828113811cf641388350506202238ac73d05321c523b8c10908d51cf639e8a0a8ed309cc255476780460172384c81b0e12207a39fc73f1d8e0c3c17e881a8e7f20b43e282f510411cf614289a88e2b0a044d6470985062012381c70310051c1e7568299050a268a381c8190506204a380c28110ed1bf637e8ee30f7a0a0c3db46fd91321f0c1408878836f13040db46f981fe121a37bcda9037a0b92377c1a7090a0682367c84905ee211a364c43b113d10c627d8f5e82d705ac218439f8d060e7a363c22b044e0b922ecc8e514420d7c524438f850626fa197c38f0bb212e419746c39a02168c67f438b871627aa2d3c5a70b52168c5b245a796c6169c5b9445988b227b4511835711cd1ae63408a448d63223c17b88988d53287475b469988ae129a34bcd310b52169c69e4671948a07fc50b466387ca0f9c5a5465b9a120fa45a3464d895217d21eecb5316c234bc1ee8d188a0b1414472463396c20fa469746138d5a39ca307c537078918360de8fb48a47144c29145fb801a00141038d69008917d67398d54857f0afc66445f390fa21241b8889c8bb322a444b828310ed0a6e14d8fe08b8706f47fc456d912e074c472432f865e271225fc0fd097d141628288f68a4714542ce45058506233225fc4bf1d291176334866d0a46174422e8014897f148c15a445f86c60d34463445988b2235c1a889e488b30d8c1a688e08773350c1e98d24876f0f54691438f94ee291c14189ca871727f414189a4865f29a41418a40865701c403781ce85932f2c1248c668553001400380c084e700f41e442698baa0ef4491849282eb1584120412d80f6073a054cfed0429012609680310152012443b8279115104b60968fe28297) (ReplayFast.packedGroup 6 0x1c1e0ec80510f121cea29bc5370e0d002e0058b7c988f002c6234c3b801630ea445c00b11150886005822082d3002c0b44ab580162ad248fc00b123d271e00589c69c43002c7264e1d8016392a4e2c00b138938660058e228f33002c3cc416b801605aa705c00b1c9d17ee00585fa8b27002c2c946e180161b826ffc00b1d29376e0058dda9b4b002c6d24dfd801639426fac00b1cc536e60058df48ee7002c3b94daf801636e26d6c00b1b5d35ae0058dac9ad3002c6b44d5f801635aa4e7c00b1abd005600580148a4b002c292480f901e273a6fcc6690b7d06e628b81b892233aa448844ef8c3213ba6f0c1671bc11a662618698972f16445cb4df38c323f5a4dbc1dd136d07d611381f49be3176c79f4745801637c2338c7450ce106e628e81b88d9f12dc7bb455587321b3a062c2f1018907a60f485548f230bf43c841ff85ea07fa083cd81020d15be296856e8c6302d439445ad8b5a18c24e0c6611ca519ee0df8da88b6327241be40a7814e2702170c5850b610b7e17082df0cbe2b8a316c67b0ad618b2329c3410376194c1a14def863201826f0c2ab0691361e24a8e6c910b22142b58888980b3b5c0708d87006a00cc3bc4bb58cda198430048798bba150223ac87908e92d461ee83e707be0f445a84b67966217145b3492989c6139c53a47098e1237ba140cbb519fa05e4602427b84f60a0241ac1370bd622dc3564827906a24a441387e29bbb04fc0a18b288e971a0c3a54dc787aa0f4c5a5492d83b624b439a46ef83be1bba59acb3507a62cea66fc3d507d2337a6ddc40b034136de21b844a9b671a2c3014da78bc21b1a6cdc6690c8d31761f48c5c9aff077c6ff4d7d8bc20b926adc6670c8d28ce33f854514652dbe33684aa96ab2d541e98b6e89fb13f42454d538d123eba6a5c4f908213526182831113fd35060598b969a3f058c1a045718a56168c2b843cf9bfa0f3c1f08d1e9a7b13ec2434d398d1a0eb223acc1f08ea34d2698c6670c8934b620680ee9a430dd46904d2985b2084a693c1e11d1934960f08e8086f707841bd8de08ca719741d845198d120ddc3298de2801714640054d059a0a11cc6874d23838606f40d2464b817e192a690cd511bf1222e289851d1115346e3478e390dae36a268cc443144534567ad81a29a1313e42454d0198de3d6413846358c7618d433a4cef8982220a674c445144533762e5846a8677363419d8dca996712542454ca38a7617ac75e4ca1889238ba64ec9710366259a60bcc1708ea34b2223c0b5088e03b263dc6850c05319e29d85df1d7909162b28339048931862ab85590ce931661958fd8979716445e54c5189f6104a3ebc3670fad209e14a8826988f3774292855d04dd2136477884d02322212622c65d0ba130ee72581df039e03b40498d6892eb1a1430449418aae157470446d793ee0e9c33a45718ae21b5c07846998bbe1a6249ac66d0cc21822420c1bf04dd107e4a08841083e25d241ac835187624d2621cd0d08f6302261dc293147524a614b829912511b0e6a686c298571a247764bef985211ec6a04be9848208f45ecc56506891bf66ea801f1cd5184630886fc909313e4246427f909226d413f8a3a96fb1a2c55a49b984e235dc406c0190d951cbe2ae8b7c84fb0724138427b8e5e203413e827b10552036406829313712f2e34385be975f197c33685be96fb3c9c11f807704e126c625c812b1b3626c23ecc0b304e11e5e2ae8f428ecb15f43acc6871bf516b63ac85ac8dd30d2c12787650f2d1b6601885ba8d9b1b343ec80550f691b36029805110a11a562f58fd48a53331c5d2825118890a7e2118f60853b1b64374829e83cf086c2d182570a6614a45be825d0db21b3434a86e903ce153417b829c9737108c5114b97840209c2068ce0b01a12e4e0948edb11651c5638a8d8e96fb097411a4911872607040e3839106fa24441bf44538a1638fa166c45305992dd6237812110952dce09b85eb1b1e0b9c1008324836303ec09140d78d5222ba068c0d10362035a2d9c67f0e1e1c443b5875d0b6617e223cc47917d92d9634783ac96c3288c3564b539b9e06aa5a3cb2f07d23312353c51303e106ce1ac81b2825b08f403b812c81ab02942c382610d4e035240cc81918052d1633382e28fbf349c0e740899cd202220e8c4130fbe106209ec13d03a12d0e296852b1a8d2cde356889f11610b1e1818365058d25162f082e29117222c2dd4943872a0e5c4a182a512892c964b482f510d92c864a48947069a250a08fc011000e047a589c3930382071c1c88f0106fe0df47548910827b0e6409e479581f63daa384c79516f205ec5cb46ff8916131a308c2ef0e110b161f48ad083670bc4152861103660b1237ac68f0b7506ce37a86ff03650526028814895c706f46d44ab5911616fa0b6c4f3173505a60b681689517078c1d5416f82de18941a24a858f3a29122cbc597077e10d20b4c16900290fd61fa872894670bf45194a7182de3882529c58f0e51141e05a84348a07141c2818a5294df00ac0504a6d804a38ca02fc02700bd299e34585df0c01120e2418de894b70cac06f8766949f01bc03a8728949b1a241d6423384a60ca412e823283eb07d42898e18946b0e542f08674946713045ba4a2f8b222372511c043144528b62ef8602944f352c10a4a238a7e0f2250fc05500a6))) (q (q (ReplayFast.packedGroup 6 0x373400c8b3d0a263aa412a89850b7a110c67c8033045a288c29a4cf9844a08ac67c498584aa373400c8b3d130a00ce1138032930b2cf46e680191ece00ac0508dfd13de3aa41168201113226126fecdcd0032144c7548225045631bc67cc27104e614d259ecdcd00323d9c1cb85150a2600ac3ec8e090166089c1018f43002a059c59e87ad1b8e196c071878d039d12460948490967b00ac6e680191ece1f641018015044a080411382551b9a145400c8e091e86059c54580b31ece0e5c754802b0a6a26946af81cf01c6077c7d484050c922cf430386991b0e04841b38cf51bfa230259ec88719f22cf27dac49b0bd933e61f18ce4976733e412b8bb29f3b2b741ea8ba89a1707040e680ee976f03bc0e687ea958b2a543a9870516fa105c6ca800d006a00e40ba8e9d0b76197c45b4a95952a095c68983e51a152a565dc83e5176d292e3828a9504ae2b14689851f14952a5654a851f1ef53e3645884cc99671c145be84149723070c0b5812c8a3f0f1c5de849d0a3e073a467c9cf1bfe020213ac275119d2b6656c83e9172131765dc824918ad2d667c68fb307d23e7258bc40b099a32cc2674b1587d22c5229ac53507d20f4c5ac4b11962e31745884b1787a60f5458b4f7b9ef62ee240acfb304ae20527d9c3e91a2522763c9889c9e9b27143014841875635ec4204dc79b8e3d32683c48b1a0e1fe20dac1b5178d3ea639487d69f3b092c62b4f9b8a2a14847404f8d969a092c5874adf969a095c56f4e4b9c96378a417c28d105d01c603880a09f0b0284008832b093a04e27c1cb0f04922b7a7bfc73b1d393de644c8e9d110d3dde7b6878904de35ec27f8f6f9e0206a27b6c1c5037e3c040d04d7b8a5e3c92694c513042514f629e8d2893db1a1c3c485ba905f0a446bd89ec8d531aa44174f6b9e5e160244cca850f7a0a3c148881b05de204a3dec7bd051e3e6a3dec7bd052222627b4c1f9041e37d416e8c610a491f3618483010f993d760fc820f039e35a45134f5b8d0a19127aac0191b992cf62de85a701ae2cf26fec39b1129247e007891e9b4b130c73648f1838a06fc0d248e38cce197430147d794463d2a1b3c8e306d20d9c47846a986d21f5a04cc0b3072e02640b1820b1bca37f401d8d5f0d51238e51f837311c500fe039803f1cf520be3e78373105d1e2633686610c0601222b3c0730ace2e343c483fa906f26e413886610cd220da3bcc0391446340201fc0730ef2064401f8da49ea304e40e741ff83fe207a7a6ccf707d22cfa797c9c5159139fe07e81a49c970b547734cbf893a0f1a525c3d319f127760f180ec93772b7c40ac3e917711f4601c87668f9b26ec13c8a4a8f7f03f400a400b889215ec00547b18c56326a08cc7bf0f9a1ee408c87b08f9b044c08b87cc8f7f1efc40a81110fa108de11b8ece9113077c0b181a290c300c43ec888906022182444ccbf12bd221673f895e90e3362405042c393fe0b0c43845ad8b5a229c72582fd13b916b62d6888185fa275a2d6c871110a222444082790b0e16b2677ccef13fd3cb603e81ce9e1f05a426c49ed851a0a444f64ef383820734076403384e200cc3b346b19136221a354c1010271035e35486b101ad3bb604a89ce9dd7025400a4ee3802208821dec3bd193d29667718a589dcf37d415a4ee3887629e2475c43b11d53b864f9843b13f93b6e2b183fa9daf1dec3288db4870319d4321839307011b563d386d5100d0d0e7b783429d970c4c1164ec983be3792763c3191b663ecc2ee85db1c9e3a7275bc3310ef53ab62dc8154807700fc01d81ce9d3f06240e74c19804a1702460cc2308e63062219c58f08861ca42198fc285af0e4416c82d70dae01ec0e741d78bc223020a3c1d70602051a74ac0e31b4912960e78e1d0b810b1616284a49c670b147194537858a14da711c2c51c4530161628c0498b30b1462c4c61858a318266ec2c519b918d616286348daf0b1436b4d1b858a346a61dc2c518751f7e16287de83630b140d8412d858a04b252dc2c514b51e56162879493cb0b144f2432b858a0caa2e5c2c50b951f6e16287da944f0b145134a35858a28d2721c2c51ea1182e162860a9c7b0b147794df5858a38f26bcc2c51af137961628e429b4b0b146d24103858a040a6d7c2c51be91e2e162878a8ef30b143bc4ad1858a3792564c2c51b5d188e16286228b830b142e040fb858a03ea33ac2c50ce9073e16281ce8dc3077c37048fd858a172c47e450d858a38cc1e4450b8aba08fc5be8650858b2b44286850b058a3bfc1e98ac89cab39547994e939e1e07da743cf991e9508d612e85a304691d260028748842300141084e81856a00240fb4a91813a1ff2504c2ef14110b161628a909ce327d4734c11111d9399649488f489c7138427188fb0afa23da731c3191c29398628a81f69ca70c044354e51850620c222fc28308bd185623586150c8d144618485109c9f15d42bd85249c9b15dc2bf89c48d03076c3408bbe894b0e4434785ca853b0a7409884a49c97235427289fa9c7f18647c645e38d2a0c7a27ac4f502ca178a719c0411ea9388e6fa81a29baf077c04e84fb1abb38740d14b7d80fe159c12045e383be3572251c0bd00290a7625186ad0bc60ad211ac249053a08d23c4ce97080a29c238ac715144622c239dc66d0cc2180a259c117060212cc0958dd70739) (ReplayFast.packedGroup 6 0x7b4075845b045a07e4102820104ca149479788871406000c1be83370e62225445a84f288b702cc378822504e219b402485a51be217447a0847f01661aa4680890083ff000c1be823915ca02cc35486f103ee00643ec81f9044a0804101801503fe116c3038887125d116e001837d066e183419880eb0df6042c4d1845b09e5268e001837d066e183419880eb0df6042c3c984c70d0a28b237dc12101fe1bec27c84868df70484001837d066e2e2409384f3888a1a4c56e41ff80060df411c801506720cdc19880b3072e0d2c57a81ff0c0e221c67686fb021612246af84b083ff006428b800306fa0ce419b8239066202cc1cb834b161a040c07181ff06720cdc11c8331072e268c31f84f30cea125c23249a38166190c4d1868509912c3608585c31abe102c37f4af59d2a04840ffce070d0a221c61881fe95cb02cc57286a9804e089c35481f695cb02cc0018ae18d420e1a56fc63f0ce92b7627c841694072dec12b8c0093470e5c6af81cf0216038c24a84610822368c3494383866e063c1c146f1800614bc72b89a315ba282c3c486f104de06fc6d4863d1b9a280a56ec52f1e2e274a505c225063201241364a03800614bc0fb800713a63a14365826d04de1ccc0df8e8d0ebe2a524e9cd7b06ee3c9a0a0ca031416274c0a0824915b92b665ee824917052b165ef824917092a565d8824918a529de62782491759292e5ed82491701282e62682491755280e5bd824917ad268e72b80031e0214bc1cb8dcd03ee00244d18d8114061e241168e7504de288c0e281bf1e9620dc20481a29407268c6c0852f03ee001472b82251f4a09b47ac8c6a934714bc0fb80070006395c78083970aba35ec79389f70c7a19041bc89a30f1208b4102852504a6114c2458e6d1201268e0018d7b0c7a14bc0fb800713ee001472b8397044a31bc411898598d6210629b83c89047089429781f7000a395c0598d0100d72104411806a9283250457e83d5181525061f483d315e924064a088411202309a4a0c2471471240644a828f109921061f483d316b520de1be83870c7a3b9c4e445e98bd21794292482b82d2136a40dc5630ce92056777828f10291cc6001834b051e07fa37dc1b708ae39ca338c5151e8507fe454867114ed07f620f87bd0e6213040ff881b0e8e07f4094882b0df61ad44d4482f8e5e09b240dc81b0522282a414c641070d205614888288fbf0e5c2ae82651ed507fe001834b051a0a3c0ff44cb839e132c3ef81390206122a409c675069237d42f64811872e090c6af82548fe30e947cf823903460e12382cd790326062c7a845f3866e01ec7934255866e073a129c3970c7a15dc2bf85cb0a49091e1478a6083e70464148805b91de213445040338c6e18f433a402f8bfa17fc33a400380061e1c02d80330006091c5ac802f1e6614546d8405b8006095402d81f30066094a12ac0031e0e07cc019800304a7373c01741f3800617cc129805b804e07cc00c822104e2003c02d42538be631bc12a80330006094c29a8db10a26006413982708d53006413845f380063c1c123c0330006373c12940339c2a000e3548027000600cc11582470e0a07dc28a82410be62f4c5628a95001a3f0c65980e5088a292a3e7c27913451aa61238033005e094e12a82530fe117ce5458d88848f000c29781f7000e31d40138033048e3e0c1f48c5c848f000c29781f7000e31d40138033048e094c56c40038be600cc00186a9004e089c0fb8c6f0a262ef45d983d31ef6095c68946a9800600cc2f9802f902a2b7a001c0030a5e07dc01380050be608b4102802f1b8e1eb4305c443079100be001852f03ee009c1168205000a3c042f983970f12182c32d8dc70f5a361c1e48e6d1b02126c6bd8635088a341a001c52f03ee009c00b80051e0217cc1cb8033044a31bc35485910f0235dc3978f6d0cb6371c3d683c9078e0ffc29d85b908121254328867510220cf44dd800316922b945a084d111e9000e1f48c331a1e33ec6658d05005e000a354c22518de14bc0fb80270be600cc3e7844b0f5917ce129825500661aa45e785f3102608b4637802703ee144c5de877e902700cc354825504a6089c50147cf816620dc07546a98a5e07dc01385f304a6091c019822d0d521f3c6c08a2312011f3e29781f7004e2c342c88b65045a08041028007072e157479385250c3e1f3c2dc8675138a221a3e7c52f03ee009c1168b0d16ca080451788868d5317cc29781f7004e08b412980330f12182c3548f77105e2c341cd87cf06da204a354c201040a14bc0fb8027072e03ac4a084451ed6288c4438f9c8c17293442045f384a60954019822b0fe200cc12a8253044a08ac4c283970a5e07dc0048ae10b221e046bb872f038a06fc7b68e390c161aa414683970b2235dc0e2860b037e38e42f9805115d5182e3438e4b0c152b86019825504a60894115898518de112c21e8ae0930b02cc07588370fe100ce6e68ea90a2a00cc79989851a2e092c62d4985848e095463640339b9a006428a8ea900563d9c59e80a1130a00cc2de85bb0886102c67c82271446371a67cc271044227340e281bf1cfe3542019cdcd00322cf40198b3d1b9a00647b3802b01423aa4289898519f227bc1cb822d16b21eb46e3865b0402098c01f840b1b0e122c44c88190ff133e6112822b18de09c41398dc6930b)) (q (ReplayFast.packedGroup 6 0x24607a810701220a2c16b826d04d601240df83b302a50b5e07a8d8114461cc2145c1071c29024607a810702fe38247d2880d01221cc20ebc68901ea0e5c001863703ae0124136826f0cea06fc16c8da8851315cc34385790c6e084e2f4867483ff199c19a82e283070dfc156834282a707c40f7851300320014109826c821f003437840f5820e1e1c0ff815301ea053c02486f5000607fc16b81ab02a6041c087414f8d1a075a087c321029e060c144828b021e1f0a0c1c14f0eca043e74481830222043a07ac1ff05ae06ac0a98107072e000c17984f31aca0c8c63780f503c207c4309c5130a190c8e191868d072e35946378385067207bc00288408ab338cc1e342f380921bd4179432186ea0c82191c377064307bc0f880071e410bce3af8321125d07fe08381ff0ab201820ffc1ff0b220bcc063815305ae16f4001844309e6288c1e483c704e2146c34a80b71ded0bce083815303fe37ec34582d706460bcc5c5455983fe054c76941ff83fe041c0bf8153000615641bc809d09fe2e3420b455980060df4083817f03fe02cc00183310672156416b8613088a3f8c13885ab14462dcc0dc84cd0f0e3552309c10702fe17ce3c380ea8b571a1451a4559820e05fc059831b0f1209c429ec1ef03e2001469442d7820e373a0ffc10702fe02cc0ff809d0f0e3e2a0ffc3870005054e0a981071bd9054e6bd85590b2238bc221840d0812000c34785f3020e0e5c0a981e106ea068c7a98f270e5e001c0068011016e288c09184a50a7a0b5c3828d730cea0c842618e471b95054e0018d7b0af6156434781070c2601842c88e2f088610242ae8397070a0ce42d586750bd20c847a981bf1372054c511874903fd1d963d9829110b5184e2ac80b3137209946508d7a8ab3000c1bf8239070e17cc08385590b9315ec0f845ab8b220e5c34589c50ce915661cb892302fe02cc0ef809d137203b4073803b039e084c204812f1c4506e6256861282a72b441094107820e06e40a987811b2206fc1128f528373041c00181b90ab237ec343837e8ab306e408380030afa0dfa265c47d118111360df81c51e3506e608381530f0208146c881c50b220e5c0dc8687139237ec6fa8db88373054c22681b9020e054c3c082011b2207146fd865d0692367c32f85911d3a02dc0e48e051b023de418f8a230b5612ac26541b982a611340dc429d93d6282444b41b9820e054c3c08201040a36440e28d81144617242978f01044a07dc2ac800906920ad46cf829d0a4206e43038f088b93054c6c081070f02288c10082051b2207240df81c50b220e5c00183870a5e3c0475481f70ab2068c0048349056a3b9c2e4868b116d15662ac870b8c3e1492378c005123d114e22985e70a491316440888282a7054c0838591004e089c1108afb092f003c6ca4383892e122a117c4cf145a131a0a9c1070b22000c0a986f50a5e08bc1bb8f18845f164471786f51e0214bc34783970812110c1178f5311ae06f40df82051446311c16289e509163b1c2628f08845f164471786f508861024206868f1e020e5c18c83a50fe208bc68d89f704fb21040ffc1ff091a122c24b84cc83ff3bc41c14153820e1d94083800302a616441cb8e9d0d1614bc2ae89c50cea0ce41bf4153820e000c0a98dfb06fe0cc411d827d045a3a0c0ff44cb899a132a0ffc88704c6000c1bf8239070e37ec32e865f0b7a16441cb8443144616ac0ff84ca8b57221c5c544cb80560cb467641ff9c7a133427d8f650d26105c0cc81fe82a7041c2c88397000614bc780855d070e0dfc198833904fa08b4102820104c6311c0a985b90812110c2e5867508a6288c2458ef11e11054e4438591072e16fc32f85d102a63f4c0db883882a7054c71e427d844a0c7c6bb827d039214bc173865f1bf50e0e0db8d5483ff067c1c18197091612640e741fd8b96122a083c6f103fe11342658901020e3a145058d270ebe314c1258cf4820f07fc22684cb12021bc440a8e75045a07e410281fd102216ac0e481fd0e163604001802b03321d143de8899130a1fe434c844b020e3d2a4c2c11719ea092c5eb4901889a02cc7048f551f1520560ff844d1b021bc4112826d04d602ec7ac87319622092c29a444d804e089c226826c899707fc37884cb1d0a282c3988e8d037e204639d826e8e6319c4024826f016e29bc40846719c1219847d744cb83fe1bc42658e750f12382413780b714de16ae44c8b8a899707fc1128fa5102907fe00181ff09960dd42d58027044e19c22d5c1ff0996349c001837508b63a1437881ab102207fc00184cb06ea116c378822518de19c42d580070486146c354c3c909e5132e39884cb045a1aa405980bb1b29132e0ff8e850e62089c10184cb0e2e1bc45c5875f0d1a28b473684f389e60f52408c75f1715132e1328263072e000c4d58dab0356078c0158dcd1ece116c28a840b088a0cdc40884cb144617d245ac02d1bb2170400883a913ee19d2398c1ff00060e5c18c8049044a09c405b89f70fb208bc63783a71f3226121eacbc107aa2baa396cb8307d22b5237dcb8304ae3092338c1f70a2a0064771824283ff07fc40a44f384ae14d2210c1170e5909f621085e9009209f417341ff800602cc3548ae503fe0de47c5845b8ce237320ffcae501661aa4378839700060df4198823b067207fc002802d0056) (ReplayFast.packedGroup 6 0x130447b80c5142d0b5e07a809114860c4c099880d0a5e3c046bd890b05ae1a3451a42d78122203c56282750f92269c1848a94854f207c13b89ac84eb0a4413c8e1a815308b429780a882e314bc49185810a423ed46304107826603d40f180eb1f2e11140b880f50722078c04881330c1a000c0838375025a03ac22282751d96288c145427581ea3a3c024839103c60244099860d0006041c1ba812d1b8603ac22280e705163b0c139822d0a26146c28e853b074e38dc33a84f50c4d041e09980f503c603ac2228f97020e09d40b8c13301ea0e440b8427581ea04cc306800306261fcc765865f0d12288c171838506620a2a083c13301d6111407a81e31f2e0e44083817182e207c2083c13301d6111407a81e301ce02bc058860d0722024400181070d120ddc096828b04e6210428d86390c3218dc71a4107826603d40f180e701623e5c0488003070a09d47d7822d0cba085408385130a3a3a041a4427580060e1409980eb088a03d4747804903c6039c05780b11f2e0e4404883a704ea07dc71b80091dce0a9c27988410672097c16b89fd05ba22a408888f685bb0c84396824915d90b5e13c85451395097e16b825f179d0b5e124825718d10a9e4e9890b069109d609980f5072205c6289852f0a1a13ca099c133012203d413a8003148600ac3f78313045a081c1048391054e07841ba80971d52116c6b48f5d18b205c4215873082e303d413a80910266290c1898003054e0dd4754814f033e06640f08da90cbe08b41038209072200ac04b8d690eea1dec24587ef0822133c0b88b50854f03d413a8003012204cc521814f009200ac3f78313045a081c104839100c629bc16b8011081a102c6e68517054e0e1415b868908d22b8c3ba42a787220b7432e83a9054d0b761c88da9037a07fc33a82dd06910b5e099809101ea09d45218a6f00de01d46e6801906263ea411642a7865622ec1a44275812204cc52180f51b9a144c15383191a4e09d411642a78122000c6e685151e66144c754802b02661fbc07a8391054e078404b819f0e620b5c719850d1abe36b40b8842b08210a9e04880031b9a1454799851302661cdc7548a43005603d41c88a6f001a085411683a506561cc43f38f85091207cc0db8c1e84eb3afc53741719c66073c2178c588267000c07a81331b9a144c6e78e8f06ee116c3448ea91b86078c01583911c7e09d406d8445081617042348171091a0a9c1e2873085af38cc1e5413385ae036c04880031b9a145479985170a2603d46e78e8f013a0e1475481e300560e442e087310816111458b850d091a2a7423a813285af3734289827581ea078c1c887eb1e9505c6205809d012a133c266848b1abe115c58181268267298413c89be824f075c195817081eb0bcc0488753026603ac7c0827509e603d40938ce90459049e3a98f9701d6000c22287050ea611147c0831700920e54001861b06f20e044e48f0305aa0b5c20b8323000a00340fb85130a2a049c1e2432380060de44e48f0307920f1c289851b03ee001c093c3fb024e0b345818323036e292a1c0cb7d0c7d09d604881330ea60bcc1ca80eb000614bc13a81f70c6e18f4002800718ea1114420828a85e702443a981331f2e03ac00180f5070213cc1798f9701d6111437889c90e0b0df47c584ff04e63cc412546f18de207dc00280091e3e0f22378c5130a2e3cd41e442f380061d4c0758f9707022df4179837d0726186c31fc62f082e111431f88408c5f00140068e5903ed0e062978f01122207dc48b800700120df463a89c9106e18bc15a40f5826602443a98003070e0dfc1c9827509e63e5c0758f8b0856077c28685131c6e07dc00480af0a36090428e860d1c86054c6ed8d1501ea202c190811710e90c861f48ad884eb3e5c07584091e020e1c125c1df034504ce1c08003064202443a98133038602b40c7840d088a102c234837d066e0ccc3988a2305cd04ce1c08395005602443a9824b03ae04cc09b8d6900e6103439883cb0a2607da125c381072a00ac19080910ea6000c7a5815303ee3aa428985150fd63ccc0ef87af06fa21d412589c91e0609d43e34381800600ac19080910ea63e04378822d03ee3aa400c8705015a063c1be840b0c3611a41c08685063d1c16001832101221d4c0158ea90ebe07dc28a8f330e62144c39787048ebf19941c9866b1d5d1cbe07184450a191c1600180911f021d4c190802b0de208b475481f70a2a3ccc39885131a161ebc3f5824b03be0df418f861b13921a147818e0706461f1a378c091000607e4761820f1e96038c206873100e63ccc11e851b066e289a190c0910642000a2ccc2dd05aa08b2123c667066a0b9a07ac0f5048d12fe01684be851f378400a427582220a3c13a88e6851f0a3c13c88c8848f091c51d432390ea225414788ee86432a441c342f38c1a3e2c0ef8379039a04b216bc63915bd041e76e81bf020d075e07180db039d054e7d8828f0f9d041e7e1851b144d03d614782791369024608380f50122054c702806082a7041c04880f503ae054c03041d7820e024407a817f1e0e3e920a9ce091f4a078c33880490b320ecc6f3409181ea041c04882d71fc609b2048c10701ea024417981d702a50bce17980f5020e05fc7048fa50f121ccc16b409181220bce07a8d810f02288c08382d71c020a2e588824907a9))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb16162848a81a701ec069432180a21fa216ecc371aed08ee11d83310bd20b9a164c2ef14310b0e17e830913ad0a9e0f08f52852319fc2fc428f8cf229e2145c0d901f6273a13ec47b184509e66a9838484ab23a446882f111b109262ae8f25138a18f430241f3815e376a0c2c9350fb1054e1c986750c461c2a07ac61f069102463c9810a8027095409640038026000c3c3400b938a1802001c27d0026000c07a822b1efe012437a809103e5000e001801301ea054c005804904f1054e07a800b0092054c3438f0a82a703d476980f5000606141248152830b03d40c2800b0026016404881df02a6197c2dc8ead01da02bc63a828b094e37fc22b81b705910a2e0ef80f5088e061400580131ce63bfc1e7427981c216fc7178687121d06160058049002603d400181850d0e16ec26684cf0c82089c780848b04ee125422a85411b71061607a8ed30016012407a8003030a377c124c68f070d061600580f502a616e437084ce82a703d400580491bbd002e07a801304563dfc6d985db001503d60a9809104f21ff474681bd002637bc1488185044e36546be824901ea0bbc190427982a63a3c147425f98c2160212bcdf70c06178410a41858646054c16e8e8f0026036407080df00ae000c34d8513030a3af468e4185945a1a141c38eab012638820a9c09102a6203c1488013054e0c8c6ca81850493004c01c80910c5e0a2a0c2c3090641054e1918013054e09f4048800302a6089c34d851504ae0924497882511620b7c739818505910926048800304f20b0c45882df1ce6061412f85a31792092463242c38122272c048892f05860c24178887284af004c113832304fa0a9c26688b104ae20944974257812209e44e582a704fa095c2a2825e84af004c1538059064609f40a98faf0cbe1a6c289833b01ba089c26688b10a2a197433b8d5303c60e44024809100060d2c5be8107172206141ba81cf116a12642a284dd0df6095c2d682bd19a90cee26681e307223dc40aa89dd0e8237fc5de87930955054e048887502a61f344974257975a095c67843398f2637fa16bc56505ad0a9e16e82a70646354c14743239f32004a179cf9111510b7600980230122000c3fe87ef1b121d9c1c883a30f150a9e009802304fa000c02b80df01c2036411582a707220b741c280931876388473984cd19da1a5c41242dd802608ac1538faf0cba0e4416e80d901be015c011816b0692073c0808eea854f004c11580d901c2037c0118091000621d434d8eab02a60e1c1bf85130f9a024c3c782a71d790b760488e54855302546af42a782d6357c0e7428f81222762146c6251ee90a2e53b83d317520924625427d9cae004a02fc05700bd09de2668383099d09d634385ba82cf07fc51a41198afe15dc2f440a982ce073c080834880330254147401381520464009868b111616ec00c858f1b9a07dc00286a88027004c04880a90232012437a81f283fb064c0fe4119823217240544181822206020dacd8f1cd90466054828d0af60a9c206811904ea08b208cc0a9051a0a9c22184090b6e15ec347839106323c040fb8005023209f433a41198122000c054857b03ee001c63a8013051a0a9c22182a9000a0e4418c85b70afa089478083a508121034333828b0a820cec1e381a3039e1274250848d08ea06dc5258119036a09dc04288ca85170244054857b03ee001c63a8005051a0a9c221840d07920a2a16bc339047d0a9e34785bf1d8e0122146c091002607ca13ac0a90b6e16e40fc820f0122000c2ba844314460a2c63a823f001a0ce456886750bd208520f9c589051a1caa0b8c5991dcd004e0548d6f013a02a476980a91ade02a42be80a902e202446578003070a078c2248fdb012a026c71780ef002602c400a417180063cac054414183820734073408d88923f6c04641338cba37e2083c23d047e001c73040f59f560a9a054c13301ea02440838a4303e6349c190880f01520c4c0a0829106122e2a0a0c1e114860c4c6d4865f1a4e203c00183211b860dd42978f011af616040fb852100120a4415b83090282363c1718431099102a60838091148603d40f980031b860dd40b8822d01520b720fece370316184a0b8c1070122290c07a81f31a4e203c1488003098204cc0b884f3064207f42258fa10846105c0ce84fb099e108453041fd882a10645be84fb099e0b220b8c091020e03d4521829100060e9c0f98d27101e370c0998391098235ec1458171059107ce0488107148604cc07a839105ae1a240fe81f3062636a40de827505e6280c19082910612053c4074291934e0a4413c87b6864324143e442f39c6e3c0c0908b451c0d09d6001857f0aee18dc3c4821283e7024408380f500060b5c521837703e609d411682dd9d863b043984275826602440838a4301ea0b5c0f98275063207f422584f308462b7409084cf036e1bec1f48af884eb0b5c0998091020e07cc0fe841508322df427c812105b907f613a832083e7000c07a81070122290c16b86890afe15dc179804906ee08fc31b864102660e44780828b05ba14dc0f981fd0a490bce18c8f4c85af03d4179814f020e024440780f514860bcc18982d702662e2c7d087c90612269a190c7c9134e04445e242f38122041c521813301ea0bcc18c822d1d8613cc054c92301510bce0838091101e3e844e887c9134e) (ReplayFast.packedGroup 6 0xb922edc10105690f166418ddd17cd0b9645883c51ec214ec172454b8bd2054a241c63307c60f845b44145811a02ac30540c7818e00520a1c14502862bba190c11900650c1e183885d05e22152183c30910a10bb62ee85da80a7014c303869880a7000c30380530faa0bb442987b90a950bb630380530faa0bb45b68307011a2162183c60700a61f54183885d10b6151469f43078c0e014c3ea82ed16da187c184832110a207bc0f88b531aaa00142898b3707950bb630386cd00a7181c001805319de1f742a540538c0e014c3e28cec80a7181c0298e73036e243430f8d49060e0bb446c88911b0639bc22a848316ca0c1c45786630a920b0461347dd811a245a3dcc08d0f721f7234cce5f0fee33b2316c36f0c5a1a6232bc0030ad616ba316c6570c59014e0298ced0c0e06dc6d081ee921b0f9c1f28b3a8d9b1f5459c89110d9a24340468fc119d5245e50f8b288f8b1fdc48c87c48f730144594479b90ba151442d40538c0e1fdc001879b11b2245c48f8d490f8a1ee40298b288f8b35241838b6d00a61f1248fc91d0c0e1fdc48b879b11b22db442cc85906430c2419047f78fee3524437830710c5245e303808d0f36236400189170a9624666a48003011a0c1c45785491971245e0018607011a152c42c83091275236673987d519de23646a482ed060e22440dc8d8f1b0622c45118eb71b0124460018c828bb7176c72747bd81663f0a3cdc6070f7a07bc016879b19d91ef630387bd0c3e07bc6e781f1005a14bc2468417083206dc4888b65089524462118d54820b04141a347bd8c0e07bc6e781f1000a00b4289852f091a10640db84450f79242e08082b6920b078c34683ae91b339cc3ea8cef166e22f66a4830711b120f6290883c86d712ec1b1884686670b4c19981ce86cf0d9c4c6897906d622f226ec16909b9061e0468187120300c43ec48ef8cde199430048eb832e063c0e748e99e4a00cc6f147cd8be227fa17dc9ff05f627fc48c82fd10a5180e32f83ac820304043e644cb899637aa188c66f0cca180a17dc31105f521fe0348e6b1ee51e8e2398be486170c2c43f454b8a9633bc65c46a9820a040435482b28a9727fc2a587a291cf105c2af83fa91b30bb444848519a920bbc492481b811e30e2053c683014d1fde48687f710a11d4e34487528df70e4401886fa8abf157c40d48d7816a2772364c6c911512346088814c8ac7157c2b1802e9197008400f8b789183154c11b48bb823222e6018863490f716ac18d4447888e0f7c1f28cac8df700cc6e04447888e32a237bc68d0bc21bda182c30511410bee17d887a8b6b16d437d48b5984e11f46a148a38d0a3d3244cccfd178605dc608481d9b022e3432542458cea1f64122427f84fe2072446c0391f11222e333865d0c0121d643a8ecc9113115429248819bfe277243ec66d0cd217442c9487582de1a4a439c4731a69213664b83d31919211e47588f688f311e4660483d8a2e16022f8c5f1191520ee2d28270907301a461e46f7862a1bda41ac8b912c20d7c4ab403f9dba00fa340c30f0d0115c600185708f07000c3c146d980061b62134c43b04d1023e00f808e8d33000c7a242a180060a82147c67f051d04c609886988e6307e439846d787221b5a1c6c38d1725207e0068a5a902b11bc4264031800600c2408c2af06890c36186883a84fb11dc13e47f19dfa36d20c0c1d30301055e0ab8a288fd71fac3f8836506d62352406cd6905c5187e30f880c901f00b46a7480d925624ec18788588fe327ac1b888e48fd723ec524836314011fa626687931c911f9e2f482e48fc30c2451e47d386060c04451442f910622ac449842f11590a7614e87d311060bac44647d385ea0c044eb47cf85ea28423e6c105039d086610c883c8f930f8464347c78562118c15947c39abe129a3dec3c91aa901166af849500891ede0818cdc8f67177c4ba47af90d62654187897a8f4b039406e81ce8f13395c11642138d0e07e4107821288a7114c33a4785870e3b241bf4765870e31e239bc73710d51d7e4c384bd10d51d4e30c86748e6f12dc4c743d996960f6459f45b18b620e1a186c30d12fe0c2c437430d861a3eb217cce9705f20a32398c20f15a11cbe444837e8967076c259472d89c22642395c3e916151c2e0d381a9004a387203ec01100fa1c120f9ce4303e51c163c58f5089c71c142718e648e0b299452f84e509c623b21e7c87d079d1bee4f28a1d0a49187e6a4861e8dd30f7c6c545e78bce1502354c393039d1a5e3f083e307c22cea31fc0fb02061222313c835099908460f881ef0a260842312c07d02d20fea0d6c1ad05cd188e2b2823e8c3f211c44b45ad8d16180433785ac8c2738cc65f81ce8b5b1a2c3008a670b5917d626685f48c0b3ecc5a645f9961e0fa462b45c987aa2c4412885348b5b199c3ed459996c21a5219bc2d702760e4c29b813b066e14322c4c3e9165915e664b83e9163d093e37480030f4a093a109c209042504ee11f823d0a3604ea294c0031742093462044f397420f4c5cc44a19cae3aa4075447b99220f8464b444787c232e2109c5730af235ac109408d888e0232224c48b099d111e72b8ed288631b841c3442f83662232210c0030f0910566ff8f8a8753000c2944383800630e4644825117290a2e06f828a870307643e9433b8ab61ca2191c5e905c5)) (q (ReplayFast.packedGroup 6 0xc44bc89890fb20a0c4a5462383f618544458e8f070e1a1479f85df01d611143ed87a11aaa000c39b461583f6171a2f6ce3f1db6190a2e3c1b702b9124624f853b0b8e17b20fdc0eb1f2e02342678e8f0bfa17fc0fd852f18c207dc2c080050012111420483ff1b7e124432386150c36132c4c38955000615e2248c6370066210401887e483f7133c18b822505d2124407584c7088a3a3c256806b0de2125431188950fd615e4001898710d622fc0fd89968c473e5c7a48f5b1bc61f64311824f1016261a248c4cf062e3a3c256808d098e0e1c1be861b005e00c43f28495141a27d45308a390d062844450849111d9202e40583e910cd23861128dce825b3f0c5ec812c8d871b0c47045378a6e0f2a50cc6951d220f32249cbeb09262bba48ac5d91b8d09666a3825917a10e3e530838f14711d8e3b1891489cf265c27388be942b0fec2908f228f8b190c3e28648941f283c6e34a1396ee264a507cb11049a0f52505c863095520fe41f867483d32c645af8b070a6607a2504cbeb07d22bba2e5cf890fc90dae1b58ee08ae3172c5ae8b0516d22dac12e857087f313b41fc8416940713bc47e425984b2375400f87210d4a3bd40008177181d00761ea8941003a172458883d5118214d24f2cf970b61236e1ea8237162109e613c837c89cb286c46d84e51429188674b8b8d0486188426a47c3942e10ee21d8a0e8b6715142d945db870e0df427c83ed8c361962082c5db1f8604121edc00319710f661ec83ed07b633da0eac1d303a9087610e8cc486bf22fc4cb835f12e1115e00884570f85276e04b82b2931b080463747ff931a1ffa4e5c57708a5268e01887fd072e19d24c6c0031cfa26624c5cc9d132922561c387eb112a247a4b7c9a31dcd25960018ede8713000c1c4495b88e632da0d9c965131626344ad81b312dd26f60148122933f16a406b497782463a8c4e548fb933e350a1aac35512ed233e04b8d928ea70e443a9456186ee30aa133c56104cd147e01c851e90270e4c40941718cbe05c2430c00310c101160028044824f038c093409981260262383c059119d12e6220870682bf12e40af44e189c223b234cc003130d161634c88f886df0db41b788fa887f16144de438d93261fec21f898282b305641c649d9850a264a400c00312a62004142899a93ab243436549d384e220bc0e28de29133248c41e8c4686e7256c469837313f10d561b0835506de2892159c11d02360052082c2b5020a0aca0bec17d113127460018fa312bd272e07c84aa939300c441787fc93831fec4dcc993053225ea391c0030e45099e1338fc2936b080445848638cbe218a4d6c9ad191520864108b70857b0af466d49ad97da0b0464d42b182020ac20b0c1610101124e10e8bd488f311e465d4281897217540958f39092505f60be82809013120440449a7994a0f4c66249a58326062c3c542d585aa0cd433a49818bae04a44c0481793fa110440b49a387260ac2455c65f1156397243cc87915911e563ca81a08ab31d042ac4985874e1a42066c0cd1d8511de2668b0308ed1be624386f908d903366c080cc8177269405d80bf078d1dce60983e915ed03363b98a230a260332366c1910d9909ae13589c104d905f60bd817d16fd1be637c848c92ff17a41568f1d1bc525d60bc817d180d25ae3a2826a8d331a6453d421f8436087c58449578ef6122a49bc48d090e24d607f8dd8926311bc0908c42925f11f448944159f2e10547c7492b840a09947974925817a0852490ce6d1b063b0a48fcc0707d22bca3b9cd8114461dcc49b826a923700b472d45e38bc6132248ccf031bb203e41734917838a06fc0d044158236047420a491191160d22251c74504dd120e45e81231ad203f417343df89060f941ef83e716c502e605c84a28b3b31842ce8674832b164c0ca490d8cc2366a47ac65f1ab5236624a84cc832b0efc2f3418d832a06340e748918d2a22446c148bd800e3a9a439cd6b0c8d17363698d610b9a38aa19fc1cf067e242a3adcd6905cd119624a846489af05dc5e64477983a135a238c47708e10d363ad8a3f069a28aa23bc47710e511c669d84711a6d138647d84e111e922be1ff8db69157199c336845291231dc477e877a90c7199c336866f08a51aa635482b48fbb1f74177830912d50216476808510650c0e0ce846885ef13fc0d142eb90c60bdc18182eb142521965a083e919f5218e17b8a0705e228f22a9c5530aa2315217bc9ff13d20bdc4ea42bd98120af4666485d88561432010c02100362bca42dc0091f0d004e7e1801290b30b943f2460f8c1e16ea42accdf1669214e1f48bfe90a3131c42084aa843308b470a8f7f04311f5659983e919b106966dd81a48f6b1f543da47f5971e33d23eacdd30fe9086610c822d0fa91fde5d083e915b51f76432886f05e2218a2b7c56f1ba11f5602984cd11620bea2aac0030ff508661168219105a000c4844255810a155412a47b9892a179c7274307860e24c41b089208e3b1ee43ea871d112d1f561848301148d1f1630d837c8f8315040a947b993fe27ac18788828e3b0c0c45546cd823606247198014860f0dbc1b4891a83ab07543e042fb860e22f417d456f8e3a15ba34cc4e514e518ce11680528b972c5463144658b961192183c30705f50f162c882208287276c0a183c48c17000c25a42e59446) (ReplayFast.packedGroup 6 0xd7a093c40b091a122c46c8dc681230f7c04887c70999024e022802f003a08940498807005607dc28a80ad011a00c43ec8f330f5a1b8400188850fd614145d1835706c625b208ac48d0916125476b4093805e0074015822501b6038c04981f70a2a145c08a8f331e8601cc3ec8669006215e43f581631bca0d146b48f92822b3e9408a8579013a1faa08ac517000604543f586ed1a3e3e546f24115811a000c442825f123e044404e85048127011401788f2808b00bc00e8225008a078c74683130126042e26783de8127078c1d886610fb2197401581f70a2a145c7998105081602743298dc10126212c2bc81b306de0dca049c0030d32139c04688b51a8a168c02d8c22808b024c017801d044a042c04e87eb0089042e049802f003a00ac1128f490fb207dc28a8f33015a2e8c04e835b008b02340228d031a9a205448f4093805e007411281150c9202743f5804516ea344400184e6808b042c2bc402f803a00ac0178093008a049c246848b0862078c746833901dd049e02285c3015a024c017801d1b9a1454015890f03c636ac07780130e8237fc04e832b070a10441fd82f908c23a5a022c093005e0074015822501b6038c093848d0916040c4878e8d01b602540224127803a038c017890f1d1a1192085c08d0fb5024e017801d1b9a1454289802b011a067c49f81e31d1a0c4c1d3840b015a170c6d580ef00261d046ff852301260f7c2e180ad070a11fc0854093803a24fc0f1802b01de37fc0cf8e8d080a0f7c04983848217042c19a86751026126c7a540938a0213242308a70805f00746e685170a2a00ac112802f08d23d043ec8f33025a12342458093015a170c0ae809d012a0df42d8861b021219646ff8045802a0114266409381b6038c08181590126370c1d383770ea6049c24c88fc82b3130c2ff8a02825b00bc00e812d015a170c0ae815907bd05760f183a706561d042f68410825b00746e68515044a00bc7a087d91e6611a428b802b01b6038c0968f3f01260e9c3a987b708ea1a6425a4093863e024c0e181ac8127075c1698d69012616c2096c01d005e038c0968159813a0df41f684ce805f13e408a83df022a00ba096ce8d099d00be31c84cf005e00c440341158816007600e852f02ba0914075808d022a160479284450812153c246848b014607dc00b8a0f018625744cb8dc716220f541ac8236822b00740ae824503f6123424588f5011a14bc4ea80eb044a11142bb80a310f2150444484cc81471254749408f8f62331a00ecb4701d61114122815d11e608940618003011e0e640f18e8d062606ac1d8865d014612342458417099a124424a895d132e371c1ac801c8147039c05780eb088a23cc7cb821709da0ff405184891b3e0d1411e81148147039c0518003082a11bc3068f97018611fc2818159054602440968dff132e005c4ae827706b207a20acc0c30542056412c808d11ee151447c415986420dc44ff888313ae05644fd4321915a286c53a8a7b02b3074c0ac408f81d61114122815d11e60c84246848b082e105423784910fd6023a248c22512021242047c003123e257443589bb0222181404785f889231a4c43a8b03062e367a210c3450cce222c788432181d60ff4122815d11e6105423780c30fd609da150c0c304ef000c4dd8b43004221fc432425f800602346ac424582ba03ac7cb82450a5e10240fb824b091a122c002825f088a09dc0f18e8d0b8d09de1c3863d0c6e21043f2425f8a5e07dc0048007011a102411280310fb231d415081e31d1a0e9c13b86fb04bd0a861c38321106d09160ae8f97048a13ec125424582ba089427a8313074e0a840f18e8d0912123407380b1015e03ac1fe842109223e2412284b5022b000c72f81150ae110860f18e8d0c160cde72f8d54854313d40f183a706263a340ae82250542122c07380af1f2e18343a08b0304ee239a150c21703c6185407380b11f2e18343a081ab073211bc07580c308fe0ff41c2832700d60f2419b86f10a2607dc00b81e916860eec39086a5084215643fb41e98186000c5a183bb0e421a9437582a10c460fa42d18b6703d1188e5e8808b1d9e01a462f461583c6039c0578f970c1a1d042fec4f90bbb17b456e44f582ba13d4424838689eb13d41c345c78b4a13322acc08b1d9e20e227ac15d0c1a08941be83270c3613e432c846909160c7c1738331099a1254061801c83f713e40aecf9701d60574125840902ba07ec6938465899e171a0fdc1fb1f2e05741258f8f0c1a077c3a08843044a13fc1bf84b509ea000c3af898708ea35543b887770ab21a540098911063d07ee7cb815d1f1e3e2c057822503f60dfc19384cf0bfa17fc27a846504ce0912232c4c708ca1774210c78307d210822eec987141a169624a87e488cb030c0018031130e0074232880a83f73e5c27f824a82bb18347cb808d03f6188c30a852f03ee00140ae81e31d1a37041d887411246197c1e4864c82bb185429781f7000a188c0fd815d0b4a3cfc2ef85dd079601aa0aec6150a5e07dc003862303f6089418f815d0b4b1fac32d415d82ba31d42ae8f270fb225fc2d2415d912212c40ae46158c4607ec3068f970c2a078c74683130356039c44a8fc31f3604b244ac24f0d6e057230ac62303f60894046861511162ed47ad87d90fd624c41c7857890cf176432d47db8006))) (q (q (ReplayFast.packedGroup 6 0x2a0a25fcaa3041e0e4c1cb825d065226ca219c3cf154e0e541c88acf07d22a243c380e104562b2c55e8311133d0f3e33986651d690d7675281c7072206642d843558fea336a1a7c72d132d099e1aa826713e225841a789e684cf18a4376835d06d2277a03bc07704cd03d66f4877101e90d060b185cd06810ebe7468932803b007419243ab8d120eaa118c23110910eae0f183ae873705a423542f182020b6c796801485bf0f3c5de83de83cf3da417140d38bc231ea064c0c9174e00ac66a80d316620f841e98cd11d72333a069c3e919a9032666a84bf05be335406484c919922acc34d87871cae089c289851518ee335c61781e718920f8406983d307ca33446678cd3177a1e3463784230f4a10cc27342df99aa1324664839b07d22cc43c38e57044e31dc66b82df000600c42d186f512d2257c178899887371394264868d0736215c45f439b89921cec3468cd502e60e6c5f883e9166231dc6d481bf1cae1bd466b8787044e26ac13885a31f6e27421cdc4c90d1a28b44718ab31d121d246ec8e8f092e14dc03540c98992332466680c918ee000c1d58d39075a27bc52681bb037a197c32e834505c61f7441a40c9999a132466484ed18ee000c018839b12b20b045f88f011d12335466b85a312fa3a6c74e8e77019113b663b8ccd09923324001839b12b20b045f88f011c6e335466b85150b4625f448189ed1db21bb2273c7fd18ed13960018c7689c7028c63a44c999aa3e6425fc3e9166112e611580e88923065c42e88ea830f061c3f6448988a614da10fc21f0a4d11fe344868702fd034614c80d1136d0afe15f8c02861f228418787d30fc10c3e4ff830f13d111e632f8d3088cb3d0c2324475863e17ec192446581a6068a230c95b19811176644881b172902260448f7288a3238c321443b85ca3922218cc71191e324c2288c9484cf27dc1338674882b0bf427243ed9c161e1a1ecc64913ee19621e8c0311d3a1ff21d3c5f108f2298a1b9c12b096e26a21b7c78700a50d7e0528587050a12e219ec31312ba397c0f94339811a041219bc08d09761b242fb88471dc21ae43d4433580ae1e1a190c4811d450be6240812080270e44747801285b327f418088a885070b6414186dc83f707ec26342d9811a2c92150c08d0976023436482f508761e7213bc7dd12b905f66f98651070905d63088702807f098c01f417182ea3ac40b88045006605f42ae8c751f860034455843682fb02ec32541758b363c5c0ba41718aba10cc79240a381463852017c49d005d028e780852f045608947548c6f01463c940fb80090542208c0b8828718de05f421e8003100905c601886d481473aa41158f01014609dc3d640a38a5e07dc00482250aba27342c88ea904560e5c2dc80a3067a05c433a40a38b7208946bb81bf1c723c0448b81c5139a16442cf8c6f045614bc4e9834502de1fac33384090f823444271865b0146122a150c22510460a36637844a850f13fc0d4417d98de0e5c4e981710c6a10f40be88be84ef08945e585911c5e35dc48b87ea82b71e440ad88b284b312542f3423787ce0f445ab419d90420fa447d415d893a1332098c2d9107d03a60ae801d833a04c4122823703be210c0748013062e3a3c00e802d1f2e3e2c05784bf03ee2fa4289824f068214343768dc6848b13fc3244131846e03ac009801d0242067447982371d1e08947818f970c1a04c45c4842110cd04c62228013003a04843a48dd902620f1c07f82371e0608940ce88f3023e3a3c12289370ac60fec74b8914848b18347cb812111e606b421085d907b234320cec013003a09140ce80e9046e096434284690c0200b40fe812d12ee131a12cc01d048a0674074823700263a3c1bf802d03ee04b475184170a2a22f477c424580263a3c00e85db024108de0098e8f003a027407181210bb623cc3f587ac83f702cc3ec845d107507ce062899683d3197c62240e38052027407141d79106076c4f5415d9e020072096c60d1f2e077c0f98f8a80270074780801d02ba04b40f180e7016a004c26781b703ae3552009c15d025a078c0d580e7016202bc7cb801d1bb6004c0f48f0317d107a60f183b101ce02d40eb865d1b823e5c1a3824f06be371a0ebcf3104e5004e0ae812d03c6039c0588f97015e06ac6ed801d03ae183400985151c6d075e096815d03c6039c05a8f97003a075c01681f70a2614342e441d7825a0e9c0ae81e301ce02d4057801d03ae17f41c241d78626078c07380b5015e3e5c01684bf03ee0a341a485131db6143419b81ad890a105a096c15d003a03ac3068445044a00b418f812d099e3b4472d859914323c22096c01d063e08940ae860d1f2e04b407584450c1a3c0c3a48695143217d20aec01d005202740ae81e30b82036c0fb8513176e3d2a0aec09d003a00a4046815d0b863ca4090831f044a07dc173865f0cce19b470387d9070e1fac082857882bb027400e802901c7036c07185c082b3161c14341398aca0902096ce431f1602bc1594127811a1414088825e818b22fc4358995018a259a082c00312f62ba44c940939ad20c7a048c0731b91011631e8637139500be0208138803b0074754802f003a00ac11280450126078c74683131b820ec432e86610fb207dc28a85171e6604143298127015a170c0778741012237fa093c127025a000c5a3412d813a) (ReplayFast.packedGroup 6 0x271426640999af602645dd8e30813335ec14881df0132395c421409983be1e5c04c8379121a1f62148c4ff1af50a3e059883a85031a2433d41b99f3210e40dc828113560a843c7878700ae0b4a140c787050206e409b85df0d8d06e61408439008e0a4417286ad03721fa426787870dc20164147833685230234023829109760a8414d8047011a0a4425d82a9000610e422342a98d92397c154429b811a1b2425682a900061f22148c43905021e1c02c829100ae3ebc147865f05a6004444e829a85a70f24289869a855317dc3e18a130d010a461548154851f3bb4440428185021e1c046828f1dc10a06023808d0d92294414884bb05d60a0416942eb83b612dc70b86b30e1e1abc39c812b1c4a0e7c3278fcd14a90b4e046829106d50a061408ee0852302347708281011a1b2442381d3011a1b2402387871d1e29442fb8e7305a617544d886cf0d6a0f5c3b7829114a90a3e04686c906020c2425d8e8f0bed0a0604684390f0e35fc02b86c914a212dc1478e8f05010a3e04686c9096e02740ef80470976076c70b86b30e1e3a8452c84ff0e160d2c082839c8503023436485f7061213346e18a51011a0a3c14083d71a7d051e0ed836310ee051a169c4b71c2d0b261f08afc85873654116419d98de14fc6d1419b88462ef2087c10f16020fa4613410f8f0e089c1158c0305862fb4001819b033a21b4164810f12f90b2637b896905de257a087c19b044e08ac60182c317da00c472b886107a2043c6ca419b844e08ac1618bed184e066c6018bed000621b44cc84c105fa307c7c689688587309c0468d9500720f4c606419d97da309c0cdc5a31cae30a20c4c2270f0d05be33286730b7d04d62df858f0da903fe2c28415114d03f60e281bf034503e66c78f691161023e0d488be807f023c660402f80523aa46e78e370a2a00bc38b8f33033600fc07f822b18de03e41908567082203f41e2844a81fb3aa40178717033638dc28a8f33007e373c07f8c6f024a08ac07c8029064206440cc8f430a2603f408d80fb1aa234846fd8273033a1f9207cc191033206247a18073024a00a409a80fd01f2348421041358e8a00541108e8b1c662ed423a40ff805e38dc28a8f33007e1c5c0c881990312066c7a180730a2e373c754812500520b0c07f8daf0e8a26f400a81cf1a7a1b342fd813508da35840b740ff8c0e03f407f811b113635441a284711e7a240c3fc82eb19150b0e71b8515005e1c5c0cc81891e860b0c07e811b068a238c26742c3805e1c5c0398e370a2a3ccc01f81910312373c0928daf045900be6e7848303320b4c017822b13dd09ae21782c3059100be5a38483033200a41698dcf065e0d041358e3b1d52066c3248003100227440178359128e1db44b9402f8906066c0cc819106ba373c1698d27099e3904014832f0312049419f81cf005e371a19fc483033200a4092806f0d9a371a135c26b044a27ba169c35d1d52120c0cd81990c92373c1aa833f044a0b4c07e811b1a3e099c2bc803104da0f442f142d386ba00a419f8dcf044a0d547548483033606643248191031238dc289812512d60f3c0e784310ffa15e41338d1f05a60d02218c649120638ac3c682671b8d0f3e1ae833f137a373c112802912d60c841aa8ea90906066c0cc8649024a072403786cd0862240c74d8e2b09560f3c2664431824a0cfc4de8029090601bc3668dcf044a25ac1aa840f8ffa1f9219fcea91c6e145c241819b03320d546e7822d067e10cc79181250312064401d835d02e6145428980290642103c7bf88e31ec6129c159801501f2251410a8d8107f610c40cec19d0ff110c62308cc112aa32643d88430894f025c241433f824a06240c8803b033200a468f83411c561efc16d806f067d10ce3248c8b00061bb43ea440f824a06240c8803b03361ebc001846113b60c3a1aac483012e3aa46e7835d024a30142de80290642120c0c481910f16089c1158199033636bc15987bf1136347c1aa8887150a1cec361826d12aa1ff423043558b7a19241aa8c8b000630c44cd435d890606440cc818906ba373c0928029081e08ac113878b13de181c67680971b5e1efc358440f8906066c0cc835d0052129c207860719da3a8c23889ef061d103e6e78225094e120c04b8ea903360664324835d1c6e145c014840f1d4610cc23884c9039625543368e9b0af209b439e44c9862606cc0018cba894f120c04b835d024a00a43668d5486bb0d74241c85b1bb10d762568e370a2e373c754819b0332192404b840f06ba10ce5da8607044a08ac18c826d079f0f44133857886bb025c01483cf06b9103e0cc819b024a00a468f8efd0682396c37c86cd0d590f3e6af8e7286bb025c0c881990312066c2568e370a2a3aa40928029039e06dc72082b30d9a02e4739832d1eae305432f83fb082216ec225432f862627bc08f8f030626180c406431d8efa298215dc19b0c91032664582bb0191072e18f8325044a120a092c35d063a0f3c0e5866f072e0e445558125081e121456684a711de0cba207c31d024a066c3358665038e101420786450f750c761e7839707220c743fe8aaa863b0d74752808315320e541c88433063a0ba425fc311110d0c7655584bf15622ab41f4831d04562a021aec08315320d7225fc66b0cca191c26484bf0c563c0456944c995862adc1f4831d0456)) (q (ReplayFast.packedGroup 6 0x1ff209ec13d04aa1cfa008c01103750bc600882f080fb004403e401d802200721c9c01113490e46008849086db004425c436b80221222022c011008903a600880e8866700441994131802204c2096c01102590ac600882b085ab004416a428980220a221b1c01111550d76008879482ab00440aa418d802206321acc0110b390836008820c86ab00444854351802218fa080c01102010d2e00888b886830044475433f8022157a019c01100650cde00887a4865f0044229432b80221c12194c0110c2507f600881fc86370044420403b802200ea18ac0110a3d0c4600884a4861b004460c42fd80221432175c0111c650b2e0088c60836300440d842b980220caa141c0110e8109ee0088e4284f300446bc41038022040a132c0111b5d0906008878a847f00443ba4235802236b207dc01101f508ce0088674839f00440e7421f843e12f425b8a5c843f229425788a0843b138473c892914bd086e23e810e841f373c0f7800704c9073603087e4838f1e1c3f241c183921da20c3c1d91c5105de092878682eb1cc41164141842e1e1c10f814082df05bc10b81751b9e2b9a0bac16f0282085c10d8dcf15ad05be0a082171b9e2e1a0a0cb2f043a30b206dc01101b2036c0748dce81b700440158dff0162036405a80b301b606fc0e28dcd0282144c513816f1b1e0f347a540c98192326a0b7c2ab013a09e20a0c0d91b9e04ee00884b90459021e03487268023004404382eb1549021e7cc801104820fa453f4011848200447cc83e9151d0046008866b0ce619943378391010e268c2dd840d02dd021e04680111d4a000c120820f03f20e5c1c88187028208b454f80e104ba2aec2d4894e802309041c98395072e021c0ba81771de60f4c11f823d088a1484008813b05722ae41418aae82ef0e5c0438eb10ce619942dd83910ff905d67cc839507220c7c1cb8393010e3b34120820f0436000c299852b0bde3ac41f48a8d150e168c11d87510a9905061c88003072a0c32043c1cd072a0e4425f8141011a030c0e68241041e086c54f8a93003e021c58982351581021e5498067041e09740018393072e0e4455b8175158e2ab411983290db626bc4d086a306c6021a0bacab715260e4c0e081c7072e0e4454d81a102ee1164464845f118905060e68141048209ec1e98395072e0e446ca817500722ae213dc6730cca16ec0e68e570283083c0fc8397072208b410c814104f507361208f99039a0fa453e41cd841e0974165820f03f20e5c1c881cd030e08ac77242cb80060e4c1cb8391164109061c986730cca0e5c1c8824115522a8471885bb0209090617e8ac3041e0bf4554825d000619ac1c98665072e0e444a382cb1292191c27f824085970bf41078393072e0e4412e8949128e254c1a98ac285070e441cb825f0006083c1ca82cb0506258a17ec2fd01062aa400183950722073455f830d862204f20e6c66b072619cc0e686650cde0e447cc8b1306fa3e2c2dd89a285fb2aa4001820f07260e5c54c8a9715623a94550825d1286251a175c395072212fa169c0af139e1e1a164c0490de905ee164817b02f22ee2164c4d71a1d0abe20c841708861a4a150c27d08fa34ea147cb8317d630840018975117d0a2e3b987cb0ee60fac16442658bda105a129ce5f0bbe1cda0a3c14704f2224c4f1814704a6000c4828a21060231e20a3c9e31126237c1328a2105d2023451880030516249c18b8a050252051c0238111125a12b447780e8851709941be889311be0444129821700063a245f1426591be224c18a8e8f13c6249c088878700063a2429e849284a7237c1b689e284931e1c577424186a222fa092c125051501de0e6807681c70494071423b8a5a365a054c393015108e600484568463049440f4053811a014a0c8c191024a3a7a106cef110a107ee08b8e6882ab00a436640c7872a22ea04cc1bf1c4e02e2039c9031b39014e72b80990aba1ef403981fb1d6205540de81df0f0a20a42bf86370c7a014c65782410a1603ac003800d0022111411888410b6a119c238838f0969014e039855d0f7a07ec0aa81bd0f0a15fc0ef837d00a6031c132823a80a715743de809903f63ac40dd8053045a02642ae87bd00e607ec0aa81bd0f0a15fc75881bb0492221c02981df105209941028253126e322c238869883f7078c0aa40739af637046bd857f055215743de80731d6202640dd8053045a24ac4438d75005a21240db8cec837703a418d40739af637042bf855d02aa06ec03980eb0812275415080c7813209c410682010fbe0c940294073823215fc7588caf0f2e01cc04d84f111d20aac06341559a5a039a04cc4a11af6395c04c82a901660e5c2ae803104e207ec0d5860d0afe11141488155144600cc051800311460c3442a41fb881a128204cce570131067614e8c8a82ab0e5c2ae82051256288c62384cf099a1154505409982aa02642228a230fc9026615487d91af606740d58155013207ec204837d121907ee15487d90cd219b46bd81550afe1024147890d06621f942e884950175067620681559d520aa404c8dc501d6055411c8cab03720d6c1be8c9082ab0aa46bd857f0be603ac4e78f2700ae01640aa8f7101660e5c2ae8291033a1de444e892b051e0abc23181fa833b186c1cb859b033a00cc4088c4685531574150c2410537001c6ba429190c6) (ReplayFast.packedGroup 6 0x370c083852f031604bc3fe8031042615cc1448d230fcd062e35d8379195e06a2097c0b71096041c2978073005a370c7548d7503523d7c00280090c7a062c27e818f056e14843f38257061e04ba0c7c84b128a0c3c645418b8ef6363c17183230bca156c0cc412f805a322a083c0b700e600b40578dc30c9211a47a0811906f209d408387fd1096062c6e68517191600ac0c78d8f05c62034187812f00ea122c0ccc4f708d9063e3bd84fd061d062e42581731ebe1174187895705c502de03980af1b8602dc780864903161ff422581fd0f4d062e78086490326062c1bc819900e600b403b8e3703da041c20c84170a26233c21382791eba099411640bd807208b205bc6870d7e3c2a039c4ff005a01dc03986611e821654486818f016e39d47f88f0108c902de039802d0062166c2c880af1b86112c21e829d18fd01ce27f80bd016e01cc05e857d016d063e30d8f36817b13fc01680771cee080423488f506f220ba05bc02d09fe01dc0578dc3017a0de40c78887016e072c6558d81103a2e346378e6d082e08140da8f67013e357a0e5c44b087a33946718c7f034f168c0d1c003132502de6e1818f110e02f41bc802d00ee02bc31e8637006620bc101857f0aee0114148836b1ce6207422580b6831f02f401684ff0232393401941198d0a1142076c52f188d02f627f88f50c9200b40578dc318f6221c05e840d1edd02f605e8003014e339a05ecc7f102e3c044d640b799c2320c00180a78ff611044c94093899e086a016c093005a1a1c05386bf0b75029e05784431e19024e57f802d80ee08941158dc3016e13fc1228f4106f200b42088419171a09b45488806805b02dc122837909fe11a403b8225014e00b46e180931ebe02f418f82e70ef613f426740bd815e370c05b84ff1e8201dc112824506f2105c5c6826d0ffa00b47af8469014e212418f82e70ef6360c2588cba812702dc122837909fe3d0403b82250456029c0578dc30056116c6e687ef04da144c54880bd012e024a05bc0af1b863aa403b8225045600b414383791392201c05780a71b8613fc0168077044a3aa41438379139235d4003844d0dbe18dc31e822b063e046407640a7805a01dc3428317014e08ac754852f044a35d478b8009016e15f427f8e4d050e11341bc86370dbe201c076c3590fc902de34280af1b8600c44b7820b0afa2722053c0a700ee00b40578dc30456089427f86491e823a7405b83d101da201c3f2844b0846105c0c78353032e0baa076c649038a06fc0e481a31b9a144c40380bd87221f9205bcf4104da09c405b83d8814f3cfc27f8468805b3c0407680a71e7e029c780824506f213fc07681991b860c7c0168e371ae2072c28b84871e461a543ad83f91e09029e78084ff1b86029c18f82450316064c1bc80ed033202bc20b81a70486001400682eb007611d4190875b017a142450a4243815e3c0427f81990832105c6e180a71e8203b413a802d03960acc1fb844a814f3c0412280af034e3c0427f8245015e0de40cc8dc30d0a3d0474e841708322e3405383d10896083e21187e4814f3d04053826e834f0e4c4e140ed860611e203bce8900ed029e6c080b70bd901de0768379014e01dc31e8dcf03de07c4003851504860ea203bc4ff03de0024076837903e2145c15b80070a2a090c28980051c2a373c03b8f5f08d20b9c11f8d81041d01de70a8357014e03b470a81a70c72186430b853d00ee373c3c381ef000e105c70185c880ef199c16b807704e1069e70a84ff0c8505fe3fd82931211029e6e180a7015e05fc23f81239c2a1b62053c0ed06f202bc6e1895d12f607c428a81ef000e090c4848e1505fe050410887591b020e343fd886b1326260c02780a681db385412240af813a02ba058c92f0f46244a057c4ff03be02bc6ab81a707da3e2a057c0af00620de40468dc301da105c5c680b081db00c404680530163382408240af849603b47c580b5016602c40578d5706f2048c31e863706361f92091c60d1d1238dc407813b08d2144c11f40ed8f0e015c0ef870b00b2092c07680dd04f2048c237818b06f2370c0b982651f32111412a841703fa2e342348c7b08ba221c40487a0849713fc12583ed1f2d03b60ef809d1ee20bdc27f81df013a03b405785f301d601647b88241016a0acc751850903a106660cc82ba84fb03ac07680b50371086e13e82a10436306a14ac0031212264c14a897a872f00c47174395881a0d321a9c09f012e065c00a823502061bfa1a6c68b11ba00c409a41b5831e0e42066c1b5019908ee1f9874f04750c2e1a689e913c20d4c4fc42379aaa0f9411b427f84fe209c12d8012809301242df41859ce22282009c185126602345308013072e0c2c1ca439783b622821cac8a1011a004c0c28395072e1e7a185c2ff06150e5e38786d100aa399a1cac00313120a544834185802626fc1b68185130e000c645435d895a181c0db4185873200a44da8201061e131c0c2435789fe3d0212ac05307fe05820fdc1df1c1603841ae40298f9e2282009c9bf1472078c05980250026078c74787870166373c07340258362009401480e6802728e4450810f00261e1c11587871f5e198411387d8802702cc0f1808d01ce07ec04e8013108a1d8c0db84cf07b507ee0f180b301ce19c454589f503f60dd422d415786ae055a0ddc03104de)))) (q (q (q (ReplayFast.packedGroup 6 0xa2a0c0c92d12f5057e09081df0361056e28381b8801b003400283a3066a1fbc12041518706395c001882c825f07c44d540c5818a056c1848679025e000c72f81230ff60764028898102be259c4c785eb026e054445f818107e225340d089d88303048c0838d2a82a3000c06287fb00a2056c1848679025e397c1b881110f5223440a8897b1f7e284c2b482c8818b056c1848679025e000c72f8629011a094c45f81d3022206040e48a13018a3b540a8899103c607c4150898f048636345818137050610ea129c08d0006264c0ad8309025e000c72f85450a2225ec0f882a106ea33b44c584cd1f8e1c520adc15b025f048c0978d270016000c4bd83011c8a1c3c35981c90ff60fc41b98e0f131e1b9c4b3400b800612b400587fb039302340b3c0130209002e00180c31372002c1f8412f800618a445f8111039209b40288167021e1d244e1897b0cfa04bc3d441678246000c18c868d02ce12b4129860882cf00c409183190d1a34e474681bd0c520e140b3826d00a2072400188bf0222259c1778e0f04ae03cc67686af0e92270c2618739131e2cec1e98e1e84db15540e4c123011a004c0d2ce8f0209068618982a682b7000c4ca41078006265412d82e90026048c018800302b60c7c100898d172e09b40e482a5132e25743fd886b12f60d94722870f0de6041c1518f15058e068408888be820f2dcc1738fe70ba6041a0d0c00312ba21ac091815b063e2634152899712f6391438687550e1e1dac1b2801304b62e5c0df81c505d206940d08d57138e137c35b8654834b3d1c01781a4854b096c00987591e1a2f2a0adc12306260ba400980030ff6000c4b385d710d62574260879102b61ad415182a50ede25c447f8519132d096e00981230006096c18c83130517264c4ca87fb12ce28cc435425b802602ea08cc0031f9621b205dc0031381009627c81188027004c0128031056e1f640fc808d0006264c3a38994804b000c4354013800621ac09182bb01d2181c00982bb02463a3c15b8003098602ec1618854802702cc012825b002600c4059800305761a8445f811305150b0e17a83ee85171f6414582c194462502145c44505150aee01881890fb10ade01881231a82000c4b342ad92c60a644b442a183e22a2a05ccd5f002a02e41e08b6f086d0a5e1b68dce83e30db47cc81e3024607c46e7851301d63e5c222810d85fa1f9202fc05f0f0d023e08684df02f2023a14ac8cd0a8a1612125c0df012a092a118ce0b1d3104961188124833b22bc21a40c78c820a242be8409033a031c2bf8cb1102e38dc4d64293887a32c20cec641149a0a740ce42898c760a2427c822e8513181c2bb857f033a19041d582890bd2221a144c4090696111a143c9f305c227f20cec409033a33b437488c2833b0674132ce4d18f5095e422812101e509563f5876483f7382c06e80e10dde07ea125c9cf01b20402122c2c1021d090e1f48cea8473000c0188a4f0719084e39781a88417036c077420586660d520fec5ff130907d60ef8d5c83db21ec19241cd869e261a0cdc845021d002e0cd868b001637ea0cdc68b0aea37ea005c57b001503ce0798e5710a62bc2079cbff039a2dec0cd8bf707d22bc40798786839b066c5fb8bff07d22bc407083d30fa22fca0cdc3e117fd03ce00f8c0117fe089c0138be10006168c1f283d317f62fcc01c888d039a0ff4211819b17fa0f1c28d8259091e12743128bf9066e11cc6c48dd51d8a005438c850f01e6113a0e6cbff1802007c5f085a3044e0f4c5f9888d00720f945fd800317ea08ec77d841b177a0f1c12c88188247000c4848123039a000c14b87fa839b048c00181cd1d6505fe7b38a6e8247068c0bf868f024507363c38b5302ff05fc04682948397373c2f941c1944608da0cec4f9099d066601687c482ff05fc001897a82ff000c0bf418f842e063a0a7c2170282053c29e418f8a7a050207cc8b1041203e20c5c02d05d20a9c0c7818b0f5e0dfc13380031935062e0cc818b05d2070474d8d67033a023417482c2833b063c17482a7033207043d7800303163a6c716819d03ea072a0dac78d0369072e174844310b107060ce8199031616e42db82e90f1208242ba857b0a9506760cc818b05d216f4099878904122ebc71681630af6393c15683491e2e31d20ccc2e9054e0a720c7c2e9031e0bb46d9418f85d23dfa0c5c2e9031638547bf418b85d20a9c30f416f84c207e437b415580a63822096c09d0259009609081df0049051624c84c6820f0774774403d807a1a2c1ca86d91efe041c11587e4820f1a2c1ca86d9011a0732020c02f091500f62218107001e003401e89bd02aa1d2201ec18f0316110c083803d008202343e88a2303320f0c24a84c302de0d040a2416f872a102c32484cb08021a2c04185bb02de240c6fd858b09aa067479981c11c561b641858578838319241b3821d1a21067618c89328333110c1ca868b0c1d041e1ca868b1eb216ea04fc09f012e041a0c7c443144602343e882188317110c2d6412f8fd60e1c33141078a760f0c11c8014817b023405e82c2816f07940e740af895610ac0e04073804636243f783a300e501de1f38b1c80e709043b3402d89fe01cc01680af1b8601dc05b8f41023209d43fe8887191502de03b802d1b86067403980af1b8615f43fe4077816e01cc0168077015e) (ReplayFast.packedGroup 6 0x18741fd4099807a026404682a5080e002c004840301720a6c0e840b9807a001c00580a3080604cc0b284d91606111a051c03d069a002e01e8007013200b40468e150b72110c07e8d63001608a451180a2801703f405c803d023a110c2db85b90af615d400582d50bd21a541e387c08017026401e808d0886103408e857b1c2a3c5c06085b9000e03f46b18163017210242ba85b70b3e085c18f89c502a61f041e3810b0236002c11584b482370a9465c83e904562ca2085c531063e17bc26182590652064c26583891196331429583bb0e36153207ec0b9007a04741ff8409000e00b42ba84430b6e16e42bd80991c2a0a4c18c831300fa13342678291065e03f478b82b3023503f6511821508ee372a05cc40d08123dbc00340a38fca000c1538965018a265a04cc0990812103401e8591000e38541128f0101fa09c204cc03d1c2a02641128780813300f470a8a2f0b2238bc2bd8575044a028c417833101720c7a004c03d0b1e237470a8e2f0012263418f4009837e00f42c788dd1c5e0c7c01e81350a5e3c040fb80091c2a163c7178133000e00b404c8a53080606a40c18e4f032a080c1ef4099807a163c46e8007038a026408541358aba2df47e18a52823b00146ba40b98bd2080416e4007807a15f405c8e15000e0894780811b9c2a0c6401e85b7081201f426784cd058a1ee424540079c2a08ac01e87eb070e3854297822503ee001c27187810af209b401e40b9807a02e41c387eb08f61fac1c3808d0006347445f87ad14da21ac087811112b902e601e8e15063201263478049026900f605c803d03ce385405d822b100d02e60f38e1506320c4c0d081bf100e00f670a822b03ce0ffc2048e1503760c640d9817506320c4c0d0844b099e13342d2848b007a233c08e811b017106ce0d98d7a8377079c05d8b468367079c22583ff036606ec325840e8377079c2bb844b036615fc2068409085210ac0fa81bb005a3fb41b18f0100661c2445f85790fee14a4126872a83eb1ccc0f3844b18de0aa20f3c36d1c29075604e805700b20fb406e823103ea09e438341bf845638520cac51d041206520d9c1b30afe15f43448e15063207c40ba83b104be133426781bf051613e4439890d077e22bc2cb41b38afe15f40f88e1506260c64320837702ea070426684cf051601142c9845509161b4c43e409383aa0e0203ec07d1cc601f40ba857d0d1e079c20482191ac63e6470a8f0106261234049860b036508660ba857d00fa09d4001833d0245079e0ba8397088d05d603e81f102e90706001825b048105d603e8f991c2a0c4c0d084b482e3000c61f8b9f049a325203ec36f1cae01f4297817108120f7a0b8c1711c6e12320b8ce37043501f63468da9037e3ebc297807d0a3614842ab857505960adc62388af0c66010c1e5849f124101f66d481bd1f5e0eb429783df08120ffc0e08581089618cc31b8e37091a05d40fb81710a4a00146c0807d042a00c42f281e68383110c0e082188437086c15a42b78a36156c2ab872905bd0ad634c85f114c5097e12f81228513367c3bd88b10fe1024e237809284eb3e6425a42458d1a28b2110c16b01520caa0e7c1cf02060e6a101c31709990106020841283e7161c72841cd91ea0a2423c417f811a0bca0a2c4cd19d904367548412821313144ff4073848a0af2038c6c70f0d018e0a28336807f15ac661403d895a00f401f8f010e920c7c0f889c31712047c090864908d23d043448e7b0dae16ec2ee84171b02108c12187e4807b3c0418f81f1023e39ec01e403f83e6257201ec4cd0e920c7c0f889c300060be45c4811f082e083c225868f12061bd418d88690849008e34485ec8043108c20b400f805602340118f47001e008403180a100e2103413a89030dea0e1c1a385d91b1215e2010c0231d521bd4481802d001e02347a38401005e167c205884b007a3e64470807311e200fc1388e551c56099c64c80210aa615ba039c03d1f3202340078f470056110c0fb85130fde065c086403d801e062c645400f80e6048c011802b012e0424007801502fe18ba007cf47081600f4221802b001e07dc28983c9077100f60118f47081a01cc01586f5012e048c136803d02ff00541018220807b01cc0018f4708160234200840d1206384c01681cd005e122c246803d0f2504260398f47081600ac0468401081a240c70980230dea00b4001802f02fe0d0c15a81cd04da122c08484a2856b01cc7a3840d088605fc0b18903068e065c01581f70a260bf420583b882ff01cc7a3840b011a103401186f5005a00bc1bf817e84db0234152417f811a23c46c882a480e73d1c011808d081a05fc37a82a4804719a403985911e76008c715802d1c7600c41338c9a804702340558031004609b2102c205056901ce15b81970062163c2c6808d00561fbc17e80730fc90ade018808d015601cc13642758b7a09d42058f4084bf096c3fe81f10626068208cc25f0231023e041808e82b710e40ad42a784be1c0213ec43904f9091612282be84bf004c12f407d8c0e0e9a03cc07900f901162bf8044824f004c09342a580060fc2128c251118106562898194854707c46a9429983e23eba149c37f005a0df2011c023011a21c20bfc03102fd0a2e225829284db172c403425394c20a6451c4243800609067d3899283bf000c3ff41a18006)) (q (ReplayFast.packedGroup 6 0xc9c297808d0b02153c4918f970c1a0a0c07382731aea005c02980c311b5022600380011c2a08b4031808d01121ebc05180130232027c1c540a3896a36943f2409f860225ea044c001000e38542978e37045a018c02980818006001c3f283ff019a102408a4063813e131c7788007010226ac0298001011a028c206892307fe10243068f9711c6136c044878506fe018c07a80ae811300047cb8e99011204840cd40a3800e31ea04fc0070c0e0202044ce99043a05c2040c4cf010202340ba4081800e01ee26781b70e3a33b2032c00108721a0c03283a110621c442c1875d02aa16242d74079921224e42b5893c80e708b417d406583e610fc418406384260e1a02fc08d132606044354057800e1e22000c057095a1e1c03d80571cbe015c3c38059000203846ba83e50f05015e3c3836d00021e1c02b805901c20374072806303620c34159816107fe017c303878700b2037407280630362130c02b831101c20c3400082b302c20a7c032817308de1cec1378e8f01862d0c19c84f3003e0222031c78700ae01640318dd700be181c03184c30146037400088e30f0e3a3c072807301a631ec0e68221052501ce30384c30f0e3a3c000805700b2037407280730202273c040807905e20ff424583870511020607280dd0f0e3a3c471807302020004070809f0e0e0ac40e18da680c7017c05186070f0e3a3c000805700b2038406e80e5045e1a1403180810a020ff4039816902021c1a040c4c700021e1c02b805901c203740728e0b046a0ff4040406380be028c303822f0d0a131c3c38e8f00ae016407080dd01ca357403980a90996018a054c4990b9e073a039c38700e5018e03183871359028e02f86070f0e3a3c05180a901260a4c0fd835b193502a606e800111c61e1c072816b06921aa428b869a8147000402f873b11c61e1c74780e10b56024c22282e50146027c1ff83a912b9028e14982671099019e472811113d5017e046806700260414033800300be354c4cb886b018a257204fc0010f0e038406e80e502d602a438340859aa6000c4ce886f018a27fa033c085053219743c3805f1aa61114000805700b20234033840907fe01f449180a303aa20ac5de8295118d019e070800100be021403383a91329019e14c865d1aa6000407080c30be22e94267846f013e151462080670146331c3c186fc8147321c3c3800100ae016420483ff197a075441580a301fd027e2f8800101c202344c9815101462092042c08d01c2000402f8085088a027c06b82e5014617c464f86ad0ec1028e05184cc813f0234070800100be02143d7809f0a8a395c3c1409f81c20004222805f011a02144438a5705ca027c051c1891161027e26683bd14d502160a88a13190d01fe4bd879f0b66265203dc36d0c0d018e009808d099e3a3c1c74001813e039406e878700b2015c0298b430186007c0318003002601ec03f83bb0e421a94045800100ca05cc00a823d027204040b58345066e357c26384cd1d1e176a03fc78700f60234031801308de028a03dc08d00c6027c07280dd01c21e1c02c805700fe0ff40298b4300f611bc1158607017202145f740b98f0e016406e815e80f7004c001801f011a030c1dd87210d4a022c000806502e6005409c810306a2137428082a3071d018e04f801f01ca0374070878700b2015c03f83fd00a62d0c061806307761c84352807b017232e46618ca71dea08ac2f8860706ba05fc56e856b14f502e603d844507a60f9464f8d990d3501ee07280dd0f0e016422289a70ef20c52031c0dd0f0e016423780b900c6057c50640638f0e0374072810300c601ec4e740b988de03743c3805902be223a051c1a5099d027e222878700b2038406e80e5013e000c051409f8f0e111402c80e101ba039404f80a3974213cc1f28779062a2e7204fc0e100a602343c3822b01ca037402c805700fe1114009809f01460c540d28bad0c4e09da051c6071cbe2f1a04fc1a70efe0f9418a8bc880ff11140298417013e01fc34984d30c41027e222841700fe1a4c00a81031e1d02665ca8c8502f21172049c08d00260e2a042c46f0006069c35b8d3e80eb00b46a9885b1f91016e3b3822c80a318640b6404f8296044c08b88d480931e64306404184d6042201ec07514dd00265308833001228e4129898713ea228441981dd06c23834388875d0e1a1d54220830100a20344042802d0c5a2992004c8331142002404980410242228453088ed13ea044401e80f3060a0bbc4998a111d0a26fc18e858702de27d447688a102221b8c3598a5d0256087c0a440418012048441988a10126298447689f5022200f4079830505de24cc50888b11d0a07e44df831d00a2110406a403d82220c6401e89328013078402081e1075e298410b8009114200b4532804f088215244fa8987060a088c32b40419a4e0ecc0c787e2807b002402782488017048402d80f28013053c13f4007800e00f4005813301321af4020803d0016003c004404180920264051803d00162ebc003857b0aea0c7c020809f023a0f1c743409f8b3204dc2548d83009a1dc404f8c5080830124051831f0132002c01e80070af6385404684cd099e13ec05c8e4f1e26082412c804081731334267845500810126051800b009200f204cc0a3001600f4003857b0aea101c00480990d1e01f455a84cd1e2e) (ReplayFast.packedGroup 6 0xe1c127834713260d6c361401780aa1e1c74780110002037c06c8095013a32c40bb89cf0372040c00b8c670e760fd431884050162122c63d8367043a011a02ac787002e000402a8ca30022111c0ae807080ab014c0dc80110002111c3e484cd099e12540ae888700aa3ebc09286610c621014245405583c609f2029c00100a5007e0308d13003e3aa45dc401f80c633ec64b8cff00c2344c001803f00be020c00f80cb00d2104c04580c70d3e35ec6b68c5700da107402a8cf680c7325c0308d13080e100c5dc8d0f0006023c780810e80c3325c00180490ad21b0c4c9405f9f321eb202acd6d0e9a000c078806d04ba106c5118c32806b0154007803f011a018474d8d89004e062405e805d00be0b2437a80350f42133445b8539082e2c0c212405f807e02340308e9b1b12009c0c480bd1c32125c1e2805f031604f415284f280bf0234030803f1d3636240138189017a0cb402e8035092e0f140408ced0a72133c45b8b03090211bc15780f3054a026202bcd190091015601f8f7e80a70044658404f98de0a2a024c03f0b79011e1c38c94807f395c01f8007009214bc00783d5008e21540018409031622fc02781791c6e2502027cb5507d20eda024c03f1e95011e3f2803f9c2a00fc0038a230f1100fe01f8189007e015c3c3403f8886001c0238b650afa1eb401f87ea808f163c2be8007088638bc1c3803f83161a5a009c1ff06fd00460098010803b0004075818918de06e200bc0011a390046000801101d602340018993067207c40f189ab13ba235c13e8e5f05a602142a28ce31a5e13343c9843b04ed004600b80310246000400e803f144602d43948407002e000400e8123007e288c05a8031149e0244761820700220a9c001808d1326169c0238c31019a04fc01587bf12a1011e09188e1007f0a5c116401d802e00047a5401780220364001808d1326000404980951c2205dc0938e5712a10046008809d03e2000c0918059008e26ac72f82990cbe19dc1258095101a22fc046886b03a6259c13b899514262efa008c0010b86078c056828303e2048c07789ab0006397c14c865f045a288c04d8dff113a0f72005c0eb0003019c02f80010022018c416803f001613e4039868500ed002e02f8067011a004445481db00c6264c4fe8361073a1c3c3598445007e000453084bd022e12cc39a814d14d204a402a8a17127203a4046800b17761c52008c445007e005c032801100f61a1400e84c71de21cec119861b0e2a0a74016812101e6013c0c2401d807e005c03d87b3043e33b4069829c8023005c0298001003a005c0008011009201fc00b800100221784029803f0d0a38fc07482e900ca019c341844500be0b9c03b877109fe15b416787130d8201e40f68bb51efa083203fc01700020044029803f0d0a0ba403280670d06111402f808d05a201dc27f840b0ada0b3c38986c100f23d6c09889e480f3048426f803f0c36043c422804f028e27d44768157114101de029803f002e0662032c03f002e014c27c806500f201ce00b805300020072032c03f09f2111402f801700a6000421c809f00ca01cc2b6807f0102022403b80a88113105c0a88089059a2e32054c053002e00fc04f8ced00ca020427c846f00be18a40008401190a322458e8c7d0036374438f874309d2134464084950f55022620b869302a10206739814480ff397c03f40798d0a0662033c05f007e005c029808d148a01e4039844509f2019c071811f082e0204044809f804a1c72044ca3709f225ec0a883d90d262e3452382cd04d22902040c01700f200fc27c807300a6000432485db0039019e00b889700e6019c0874079807e00b400b8897147204844f581170002017c5044073805a00fa032c03f0d0a005c029802d09f21f1202fc08d002e059a01fc0170392005c0298001011a00fc174806500be01e414e8a45088a0b940394079802e292202fc03f00f20c04500807903b6019401f836900c6111402f4079807e005c14e844500ca00fc17482e500a60004456806300e715ac29a4065807e019400b897a80cb394c4ae4063811a0b6202fc56b00c900fe00080731f2e183400b808d088a020401f87e5096a288c02f8579070e0dfc0fe827b0636091c008405f8282005c000813b060d00fe0408063002e00fc4cb836512f500fe21c8017011a264c00080730c1a018c2bc83870f0a04b4059875f130e253443581170b0e056402f899512f606bc094874b12ce0c5c01f4073852e01ca031c08d00c6111400087e51446050409d8078810300044164073802e027412a4063802e075c21c808d088a0a1c4f5403f8a92242200bc2a103e2000401f822d03c601cc3068f970506288c3f281f1000201cc30681e31f2e0a0c01f822d1446014c29a800303c60004039860d1f2e0a0c0f8803f045a288c7d7865f01ce04bc061885507aa08dc13b84cd113a0b8c38a843b1bfe3adc193801704a22c4201fcd530002018c0978053011a24e4091890901021e6c01f885e810324ec48e8309105901ce0718001088a02740f880730006048c45f895d045a21ac08882c080e707c40978001105a1f9451182e500e5018e0a082170002373c0d5821080a7001c0008e15045a014c2228a2310a9014e00080071c2a14bc71b822d00c6014c04080070112354c545800100c63aa40f1812d070a))) (q (q (ReplayFast.packedGroup 6 0x3dc392804b010d002601384850fca00ac019841b07fa007c3fb891b0002001c001852b003a15441f9823b07d21a742a18b2700122c6a019c4851d7500c60c8818d0043000420c80210061009614285870dca0094130402f80062572016c003004500a6112853c8007000c00b402583f2014a002c005009d008e00289928033001401d4015800a00a2008c005008d003627c800108d200dc016800d1a12121c00f81ad002200542ed831f1ae2246200ac005005a047c00084190032011c10780228023000427c800d090e342400f81ad08d200d401680110d1236a419f811f037a380c2558c7b099900460068d09005a13e42438001003e10640d680351c6e145408f8dd900220fec21380fa801b00dc0168025001a0052012c005008e005a00ac0050072212427c80010832009424a84c3002a005c0028001005a00cc2b0881d005d009601c884900020094266403989f212040168936806f000447940358002001427786890076005a019c0050006046445f87af126a3ef2018c005002900ae0028038800f330c0138588800b001c013800502461f92002c02b000a012422180070d4e0f22015c00703dd00761f48b22800f001c00bc027168d001e0038027045a015c03540138d56061a003c031000e0074009400983d617143624007807e1bd2000c03f002e20f44918007000200ac004812300a6288c7368245020a02fc07640099e02005c0198cb1007e10244918001000e00ac30380091b0e125402983cb000a213a004c84b09160022019c027100500ae000802b007e005c4918273085602fc028803f0006264c01a80290a8a34ca015c001002e00fc003802b00a6288c019807d0d2200f40038053007e151c297889900a900ce00080070056014c51180170a5e00cc01b403d8a5e00de01f85810d960cea019c4090002001c01580531b0e14bc71b84488057005c01f883d124603b4003836f002e00fc000889f1246001c3c3878d024600ac17d882c8003000400189a6800300fc4c980070002269c0918053040200f2000c03f000e00cc01c800100a6071a000c017007e248c000852f0d9500ce01f80171246001c091803100a6016c000c03f000224940204017800e031c2bb857f00b237b4016803f00a600cc0018031132622fc01b805d009a39b402184eb06d601143448f01002e1514754817b051d017601f80150fad00de01f8033000e37b402985770afe00dc026805b802a347201bc037006213ac1b5868900750136018803f000e00040208281020900ce01387e5007e00e40038ded00a6031c2bb857f00b239b429f84eb10c6149402d8233006601340f480c91b0e1f32026c5770afe001c6f680531cda218c01680c7007e00e402d80330a7e0134028840d08c238dc38489ad1a12234a02dc429085a043202cc00704c9015600380531d86001c02980f91cd9014e013822c80a3009c40340018b3602fc000400f898233b2000c001001d013e000804e808f00040e0404180020672004c001001100f60008fa68077000405d403980020a2a01ac00103bd00be000824280530004053401f800200ba00cc0010ead005e000841e802300040f2400b8ff6000600082970015000600c8029002e0004545801101a61c7200bc01115160a72000c017006a2d3c029800107d6007a01aca8b0fd500460298011002e0f8c58e4027806a331401a8017004e017401c83d3194900d6013801700ba00e468e80171e9e00d40c4828d002e3d3c01a8242805722c46be84cc803b00fc74e40158002112a009c08d020e0a92007c03f0339003600c802b1b9a145c006800f1f32144c3f780a110b61c5c03780130b6207941024013874a1f9425a80130f1a0ae405040138fca201c0da84b4801f0034007801903810036754800f0026003467a81a719e50036009882d0026321c00683e10029004e00c8013001a373c113805a802b361465840139b9e006401587ef005e003c116804700a2004c01e80150816201a00ac17d002a08746604015891a122c6c387e48027025c00c802b001e00bc6e7804700a2067c425822d0fde065c01d80150026349c1ba88570cbe0104425880d0ef6122c45084cf0285004e00c802b001e00bc6e7804700a208b43f78293003a08046b482ab1caa004c1a4401d910e028c00e4051845a000c028819f012e01543fe87230232080417782ad0f6901560018d2706ea215c32f8277101a08043bd89d103be122c2658309114101460188003132602847b38fa6808f373428b85131b9e3aa400c802b0fde00bc007802d014200f438b804700aa32c402881a280ab00b403780ab045a102c7a084691ece085402a85b105b602da02ac68900ea033a028c019005a00ac0508051007a216c6e685171d5200bc6a58cb108d6000c4a88c17186a2282023c02d00a2216c21c8d4b08d608e45068cc714c2168466240198002005c023801901d60a5c6a9829d0d2d0066023800100321a243f981ca8033000400b80eb052e00ac0238dcd1b9e08b414985150402081c30d8f330031011e00b800101d6036c023801715c1011e00b800103c6082c00540298002005c6de401d8052228450382ef13d1002e00580179f3200440008cb100aa1cec0dc80010c6201540ad8c6711c631ec0dc83f7000202d470880171ee201543c38e8f00b2023400e8d751b92) (ReplayFast.packedGroup 3 0xbbc0798111117e34944f783751315004e001886b005a000c00a8285004a0294009400f8612003a003c019132a265c003837b117d007e4cb80d312cd0076011886b06be265200bc123002d006600c80168013009c25a4005800a002200dce850011001e0888309000d0026001894c800f33b407980019e02001c242801f083206b400080091736009c0354007800e0004004c027045a3a22000c0110001001e6b8891b004e01ac06680431cda14fc3c6849b047e098c01881208003007c013800100421f92000c027100e121448d801f004e000400380030fee1f9401583fd083600cc0048b2b18e632d4653801b03d6)) (q (ReplayFast.packedGroup 2 0x4a42eb83b5001a261a003c005000200bc001800710d5001600180190632349c000802f10d6265c006825705de007a000c00500220004004400580020014001802f10d6003c4ca40058c0e000600c800100220c4c00980290009004e00c800300020c6400e4001803200bc000801300360064001886b12ce) (ReplayFast.packedGroup 1 0xc00580170006001472f8019005a000c0038313000a0004017886b132e26544b381d90cfe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27563 : (runProg 6 (evenMask 217) (s27563,get4 s27563 0) p27563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h36 h48 h58 h76 h82 h86 h88 h90 h98 h100 h102 h112 h116 h122
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s27563 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4798 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z948,(R (R (R Z5583 u48 48) u90 90) u112 112),Z948,Z948⟩,⟨(R u102 Z1954 102),Z7116,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨Z244,(R (R Z4974 u76 76) u90 90),Z244,Z244⟩,⟨Z1190,Z5978,Z1190,Z1190⟩,⟨Z2166,(R Z7506 u88 88),Z2166,Z2166⟩,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z446 65),(R (R Z5194 u86 86) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1406,(R (R Z6747 u58 58) u122 122),Z1406,Z1406⟩,⟨(R Z2397 u112 112),Z7716,(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3591⟩,⟨⟨Z694,(R Z5372 u86 86),Z694,Z694⟩,⟨(R Z1549 u90 90),Z6896,(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R Z2801 u86 86),Z3880⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4836,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z991 u18 18),(R (R Z5659 u48 48) u112 112),(R Z991 u18 18),(R Z991 u18 18)⟩,⟨Z2002,(R Z7167 u116 116),Z2002,Z2002⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z294 u86 86),(R (R (R Z5038 u48 48) u76 76) u112 112),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1208,(R Z6338 u116 116),Z1208,Z1208⟩,⟨Z2230,(R Z7535 u88 88),Z2230,Z2230⟩,Z3373⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5234 u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6797 u88 88),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2534 113),Z7789,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3641⟩,⟨⟨Z718,(R Z5419 u90 90),Z718,Z718⟩,⟨Z1630,(R (R Z6956 u88 88) u116 116),Z1630,Z1630⟩,Z2871,(R (R (R Z4408 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4901,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5739 u48 48) u112 112),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u36 Z2049 36),(R (R Z7408 u88 88) u116 116),(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z3223⟩,⟨⟨Z349,(R Z5085 u86 86),Z349,Z349⟩,⟨Z1300,Z6486,Z1300,Z1300⟩,⟨(R u36 Z2262 36),(R (R (R Z7563 u58 58) u88 88) u122 122),(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3456⟩,⟨⟨Z580,Z5311,Z580,Z580⟩,⟨Z1494,Z6831,Z1494,Z1494⟩,⟨(R Z2645 u116 116),(R (R Z7848 u58 58) u122 122),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3745⟩,⟨⟨(R u79 Z745 79),Z5491,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1809,(R (R Z7008 u58 58) u122 122),Z1809,Z1809⟩,(R (R Z2911 u88 88) u116 116),(R (R (R Z4747 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4937 u76 76) u86 86),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1154,(R (R Z5847 u48 48) u112 112),Z1154,Z1154⟩,⟨Z2122,(R Z7471 u116 116),Z2122,Z2122⟩,(R u127 Z3250 127)⟩,⟨⟨Z392,Z5135,Z392,Z392⟩,⟨Z1389,Z6724,Z1389,Z1389⟩,⟨Z2354,Z7668,Z2354,Z2354⟩,Z3538⟩,⟨⟨(R u79 Z646 79),(R (R Z5339 u86 86) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1511,Z6864,Z1511,Z1511⟩,(R u113 Z2739 113),Z3831⟩,⟨⟨(R u79 Z787 79),(R Z5525 u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 (R u34 Z1830 34) 36),(R Z7083 u88 88),(R u36 (R u34 Z1830 34) 36),(R u36 (R u34 Z1830 34) 36)⟩,(R u127 Z3051 127),Z4776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4806,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z952,(R (R Z5604 u48 48) u112 112),Z952,Z952⟩,⟨(R u102 Z1964 102),(R (R Z7127 u58 58) u122 122),(R u102 Z1964 102),(R u102 Z1964 102)⟩,(R Z3122 u116 116)⟩,⟨⟨(R Z269 u38 38),(R (R Z4978 u76 76) u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1194,Z6014,Z1194,Z1194⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z7510 u88 88),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5204 u48 48) u86 86) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1410,(R (R Z6778 u58 58) u122 122),Z1410,Z1410⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7724 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3613⟩,⟨⟨Z702,(R Z5400 u86 86),Z702,Z702⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6932 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u63 Z2826 63),Z3885⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4855 u48 48) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1004,Z5691,Z1004,Z1004⟩,⟨Z2009,(R (R Z7172 u58 58) u122 122),Z2009,Z2009⟩,Z3177⟩,⟨⟨(R u15 Z315 15),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1260,(R (R Z6390 u88 88) u116 116),Z1260,Z1260⟩,⟨Z2240,(R Z7547 u88 88),Z2240,Z2240⟩,Z3394⟩,⟨⟨(R u15 Z518 15),Z5261,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1452,(R Z6801 u88 88),Z1452,Z1452⟩,⟨(R u49 Z2542 49),(R (R (R Z7795 u58 58) u116 116) u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3668⟩,⟨⟨Z722,Z5432,Z722,Z722⟩,⟨Z1648,Z6973,Z1648,Z1648⟩,Z2878,(R (R Z4696 u48 48) u112 112)⟩⟩,⟨⟨⟨Z146,(R Z4910 u76 76),Z146,Z146⟩,⟨Z1079,(R (R Z5749 u48 48) u112 112),Z1079,Z1079⟩,⟨(R u102 Z2072 102),(R (R Z7422 u58 58) u122 122),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R Z3228 u122 122)⟩,⟨⟨Z365,Z5091,Z365,Z365⟩,⟨(R (R Z1314 u18 18) u58 58),(R (R Z6600 u58 58) u122 122),(R (R Z1314 u18 18) u58 58),(R (R Z1314 u18 18) u58 58)⟩,⟨(R (R Z2291 u76 76) u112 112),(R (R Z7577 u58 58) u122 122),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3465⟩,⟨⟨Z587,(R Z5316 u86 86),Z587,Z587⟩,⟨Z1499,Z6835,Z1499,Z1499⟩,(R u36 Z2666 36),Z3773⟩,⟨⟨(R u79 Z751 79),(R (R Z5503 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1814 u100 100),Z7029,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u113 Z2953 113),(R Z4752 u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4945 u76 76) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1174,(R (R Z5857 u48 48) u112 112),Z1174,Z1174⟩,⟨Z2133,(R Z7486 u116 116),Z2133,Z2133⟩,(R u127 Z3254 127)⟩,⟨⟨Z401,Z5146,Z401,Z401⟩,⟨Z1394,Z6729,Z1394,Z1394⟩,⟨(R (R Z2369 u38 38) u48 48),(R (R Z7677 u58 58) u122 122),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,Z3546⟩,⟨⟨(R u79 Z657 79),(R Z5349 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1515,(R Z6875 u116 116),Z1515,Z1515⟩,Z2753,Z3859⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5535 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 (R u34 Z1834 34) 36),(R Z7091 u88 88),(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,(R u127 Z3062 127),Z4782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4813 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z966 u81 81),(R (R Z5634 u48 48) u112 112),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 (R Z1971 u98 98) 102),Z7154,(R u102 (R Z1971 u98 98) 102),(R u102 (R Z1971 u98 98) 102)⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z273 u38 38),(R Z4989 u76 76),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1198,(R (R Z6028 u58 58) u122 122),Z1198,Z1198⟩,⟨Z2212,(R Z7515 u88 88),Z2212,Z2212⟩,(R Z3316 u112 112)⟩,⟨⟨Z471,Z5211,Z471,Z471⟩,⟨Z1414,Z6784,Z1414,Z1414⟩,⟨(R u49 (R Z2524 u33 33) 49),(R (R Z7729 u58 58) u122 122),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,Z3617⟩,⟨⟨Z708,(R (R (R Z5408 u48 48) u86 86) u112 112),Z708,Z708⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6943 u116 116),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u127 Z2841 127),Z4132⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4879 u48 48) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1025,(R (R Z5702 u48 48) u112 112),Z1025,Z1025⟩,⟨Z2025,(R Z7340 u116 116),Z2025,Z2025⟩,Z3201⟩,⟨⟨(R u79 Z331 79),(R Z5057 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z6438 u116 116),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2245,(R (R (R Z7551 u58 58) u88 88) u122 122),Z2245,Z2245⟩,Z3433⟩,⟨⟨(R u79 Z551 79),Z5267,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1478,(R (R Z6817 u58 58) u122 122),Z1478,Z1478⟩,⟨Z2594,Z7825,Z2594,Z2594⟩,Z3688⟩,⟨⟨(R u15 Z728 15),(R (R Z5450 u48 48) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1656 u88 88),(R (R Z6981 u58 58) u122 122),(R Z1656 u88 88),(R Z1656 u88 88)⟩,Z2883,(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4921 u76 76) u86 86),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1086,(R (R Z5824 u48 48) u112 112),Z1086,Z1086⟩,⟨(R Z2108 u33 33),Z7432,(R Z2108 u33 33),(R Z2108 u33 33)⟩,(R u63 Z3234 63)⟩,⟨⟨Z376,(R Z5104 u90 90),Z376,Z376⟩,⟨Z1369,(R (R (R Z6708 u58 58) u116 116) u122 122),Z1369,Z1369⟩,⟨Z2300,(R (R Z7617 u58 58) u122 122),Z2300,Z2300⟩,Z3510⟩,⟨⟨Z591,(R Z5325 u86 86),Z591,Z591⟩,⟨Z1503,Z6849,Z1503,Z1503⟩,(R u49 Z2706 49),Z3811⟩,⟨⟨Z758,Z5507,Z758,Z758⟩,⟨(R u36 (R u34 Z1820 34) 36),(R (R (R Z7035 u58 58) u116 116) u122 122),(R u36 (R u34 Z1820 34) 36),(R u36 (R u34 Z1820 34) 36)⟩,(R Z2961 u122 122),Z4761⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4952 u76 76) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1180 u88 88),(R (R Z5863 u48 48) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u34 Z2138 34),(R Z7490 u88 88),(R u34 Z2138 34),(R u34 Z2138 34)⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z405 u88 88),Z5177,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1398,Z6736,Z1398,Z1398⟩,⟨Z2381,(R Z7685 u116 116),Z2381,Z2381⟩,Z3564⟩,⟨⟨Z669,(R (R (R Z5359 u48 48) u86 86) u112 112),Z669,Z669⟩,⟨Z1519,(R (R Z6880 u58 58) u122 122),Z1519,Z1519⟩,(R Z2776 u38 38),Z3864⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R Z5541 u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨Z1871,(R (R Z7106 u58 58) u122 122),Z1871,Z1871⟩,Z3091,(R Z4786 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4823 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z976,(R (R Z5648 u48 48) u112 112),Z976,Z976⟩,⟨(R u102 (R Z1976 u98 98) 102),(R (R Z7162 u58 58) u122 122),(R u102 (R Z1976 u98 98) 102),(R u102 (R Z1976 u98 98) 102)⟩,(R u127 Z3153 127)⟩,⟨⟨Z284,(R Z5009 u76 76),Z284,Z284⟩,⟨Z1202,(R (R Z6098 u58 58) u122 122),Z1202,Z1202⟩,⟨Z2219,(R Z7520 u88 88),Z2219,Z2219⟩,Z3323⟩,⟨⟨Z478,(R Z5222 u90 90),Z478,Z478⟩,⟨Z1438,Z6791,Z1438,Z1438⟩,⟨(R u113 Z2528 113),Z7777,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3632⟩,⟨⟨Z714,(R Z5415 u86 86),Z714,Z714⟩,⟨Z1606,(R Z6950 u88 88),Z1606,Z1606⟩,(R u127 Z2850 127),(R Z4316 u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4894 u48 48) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1063,(R (R Z5734 u48 48) u112 112),Z1063,Z1063⟩,⟨Z2030,(R Z7399 u88 88),Z2030,Z2030⟩,Z3213⟩,⟨⟨(R u79 Z341 79),(R (R Z5074 u86 86) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1287 u81 81),Z6458,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2252,(R (R Z7558 u88 88) u116 116),Z2252,Z2252⟩,Z3445⟩,⟨⟨(R Z562 u76 76),(R (R Z5307 u48 48) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1482,Z6824,Z1482,Z1482⟩,⟨(R u113 Z2633 113),(R (R (R Z7841 u58 58) u116 116) u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3716⟩,⟨⟨(R u15 Z741 15),Z5461,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6989 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2899,(R (R Z4737 u76 76) u90 90)⟩⟩,⟨⟨⟨Z179,(R (R (R Z4933 u48 48) u76 76) u112 112),Z179,Z179⟩,⟨Z1096,(R (R Z5834 u48 48) u112 112),Z1096,Z1096⟩,⟨Z2115,Z7442,Z2115,Z2115⟩,(R u63 Z3241 63)⟩,⟨⟨Z380,Z5116,Z380,Z380⟩,⟨Z1376,Z6716,Z1376,Z1376⟩,⟨Z2344,(R Z7640 u116 116),Z2344,Z2344⟩,Z3519⟩,⟨⟨(R u15 Z622 15),(R (R Z5329 u86 86) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1507,Z6854,Z1507,Z1507⟩,(R u113 Z2731 113),Z3827⟩,⟨⟨(R u15 Z763 15),(R Z5518 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1826 36),Z7071,(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u63 Z3037 63),(R Z4768 u86 86)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4963 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1186,(R (R Z5870 u48 48) u112 112),Z1186,Z1186⟩,⟨Z2149,(R Z7501 u88 88),Z2149,Z2149⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z434 65),(R (R Z5188 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1402,Z6743,Z1402,Z1402⟩,⟨(R u102 Z2391 102),Z7703,(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3575⟩,⟨⟨Z689,(R Z5366 u86 86),Z689,Z689⟩,⟨Z1536,(R Z6887 u88 88),Z1536,Z1536⟩,Z2790,Z3874⟩,⟨⟨Z917,(R Z5571 u90 90),Z917,Z917⟩,⟨(R u102 Z1906 102),Z7112,(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z3096,(R Z4792 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R Z4799 u90 90),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z949,(R Z5585 u90 90),Z949,Z949⟩,⟨(R u102 Z1958 102),(R (R Z7117 u58 58) u122 122),(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨Z247,(R (R (R (R Z4975 u48 48) u76 76) u90 90) u112 112),Z247,Z247⟩,⟨Z1191,Z5986,Z1191,Z1191⟩,⟨Z2169,(R Z7507 u88 88),Z2169,Z2169⟩,(R u63 Z3273 63)⟩,⟨⟨(R u65 Z447 65),(R Z5197 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,Z6767,Z1407,Z1407⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7717 u58 58) u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3593⟩,⟨⟨Z695,(R (R (R Z5393 u48 48) u86 86) u112 112),Z695,Z695⟩,⟨(R Z1550 u86 86),(R Z6898 u116 116),(R Z1550 u86 86),(R Z1550 u86 86)⟩,Z2806,Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4845 u48 48) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z996 u18 18),Z5660,(R Z996 u18 18),(R Z996 u18 18)⟩,⟨Z2004,(R (R Z7169 u58 58) u122 122),Z2004,Z2004⟩,(R u127 Z3165 127)⟩,⟨⟨Z300,(R Z5040 u76 76),Z300,Z300⟩,⟨Z1235,(R (R Z6346 u58 58) u122 122),Z1235,Z1235⟩,⟨Z2236,(R (R Z7536 u88 88) u116 116),Z2236,Z2236⟩,Z3378⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5236,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1445 u76 76),(R Z6798 u88 88),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u113 Z2537 113),(R Z7791 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3658⟩,⟨⟨Z719,(R Z5420 u90 90),Z719,Z719⟩,⟨Z1631,(R Z6957 u88 88),Z1631,Z1631⟩,Z2872,(R (R Z4456 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4902,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5743 u48 48) u112 112),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u102 Z2059 102),(R Z7409 u88 88),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R Z3224 u122 122)⟩,⟨⟨Z353,(R Z5086 u86 86),Z353,Z353⟩,⟨(R Z1309 u18 18),(R Z6522 u116 116),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2271,(R (R Z7564 u88 88) u116 116),Z2271,Z2271⟩,Z3458⟩,⟨⟨Z581,(R (R Z5313 u86 86) u90 90),Z581,Z581⟩,⟨Z1495,Z6832,Z1495,Z1495⟩,⟨(R u36 Z2653 36),(R (R (R Z7850 u58 58) u116 116) u122 122),(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3746⟩,⟨⟨(R u79 Z747 79),Z5492,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1811,Z7018,Z1811,Z1811⟩,Z2912,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R (R Z4938 u76 76) u86 86) u90 90),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1167,(R (R Z5848 u48 48) u112 112),Z1167,Z1167⟩,⟨Z2125,(R Z7480 u116 116),Z2125,Z2125⟩,(R u127 Z3251 127)⟩,⟨⟨Z394,Z5141,Z394,Z394⟩,⟨Z1390,Z6726,Z1390,Z1390⟩,⟨Z2355,(R Z7670 u116 116),Z2355,Z2355⟩,Z3539⟩,⟨⟨(R u79 Z647 79),(R Z5341 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1512,(R Z6866 u116 116),Z1512,Z1512⟩,(R u113 Z2743 113),Z3832⟩,⟨⟨(R u79 Z792 79),(R (R (R Z5528 u48 48) u90 90) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 (R u34 Z1831 34) 36),(R Z7084 u88 88),(R u36 (R u34 Z1831 34) 36),(R u36 (R u34 Z1831 34) 36)⟩,(R u127 Z3056 127),Z4777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4809 u48 48) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z960,Z5605,Z960,Z960⟩,⟨(R u102 Z1965 102),(R Z7142 u116 116),(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨(R Z270 u38 38),(R Z4980 u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1195,(R Z6018 u116 116),Z1195,Z1195⟩,⟨(R (R Z2187 u98 98) u122 122),(R (R (R Z7511 u58 58) u88 88) u122 122),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,(R u127 Z3295 127)⟩,⟨⟨Z455,(R Z5205 u86 86),Z455,Z455⟩,⟨Z1411,(R Z6779 u88 88),Z1411,Z1411⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7725,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3614⟩,⟨⟨Z703,(R Z5401 u86 86),Z703,Z703⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6934,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z2834 127),Z3886⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4856,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1010 82),Z5692,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2010,(R Z7308 u88 88),Z2010,Z2010⟩,Z3197⟩,⟨⟨(R u15 Z318 15),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1273,(R (R (R Z6398 u58 58) u88 88) u122 122),Z1273,Z1273⟩,⟨Z2241,(R Z7548 u88 88),Z2241,Z2241⟩,Z3397⟩,⟨⟨(R u15 Z519 15),(R (R Z5264 u48 48) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1468,(R (R Z6803 u88 88) u116 116),Z1468,Z1468⟩,⟨(R u49 (R u34 Z2544 34) 49),(R (R (R Z7816 u58 58) u116 116) u122 122),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,Z3680⟩,⟨⟨Z723,(R (R Z5439 u48 48) u112 112),Z723,Z723⟩,⟨(R Z1653 u88 88),Z6977,(R Z1653 u88 88),(R Z1653 u88 88)⟩,Z2880,(R (R Z4712 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u36 Z148 36),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z1080,Z5750,Z1080,Z1080⟩,⟨(R (R Z2081 u100 100) u112 112),Z7425,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,(R Z3229 u122 122)⟩,⟨⟨Z369,Z5095,Z369,Z369⟩,⟨Z1343,Z6638,Z1343,Z1343⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z7585 u116 116),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3498⟩,⟨⟨Z588,(R Z5320 u86 86),Z588,Z588⟩,⟨Z1500,(R Z6836 u116 116),Z1500,Z1500⟩,(R u36 Z2667 36),Z3774⟩,⟨⟨(R u79 Z752 79),(R (R Z5504 u48 48) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1815 u100 100),(R (R Z7030 u58 58) u122 122),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u113 Z2955 113),Z4753⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1176 u88 88),(R (R Z5858 u48 48) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2134,(R (R (R Z7487 u58 58) u116 116) u122 122),Z2134,Z2134⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z402 u88 88),(R (R Z5168 u48 48) u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1395,(R (R Z6730 u58 58) u122 122),Z1395,Z1395⟩,⟨(R Z2373 u38 38),(R Z7679 u116 116),(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3551⟩,⟨⟨(R u79 Z658 79),(R Z5350 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1516,Z6876,Z1516,Z1516⟩,Z2768,Z3860⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5538 u48 48) u90 90) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1837 36),(R (R Z7092 u88 88) u116 116),(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u127 Z3063 127),Z4783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4815 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z967 u81 81),Z5636,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 (R Z1972 u98 98) 102),(R Z7155 u116 116),(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,(R u63 Z3140 63)⟩,⟨⟨Z275,(R (R (R Z4998 u48 48) u76 76) u112 112),Z275,Z275⟩,⟨Z1199,Z6054,Z1199,Z1199⟩,⟨Z2214,(R Z7516 u88 88),Z2214,Z2214⟩,Z3317⟩,⟨⟨Z472,Z5215,Z472,Z472⟩,⟨Z1425,Z6786,Z1425,Z1425⟩,⟨(R u113 Z2525 113),(R Z7730 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3618⟩,⟨⟨Z709,(R (R (R Z5412 u48 48) u86 86) u112 112),Z709,Z709⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6944,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z2846 127),(R (R Z4176 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4885 u48 48) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1044,(R (R Z5703 u48 48) u112 112),Z1044,Z1044⟩,⟨Z2027,(R Z7350 u116 116),Z2027,Z2027⟩,(R Z3203 u58 58)⟩,⟨⟨(R u79 Z334 79),Z5058,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z6446 u58 58) u122 122),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2246,(R Z7553 u88 88),Z2246,Z2246⟩,Z3434⟩,⟨⟨(R u79 Z555 79),(R (R Z5294 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1479,Z6818,Z1479,Z1479⟩,⟨(R u49 Z2598 49),(R (R (R Z7831 u58 58) u116 116) u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3697⟩,⟨⟨(R u15 Z731 15),Z5453,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1657 u88 88),Z6983,(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z2884,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4923 u76 76) u90 90),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1090,(R (R Z5828 u48 48) u112 112),Z1090,Z1090⟩,⟨Z2110,(R (R Z7433 u58 58) u122 122),Z2110,Z2110⟩,(R u63 Z3235 63)⟩,⟨⟨Z377,(R Z5108 u90 90),Z377,Z377⟩,⟨Z1370,(R (R Z6710 u58 58) u122 122),Z1370,Z1370⟩,⟨Z2338,(R (R Z7626 u58 58) u122 122),Z2338,Z2338⟩,Z3514⟩,⟨⟨Z618,(R Z5326 u86 86),Z618,Z618⟩,⟨Z1504,Z6851,Z1504,Z1504⟩,(R u49 Z2707 49),Z3813⟩,⟨⟨(R u15 Z759 15),(R Z5510 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 (R u34 Z1821 34) 36),(R (R Z7036 u58 58) u122 122),(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,Z3018,(R (R Z4764 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4953 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1183,(R (R Z5864 u48 48) u112 112),Z1183,Z1183⟩,⟨(R u34 Z2141 34),(R (R Z7498 u88 88) u116 116),(R u34 Z2141 34),(R u34 Z2141 34)⟩,(R u127 Z3261 127)⟩,⟨⟨Z406,(R (R Z5179 u48 48) u112 112),Z406,Z406⟩,⟨Z1399,Z6737,Z1399,Z1399⟩,⟨(R u102 Z2382 102),(R (R (R Z7686 u58 58) u116 116) u122 122),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3566⟩,⟨⟨Z671,(R Z5360 u86 86),Z671,Z671⟩,⟨Z1520,(R Z6881 u116 116),Z1520,Z1520⟩,Z2781,Z3866⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R (R Z5562 u48 48) u90 90) u112 112),(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨(R (R Z1894 u33 33) u38 38),Z7109,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,(R Z3093 u58 58),(R Z4787 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4827,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z977,(R (R Z5649 u48 48) u112 112),Z977,Z977⟩,⟨Z1977,Z7163,Z1977,Z1977⟩,(R u127 Z3154 127)⟩,⟨⟨(R u102 Z286 102),(R Z5010 u76 76),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1203,Z6122,Z1203,Z1203⟩,⟨Z2223,(R (R (R Z7521 u58 58) u88 88) u122 122),Z2223,Z2223⟩,Z3324⟩,⟨⟨Z492,(R Z5224 u90 90),Z492,Z492⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z6793 u88 88),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2530 113),(R Z7779 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3633⟩,⟨⟨Z715,(R Z5416 u86 86),Z715,Z715⟩,⟨Z1617,(R Z6952 u88 88),Z1617,Z1617⟩,(R u127 Z2852 127),(R (R Z4353 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4898 u48 48) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1064,Z5735,Z1064,Z1064⟩,⟨(R u36 Z2036 36),(R Z7400 u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z3217⟩,⟨⟨(R u79 Z343 79),(R Z5077 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1289,Z6466,Z1289,Z1289⟩,⟨(R u36 Z2256 36),(R (R (R Z7560 u58 58) u88 88) u122 122),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3451⟩,⟨⟨Z567,(R (R Z5308 u48 48) u112 112),Z567,Z567⟩,⟨Z1483,(R Z6826 u116 116),Z1483,Z1483⟩,⟨(R u113 Z2634 113),(R (R Z7845 u58 58) u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3719⟩,⟨⟨(R u79 Z742 79),Z5462,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6990,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,(R (R Z2907 u88 88) u116 116),(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4934 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1129,Z5835,Z1129,Z1129⟩,⟨Z2116,(R (R Z7443 u58 58) u122 122),Z2116,Z2116⟩,(R u63 Z3247 63)⟩,⟨⟨Z383,(R (R Z5123 u48 48) u112 112),Z383,Z383⟩,⟨Z1381,(R Z6717 u88 88),Z1381,Z1381⟩,⟨Z2345,(R (R Z7642 u58 58) u122 122),Z2345,Z2345⟩,Z3524⟩,⟨⟨(R u15 Z634 15),(R (R Z5333 u86 86) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1508,(R (R Z6855 u58 58) u122 122),Z1508,Z1508⟩,(R u113 Z2732 113),Z3828⟩,⟨⟨(R u15 Z764 15),(R Z5519 u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1827 36),Z7077,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u127 Z3045 127),Z4769⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4966 u76 76) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1187,(R (R Z5871 u48 48) u112 112),Z1187,Z1187⟩,⟨(R u34 Z2151 34),(R Z7503 u88 88),(R u34 Z2151 34),(R u34 Z2151 34)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z437 65),(R (R Z5189 u48 48) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,Z6744,Z1403,Z1403⟩,⟨(R u102 Z2392 102),(R Z7709 u116 116),(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3578⟩,⟨⟨Z690,(R (R (R Z5369 u48 48) u86 86) u112 112),Z690,Z690⟩,⟨Z1542,Z6889,Z1542,Z1542⟩,(R u102 Z2791 102),Z3875⟩,⟨⟨Z935,(R (R (R Z5577 u48 48) u90 90) u112 112),Z935,Z935⟩,⟨Z1923,Z7113,Z1923,Z1923⟩,(R Z3097 u58 58),(R (R (R Z4795 u48 48) u86 86) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4800,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z950,(R (R Z5594 u48 48) u112 112),Z950,Z950⟩,⟨(R u102 Z1959 102),Z7121,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R Z3120 u122 122)⟩,⟨⟨Z261,(R (R Z4976 u76 76) u90 90),Z261,Z261⟩,⟨Z1192,Z5994,Z1192,Z1192⟩,⟨Z2175,(R Z7508 u88 88),Z2175,Z2175⟩,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z449 65),(R Z5200 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1408,Z6774,Z1408,Z1408⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7720 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3594⟩,⟨⟨Z696,(R Z5395 u86 86),Z696,Z696⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z6900 u58 58) u122 122),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,(R u63 Z2814 63),Z3882⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4851,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z998 82),Z5662,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2006,(R Z7170 u116 116),Z2006,Z2006⟩,(R u127 Z3166 127)⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1236,(R Z6354 u88 88),Z1236,Z1236⟩,⟨Z2237,(R (R (R Z7538 u58 58) u88 88) u122 122),Z2237,Z2237⟩,Z3380⟩,⟨⟨(R Z510 u90 90),Z5245,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z6799 u88 88),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7793 u58 58) u122 122),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3661⟩,⟨⟨Z720,(R (R (R Z5427 u48 48) u90 90) u112 112),Z720,Z720⟩,⟨Z1644,(R (R (R Z6958 u58 58) u88 88) u122 122),Z1644,Z1644⟩,Z2874,(R (R Z4500 u48 48) u112 112)⟩⟩,⟨⟨⟨Z139,(R (R Z4905 u76 76) u86 86),Z139,Z139⟩,⟨(R Z1075 u81 81),(R (R Z5747 u48 48) u112 112),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u102 Z2060 102),(R (R (R Z7410 u58 58) u88 88) u122 122),(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R Z3225 u122 122)⟩,⟨⟨Z356,(R Z5088 u90 90),Z356,Z356⟩,⟨(R (R Z1310 u18 18) u58 58),Z6526,(R (R Z1310 u18 18) u58 58),(R (R Z1310 u18 18) u58 58)⟩,⟨(R (R Z2289 u100 100) u112 112),(R (R (R (R Z7565 u58 58) u88 88) u116 116) u122 122),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,Z3460⟩,⟨⟨Z585,(R Z5314 u86 86),Z585,Z585⟩,⟨Z1496,Z6833,Z1496,Z1496⟩,⟨(R u36 Z2664 36),(R (R Z7851 u58 58) u122 122),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3756⟩,⟨⟨(R u79 Z748 79),(R (R Z5495 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1812 u100 100),(R Z7019 u116 116),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u49 Z2932 49),(R Z4749 u76 76)⟩⟩,⟨⟨⟨Z194,(R (R Z4939 u76 76) u86 86),Z194,Z194⟩,⟨Z1168,(R (R Z5849 u48 48) u112 112),Z1168,Z1168⟩,⟨Z2130,Z7481,Z2130,Z2130⟩,(R u127 Z3252 127)⟩,⟨⟨Z397,(R (R Z5144 u48 48) u112 112),Z397,Z397⟩,⟨Z1392,Z6727,Z1392,Z1392⟩,⟨Z2358,Z7671,Z2358,Z2358⟩,Z3542⟩,⟨⟨(R u79 Z648 79),(R Z5345 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1513,Z6867,Z1513,Z1513⟩,(R u113 Z2744 113),Z3854⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5529 u90 90),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u36 (R u34 Z1832 34) 36),(R Z7089 u88 88),(R u36 (R u34 Z1832 34) 36),(R u36 (R u34 Z1832 34) 36)⟩,(R u127 Z3057 127),(R (R Z4780 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4810,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,Z5606,Z961,Z961⟩,⟨(R u102 Z1966 102),(R (R Z7144 u58 58) u122 122),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u63 Z3126 63)⟩,⟨⟨(R Z271 u38 38),(R (R (R Z4987 u48 48) u76 76) u112 112),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1196,Z6022,Z1196,Z1196⟩,⟨(R (R Z2188 u98 98) u122 122),(R Z7513 u88 88),(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,(R u127 Z3297 127)⟩,⟨⟨Z459,(R Z5206 u86 86),Z459,Z459⟩,⟨Z1412,Z6781,Z1412,Z1412⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7726 u58 58) u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3615⟩,⟨⟨Z704,(R Z5402 u86 86),Z704,Z704⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6935,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z2837 127),(R Z3985 u86 86)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4857,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5698 u48 48) u112 112),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2015,(R (R (R Z7319 u58 58) u88 88) u122 122),Z2015,Z2015⟩,(R Z3199 u58 58)⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1274,Z6402,Z1274,Z1274⟩,⟨Z2242,(R (R Z7549 u88 88) u116 116),Z2242,Z2242⟩,Z3399⟩,⟨⟨(R u15 Z531 15),Z5265,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1470,(R Z6804 u88 88),Z1470,Z1470⟩,⟨(R u49 (R u34 Z2547 34) 49),(R (R Z7822 u58 58) u122 122),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,Z3683⟩,⟨⟨(R u15 Z726 15),Z5440,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1654 u88 88),(R Z6979 u116 116),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2881,(R (R Z4716 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4918 u76 76),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1084,Z5751,Z1084,Z1084⟩,⟨Z2083,Z7429,Z2083,Z2083⟩,(R u63 Z3232 63)⟩,⟨⟨Z370,(R (R Z5098 u48 48) u112 112),Z370,Z370⟩,⟨Z1364,(R (R Z6686 u58 58) u122 122),Z1364,Z1364⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R Z7587 u58 58) u122 122),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,Z3500⟩,⟨⟨Z589,(R (R (R Z5323 u48 48) u86 86) u112 112),Z589,Z589⟩,⟨Z1501,Z6837,Z1501,Z1501⟩,Z2669,Z3794⟩,⟨⟨(R u79 Z754 79),(R (R Z5505 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1817,(R Z7031 u116 116),Z1817,Z1817⟩,(R u113 Z2956 113),(R Z4754 u90 90)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4949 u76 76) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1177 u88 88),(R (R Z5859 u48 48) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2135,(R (R Z7488 u58 58) u122 122),Z2135,Z2135⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z403 u88 88),(R (R Z5174 u48 48) u112 112),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1396,Z6733,Z1396,Z1396⟩,⟨(R u102 Z2379 102),(R (R Z7681 u58 58) u122 122),(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3561⟩,⟨⟨(R u79 Z659 79),(R Z5352 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1517,(R (R Z6877 u58 58) u122 122),Z1517,Z1517⟩,Z2771,Z3861⟩,⟨⟨(R u82 Z906 82),(R Z5539 u90 90),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u36 Z1838 36),(R (R (R Z7094 u58 58) u88 88) u122 122),(R u36 Z1838 36),(R u36 Z1838 36)⟩,Z3068,(R Z4784 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4819 u90 90),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z969 u81 81),(R (R Z5643 u48 48) u112 112),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 (R Z1973 u98 98) 102),Z7156,(R u102 (R Z1973 u98 98) 102),(R u102 (R Z1973 u98 98) 102)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u102 Z277 102),(R Z5005 u76 76),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1200,Z6058,Z1200,Z1200⟩,⟨Z2217,(R Z7518 u88 88),Z2217,Z2217⟩,Z3320⟩,⟨⟨Z473,(R (R Z5218 u48 48) u112 112),Z473,Z473⟩,⟨Z1427,Z6788,Z1427,Z1427⟩,⟨(R u113 Z2526 113),(R (R (R Z7731 u58 58) u116 116) u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3619⟩,⟨⟨Z710,(R (R (R Z5413 u48 48) u86 86) u112 112),Z710,Z710⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6947 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z2847 127),(R (R (R Z4297 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4886,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1046,(R (R Z5704 u48 48) u112 112),Z1046,Z1046⟩,⟨Z2028,(R (R (R Z7396 u58 58) u116 116) u122 122),Z2028,Z2028⟩,Z3211⟩,⟨⟨(R u79 Z335 79),Z5070,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z6447 u58 58) u122 122),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u36 Z2250 36),(R (R Z7554 u88 88) u116 116),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3437⟩,⟨⟨(R u79 Z556 79),Z5295,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1480,Z6820,Z1480,Z1480⟩,⟨(R u49 Z2610 49),(R (R Z7836 u58 58) u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3701⟩,⟨⟨(R u15 Z732 15),Z5457,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6985,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2885,(R (R Z4735 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4924 u76 76),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1091,(R (R Z5832 u48 48) u112 112),Z1091,Z1091⟩,⟨Z2112,Z7436,Z2112,Z2112⟩,(R u63 Z3237 63)⟩,⟨⟨Z378,(R (R (R Z5111 u48 48) u90 90) u112 112),Z378,Z378⟩,⟨Z1371,Z6713,Z1371,Z1371⟩,⟨Z2342,(R (R (R Z7631 u58 58) u116 116) u122 122),Z2342,Z2342⟩,Z3515⟩,⟨⟨(R u15 Z619 15),(R (R Z5327 u86 86) u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1505,Z6852,Z1505,Z1505⟩,(R u49 Z2719 49),Z3823⟩,⟨⟨(R u15 Z760 15),(R Z5514 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 (R u34 Z1822 34) 36),(R Z7054 u88 88),(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,(R u63 Z3024 63),Z4765⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4955 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1184,(R (R Z5865 u48 48) u112 112),Z1184,Z1184⟩,⟨(R u34 Z2145 34),(R Z7499 u88 88),(R u34 Z2145 34),(R u34 Z2145 34)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u1 Z411 1),(R (R Z5183 u48 48) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1400,Z6739,Z1400,Z1400⟩,⟨(R u102 Z2383 102),(R (R Z7687 u58 58) u122 122),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3572⟩,⟨⟨Z678,(R Z5361 u86 86),Z678,Z678⟩,⟨Z1529,(R (R (R Z6882 u58 58) u116 116) u122 122),Z1529,Z1529⟩,(R u102 Z2782 102),Z3868⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R (R Z5568 u48 48) u90 90) u112 112),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u102 Z1899 102),Z7110,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R Z3094 u58 58),(R Z4788 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4834 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,Z5650,Z980,Z980⟩,⟨Z1978,(R Z7164 u116 116),Z1978,Z1978⟩,(R u127 Z3162 127)⟩,⟨⟨(R u102 Z288 102),(R Z5011 u76 76),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1204,(R (R Z6290 u58 58) u122 122),Z1204,Z1204⟩,⟨Z2224,(R Z7532 u88 88),Z2224,Z2224⟩,Z3326⟩,⟨⟨Z503,(R (R (R Z5231 u48 48) u90 90) u112 112),Z503,Z503⟩,⟨(R Z1442 u90 90),(R Z6794 u88 88),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2531 113),(R (R Z7781 u58 58) u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3635⟩,⟨⟨Z716,(R Z5417 u86 86),Z716,Z716⟩,⟨Z1627,(R Z6954 u88 88),Z1627,Z1627⟩,Z2855,(R (R Z4356 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4899 u48 48) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5736,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u36 Z2037 36),(R Z7403 u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,Z3218⟩,⟨⟨(R u79 Z344 79),(R Z5081 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1291,Z6478,Z1291,Z1291⟩,⟨(R u36 Z2257 36),(R (R Z7561 u88 88) u116 116),(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3452⟩,⟨⟨Z576,(R (R Z5309 u48 48) u112 112),Z576,Z576⟩,⟨Z1491,Z6827,Z1491,Z1491⟩,⟨(R u113 Z2635 113),(R Z7846 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3722⟩,⟨⟨(R u79 Z743 79),(R (R Z5484 u48 48) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1770 36),(R (R Z6991 u58 58) u122 122),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R (R Z2908 u88 88) u116 116),(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4935 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1130,(R (R Z5839 u48 48) u112 112),Z1130,Z1130⟩,⟨Z2119,(R Z7458 u116 116),Z2119,Z2119⟩,(R u127 Z3248 127)⟩,⟨⟨Z386,Z5125,Z386,Z386⟩,⟨Z1382,Z6719,Z1382,Z1382⟩,⟨Z2347,Z7653,Z2347,Z2347⟩,Z3525⟩,⟨⟨Z643,(R (R (R (R Z5336 u48 48) u86 86) u90 90) u112 112),Z643,Z643⟩,⟨Z1509,Z6858,Z1509,Z1509⟩,(R u113 Z2733 113),Z3829⟩,⟨⟨(R u15 Z766 15),(R Z5520 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1828 36),(R Z7079 u116 116),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u127 Z3049 127),(R Z4770 u90 90)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4968 u76 76) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1188,Z5970,Z1188,Z1188⟩,⟨(R u34 Z2154 34),(R Z7504 u88 88),(R u34 Z2154 34),(R u34 Z2154 34)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z440 65),Z5191,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,(R Z6745 u116 116),Z1404,Z1404⟩,⟨Z2393,Z7714,Z2393,Z2393⟩,Z3579⟩,⟨⟨Z691,(R Z5370 u86 86),Z691,Z691⟩,⟨(R (R Z1547 u86 86) u90 90),Z6890,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,(R u102 Z2793 102),Z3878⟩,⟨⟨Z939,(R (R (R Z5581 u48 48) u90 90) u112 112),Z939,Z939⟩,⟨(R u102 Z1952 102),Z7114,(R u102 Z1952 102),(R u102 Z1952 102)⟩,Z3107,(R Z4796 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4802,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z951,Z5601,Z951,Z951⟩,⟨(R u102 Z1960 102),(R Z7125 u116 116),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨Z268,(R (R Z4977 u76 76) u90 90),Z268,Z268⟩,⟨Z1193,Z5998,Z1193,Z1193⟩,⟨(R (R Z2183 u98 98) u122 122),(R (R Z7509 u88 88) u116 116),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u65 Z450 65),(R Z5201 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1409,Z6777,Z1409,Z1409⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7722 u58 58) u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3595⟩,⟨⟨Z697,(R (R (R Z5399 u48 48) u86 86) u112 112),Z697,Z697⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z6929 u116 116),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,(R u63 Z2815 63),Z3883⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4852,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z999 82),(R (R Z5683 u48 48) u112 112),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2007,(R (R (R Z7171 u58 58) u116 116) u122 122),Z2007,Z2007⟩,Z3175⟩,⟨⟨(R u15 Z309 15),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1238,(R Z6386 u88 88),Z1238,Z1238⟩,⟨Z2238,(R (R Z7543 u88 88) u116 116),Z2238,Z2238⟩,Z3392⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5254 u48 48) u112 112),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1447,(R Z6800 u88 88),Z1447,Z1447⟩,⟨Z2541,(R Z7794 u116 116),Z2541,Z2541⟩,Z3665⟩,⟨⟨Z721,(R Z5428 u90 90),Z721,Z721⟩,⟨Z1645,(R (R Z6970 u58 58) u122 122),Z1645,Z1645⟩,Z2875,(R (R Z4540 u48 48) u112 112)⟩⟩,⟨⟨⟨Z141,(R Z4908 u76 76),Z141,Z141⟩,⟨Z1078,(R (R Z5748 u48 48) u112 112),Z1078,Z1078⟩,⟨Z2066,Z7412,Z2066,Z2066⟩,(R Z3226 u122 122)⟩,⟨⟨Z359,Z5090,Z359,Z359⟩,⟨(R Z1311 u58 58),(R Z6590 u116 116),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z7566 u58 58) u88 88) u122 122),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,Z3463⟩,⟨⟨Z586,(R Z5315 u86 86),Z586,Z586⟩,⟨Z1497,Z6834,Z1497,Z1497⟩,⟨Z2665,(R (R (R Z7852 u58 58) u116 116) u122 122),Z2665,Z2665⟩,Z3763⟩,⟨⟨(R u79 Z749 79),(R (R Z5499 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1813 u100 100),(R Z7028 u116 116),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u113 Z2952 113),Z4751⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4941 u76 76) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1171,Z5850,Z1171,Z1171⟩,⟨Z2131,(R (R Z7482 u58 58) u122 122),Z2131,Z2131⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z400 u88 88),Z5145,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1393,(R Z6728 u116 116),Z1393,Z1393⟩,⟨Z2367,(R (R Z7672 u58 58) u122 122),Z2367,Z2367⟩,Z3545⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5348 u48 48) u86 86) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1514,(R (R Z6873 u58 58) u122 122),Z1514,Z1514⟩,(R u113 Z2745 113),Z3858⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5531 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 (R u34 Z1833 34) 36),(R Z7090 u88 88),(R u36 (R u34 Z1833 34) 36),(R u36 (R u34 Z1833 34) 36)⟩,(R u127 Z3061 127),Z4781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4811,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z964 u81 81),(R (R Z5628 u48 48) u112 112),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z1970 102),(R Z7149 u116 116),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u63 Z3127 63)⟩,⟨⟨(R Z272 u38 38),(R Z4988 u76 76),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1197,(R (R Z6026 u58 58) u122 122),Z1197,Z1197⟩,⟨Z2189,(R Z7514 u88 88),Z2189,Z2189⟩,(R u127 Z3299 127)⟩,⟨⟨Z462,(R Z5207 u86 86),Z462,Z462⟩,⟨Z1413,Z6782,Z1413,Z1413⟩,⟨(R u49 Z2518 49),(R Z7727 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3616⟩,⟨⟨Z705,(R (R (R Z5404 u48 48) u86 86) u112 112),Z705,Z705⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6937,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z2840 127),(R (R Z4036 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4858,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,Z5700,Z1023,Z1023⟩,⟨Z2016,(R (R Z7331 u58 58) u122 122),Z2016,Z2016⟩,(R Z3200 u58 58)⟩,⟨⟨(R u79 Z328 79),(R Z5054 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1280,Z6414,Z1280,Z1280⟩,⟨(R u36 Z2244 36),(R Z7550 u88 88),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3432⟩,⟨⟨(R u79 Z550 79),Z5266,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1471,(R (R (R Z6805 u58 58) u88 88) u122 122),Z1471,Z1471⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z7824 u116 116),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3686⟩,⟨⟨(R u15 Z727 15),Z5443,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1655,Z6980,Z1655,Z1655⟩,Z2882,(R (R Z4720 u48 48) u112 112)⟩⟩,⟨⟨⟨Z158,(R Z4919 u76 76),Z158,Z158⟩,⟨Z1085,Z5752,Z1085,Z1085⟩,⟨(R Z2107 u33 33),(R Z7431 u116 116),(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R u63 Z3233 63)⟩,⟨⟨Z375,Z5099,Z375,Z375⟩,⟨Z1366,(R Z6690 u116 116),Z1366,Z1366⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R Z7604 u58 58) u122 122),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,Z3508⟩,⟨⟨Z590,(R Z5324 u86 86),Z590,Z590⟩,⟨Z1502,(R (R Z6838 u58 58) u122 122),Z1502,Z1502⟩,Z2700,Z3810⟩,⟨⟨(R u79 Z757 79),Z5506,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 (R u34 Z1819 34) 36),(R Z7034 u116 116),(R u36 (R u34 Z1819 34) 36),(R u36 (R u34 Z1819 34) 36)⟩,(R u113 Z2958 113),Z4757⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4950 u76 76) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1179 u88 88),Z5860,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2136,(R Z7489 u88 88),Z2136,Z2136⟩,(R u127 Z3259 127)⟩,⟨⟨(R Z404 u88 88),Z5175,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1397,(R Z6734 u88 88),Z1397,Z1397⟩,⟨Z2380,(R (R Z7684 u58 58) u122 122),Z2380,Z2380⟩,Z3563⟩,⟨⟨(R u79 Z660 79),(R Z5356 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1518,(R Z6878 u116 116),Z1518,Z1518⟩,(R Z2774 u38 38),Z3863⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R Z5540 u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨(R u36 Z1843 36),(R Z7104 u116 116),(R u36 Z1843 36),(R u36 Z1843 36)⟩,Z3071,(R (R Z4785 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z4822 u48 48) u90 90) u112 112),Z35,Z35⟩,⟨Z970,(R (R Z5647 u48 48) u112 112),Z970,Z970⟩,⟨(R u102 (R Z1975 u98 98) 102),(R (R Z7157 u58 58) u122 122),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u102 Z282 102),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1201,(R Z6090 u116 116),Z1201,Z1201⟩,⟨Z2218,(R (R Z7519 u88 88) u116 116),Z2218,Z2218⟩,Z3321⟩,⟨⟨Z475,Z5219,Z475,Z475⟩,⟨Z1429,(R Z6790 u116 116),Z1429,Z1429⟩,⟨(R u113 Z2527 113),(R (R Z7732 u58 58) u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3620⟩,⟨⟨Z711,(R (R (R Z5414 u48 48) u86 86) u112 112),Z711,Z711⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6948 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z2849 127),(R (R (R Z4300 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4890 u48 48) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1048,(R (R Z5728 u48 48) u112 112),Z1048,Z1048⟩,⟨Z2029,(R Z7398 u88 88),Z2029,Z2029⟩,Z3212⟩,⟨⟨(R u79 Z340 79),(R Z5073 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6450,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u36 Z2251 36),(R (R (R Z7556 u58 58) u88 88) u122 122),(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3439⟩,⟨⟨(R u79 Z557 79),Z5296,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1481,Z6822,Z1481,Z1481⟩,⟨(R u113 Z2632 113),(R (R Z7839 u58 58) u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3703⟩,⟨⟨(R u15 Z735 15),(R (R Z5460 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6987,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2888,(R Z4736 u76 76)⟩⟩,⟨⟨⟨Z173,(R Z4926 u76 76),Z173,Z173⟩,⟨Z1092,(R (R Z5833 u48 48) u112 112),Z1092,Z1092⟩,⟨Z2113,(R Z7441 u116 116),Z2113,Z2113⟩,(R u63 Z3238 63)⟩,⟨⟨Z379,(R Z5112 u90 90),Z379,Z379⟩,⟨Z1375,Z6715,Z1375,Z1375⟩,⟨Z2343,(R (R Z7632 u58 58) u122 122),Z2343,Z2343⟩,Z3517⟩,⟨⟨(R u15 Z621 15),(R (R Z5328 u86 86) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1506,(R Z6853 u116 116),Z1506,Z1506⟩,(R u113 Z2727 113),Z3826⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5517 u48 48) u90 90) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1824 36),Z7070,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u63 Z3025 63),Z4767⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z4962 u48 48) u76 76) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1185,(R (R Z5869 u48 48) u112 112),Z1185,Z1185⟩,⟨(R u34 Z2147 34),(R (R (R Z7500 u58 58) u88 88) u122 122),(R u34 Z2147 34),(R u34 Z2147 34)⟩,Z3264⟩,⟨⟨(R u1 Z426 1),(R (R Z5187 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1401,Z6741,Z1401,Z1401⟩,⟨Z2384,(R Z7702 u116 116),Z2384,Z2384⟩,Z3574⟩,⟨⟨Z688,(R Z5362 u86 86),Z688,Z688⟩,⟨Z1530,(R (R Z6883 u58 58) u122 122),Z1530,Z1530⟩,(R u102 Z2787 102),Z3873⟩,⟨⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R Z5569 u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R u102 Z1901 102),Z7111,(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R Z3095 u58 58),(R Z4791 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4835,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z989,Z5656,Z989,Z989⟩,⟨Z2001,(R (R Z7166 u58 58) u122 122),Z2001,Z2001⟩,(R u127 Z3163 127)⟩,⟨⟨(R u102 Z291 102),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1205,Z6302,Z1205,Z1205⟩,⟨Z2229,(R Z7534 u88 88),Z2229,Z2229⟩,Z3372⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5232 u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6795 u88 88),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2532 113),(R Z7788 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3637⟩,⟨⟨Z717,(R Z5418 u90 90),Z717,Z717⟩,⟨Z1629,(R Z6955 u88 88),Z1629,Z1629⟩,Z2859,(R (R (R Z4405 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4900 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5737,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2040,(R Z7407 u88 88),Z2040,Z2040⟩,Z3219⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1294,(R Z6482 u116 116),Z1294,Z1294⟩,⟨Z2258,(R Z7562 u88 88),Z2258,Z2258⟩,Z3454⟩,⟨⟨Z579,Z5310,Z579,Z579⟩,⟨Z1492,Z6830,Z1492,Z1492⟩,⟨(R u113 Z2636 113),(R (R (R Z7847 u58 58) u116 116) u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3724⟩,⟨⟨(R u79 Z744 79),(R (R Z5490 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1808,Z7007,Z1808,Z1808⟩,(R (R Z2910 u88 88) u116 116),(R Z4744 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4936 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1153,(R (R Z5843 u48 48) u112 112),Z1153,Z1153⟩,⟨Z2121,(R Z7465 u116 116),Z2121,Z2121⟩,(R u127 Z3249 127)⟩,⟨⟨Z390,(R (R Z5134 u48 48) u112 112),Z390,Z390⟩,⟨Z1388,Z6720,Z1388,Z1388⟩,⟨Z2348,(R Z7657 u116 116),Z2348,Z2348⟩,Z3536⟩,⟨⟨(R u79 Z645 79),(R (R Z5337 u86 86) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,Z6861,Z1510,Z1510⟩,(R u113 Z2738 113),Z3830⟩,⟨⟨(R u79 Z786 79),(R Z5521 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 (R u34 Z1829 34) 36),(R (R Z7081 u58 58) u122 122),(R u36 (R u34 Z1829 34) 36),(R u36 (R u34 Z1829 34) 36)⟩,(R u127 Z3050 127),Z4773⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4972 u76 76) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1189,(R Z5974 u88 88),Z1189,Z1189⟩,⟨Z2163,(R Z7505 u88 88),Z2163,Z2163⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z441 65),(R Z5193 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1405,Z6746,Z1405,Z1405⟩,⟨(R u102 Z2394 102),(R Z7715 u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3589⟩,⟨⟨Z692,(R Z5371 u86 86),Z692,Z692⟩,⟨(R (R Z1548 u86 86) u90 90),Z6894,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,(R u102 Z2796 102),Z3879⟩,⟨⟨Z940,(R (R (R Z5582 u48 48) u90 90) u112 112),Z940,Z940⟩,⟨(R u102 Z1953 102),(R Z7115 u116 116),(R u102 Z1953 102),(R u102 Z1953 102)⟩,Z3116,(R Z4797 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27563 ok27563)
