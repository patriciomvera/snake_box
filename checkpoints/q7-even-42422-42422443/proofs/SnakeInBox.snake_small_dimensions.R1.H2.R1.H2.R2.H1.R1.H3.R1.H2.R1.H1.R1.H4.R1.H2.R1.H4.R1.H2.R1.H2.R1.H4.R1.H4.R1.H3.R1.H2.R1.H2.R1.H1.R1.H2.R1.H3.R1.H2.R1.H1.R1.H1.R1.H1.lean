import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s14401 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 120953259130892) (lf 155659) (lf 155659)) (lf 68723839311917) (lf 2023615) (lf 1080949679992438812)) (node (node (lf 1261021641035644936) (lf 12348588080) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 114912858267791) (lf 3359035) (lf 105557411659820)) (node (node (lf 1368103) (lf 7785513028) (lf 1368103) (lf 1368103)) (lf 14832853149) (lf 3187075) (lf 14966128660)) (node (lf 26941055115281) (lf 68727329169461) (lf 864770297587728400) (lf 6979715080))) (node (node (node (lf 1206988890464952330) (lf 97861098684436) (lf 1206988890464952330) (lf 1206988890464952330)) (lf 516151) (lf 3293443) (lf 95660598984744)) (node (node (lf 51129237020685) (lf 118760812396592) (lf 51129237020685) (lf 51129237020685)) (lf 14631485651) (lf 3293509) (lf 1080969471201902636)) (node (lf 1333122667058085896) (lf 8121098345) (lf 116553870237748) (lf 122610311299164)) (node (lf 33538661834773) (lf 2039929) (lf 2953117720) (lf 108856349327368))) (node (node (node (lf 26939175837705) (lf 765703203097755686) (lf 26939175837705) (lf 26939175837705)) (lf 614467) (lf 3490073) (lf 954858784151683112)) (node (node (lf 221199) (lf 97864320352306) (lf 221199) (lf 221199)) (lf 119311441748167) (lf 3244381) (lf 954865381221548084)) (node (lf 59926403964941) (lf 1957999) (lf 7822122127965194256400) (lf 12348194824)) (node (lf 9076653868811560468630) (lf 16980598971) (lf 136347495333912) (lf 3221389324))) (node (node (node (lf 29139004497941) (lf 91267250585638) (lf 29139004497941) (lf 29139004497941)) (lf 1663051) (lf 3326251) (lf 981901273039798312)) (node (node (lf 2214830105) (lf 114361826639932) (lf 2214830105) (lf 2214830105)) (lf 9224371956382669815962) (lf 3342701) (lf 7822257256844736544822)) (node (lf 855780147877691534) (lf 13577380161132323242032) (lf 819734300642869264) (lf 91266713174024)) (node (lf 9224227824150620029098) (lf 139104999932092) (lf 783712100156768284) (lf 7248150540)))) (node (node (node (node (lf 4765048839) (lf 91262686642196) (lf 4765048839) (lf 4765048839)) (lf 68723570810909) (lf 8658067577) (lf 864776894657495068)) (node (node (lf 1946378259) (lf 103361072824368) (lf 1946378259) (lf 1946378259)) (lf 14027448465) (lf 3506491) (lf 131948911951916)) (node (node (lf 88859811120682653817520134) (lf 108859436630086) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1827035) (lf 3539325) (lf 6979838000)) (node (lf 62125695672337) (lf 2023543) (lf 1116971880478572560) (lf 97863783038984))) (node (node (node (lf 1140973579) (lf 103358656905236) (lf 1140973579) (lf 1140973579)) (lf 1564855) (lf 3408145) (lf 105557411594280)) (node (node (lf 85837127663781805736280084) (lf 14496366640) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 64327135158293) (lf 3162443) (lf 1135023662652096556)) (node (lf 32438613270539) (lf 13282196226605860044840) (lf 79167521751056) (lf 91262015340552)) (node (lf 1387172460931489842) (lf 1693423836756607080) (lf 117653515862040) (lf 7248314376))) (node (node (node (lf 10035244966473436872716) (lf 91266444820518) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 5839118407) (lf 3473693) (lf 102258474123304)) (node (node (lf 1319067) (lf 14497022020) (lf 1319067) (lf 1319067)) (lf 9076798001593970114710) (lf 3440993) (lf 1080969471201902644)) (node (lf 59927477723149) (lf 7449731119) (lf 79168327188496) (lf 6979485704)) (node (lf 16644571321) (lf 70926889558125) (lf 954868679756480536) (lf 7784792076))) (node (node (node (lf 10182981046451145187346) (lf 93465468076074) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 14631420107) (lf 3408175) (lf 1135039055815114792)) (node (node (lf 2214797329) (lf 103361878491196) (lf 2214797329) (lf 2214797329)) (lf 6241869853) (lf 3441009) (lf 8855419045659984740416)) (node (lf 8781505959233624260750) (lf 1974510) (lf 963849490866208784) (lf 891806189405683720)) (node (lf 35738222026797) (lf 1056887) (lf 954848888546983964) (lf 12348588044)))) (node (node (node (node (lf 2751668233) (lf 103358119936020) (lf 2751668233) (lf 2751668233)) (lf 139100906021021) (lf 1056889) (lf 7822284264148849655836)) (node (node (lf 3959644179) (lf 13959200816) (lf 3959644179) (lf 3959644179)) (lf 1728595) (lf 3473729) (lf 1080963973643681836)) (node (node (lf 1491111) (lf 115456506396754) (lf 1491111) (lf 1491111)) (lf 23623073824) (lf 3506559) (lf 122608834625604)) (node (lf 62126769446929) (lf 8121147447) (lf 9150666003643397701648) (lf 103358656905224))) (node (node (node (lf 5301985295) (lf 6979878932) (lf 5301985295) (lf 5301985295)) (lf 96718788228421268288176160) (lf 3522833) (lf 119852807585832)) (node (node (lf 121508719763613) (lf 120954064437296) (lf 121508719763613) (lf 121508719763613)) (lf 64327135043605) (lf 3457359) (lf 1117024657037197356)) (node (lf 12483674283) (lf 7181262891) (lf 954842291477086224) (lf 4563501064)) (node (lf 11437512784544503578662) (lf 136905708208312) (lf 105557411594264) (lf 108858899480584))) (node (node (node (lf 13959831694) (lf 846767996390572070) (lf 13959831694) (lf 13959831694)) (lf 1753287) (lf 3440927) (lf 136347495333928)) (node (node (lf 1826977) (lf 12348981352) (lf 1826977) (lf 1826977)) (lf 16644776148) (lf 3539297) (lf 1080980466318344244)) (node (lf 91276186993368266130636814) (lf 131957436039342) (lf 927820693310341136) (lf 91262686642184)) (node (lf 94905178124558541550665770) (lf 68726792364093) (lf 981901273039798296) (lf 91266713174028))) (node (node (node (lf 1677910023) (lf 846770195682263082) (lf 1677910023) (lf 1677910023)) (lf 1802448) (lf 3162419) (lf 864786790262095916)) (node (node (lf 270353) (lf 108858899480644) (lf 270353) (lf 270353)) (lf 6241820701) (lf 3539313) (lf 9298239993616737894484)) (node (lf 62125695688749) (lf 7986913395) (lf 1134986279256424464) (lf 12348424200)) (node (lf 68723570860085) (lf 974959) (lf 85765396987932) (lf 103361072824332)))) (node (node (node (node (lf 5033287691) (lf 120952453464084) (lf 5033287691) (lf 5033287691)) (lf 138551150198940) (lf 3162371) (lf 8855392004271011168284)) (node (node (lf 14698373275) (lf 6979878960) (lf 14698373275) (lf 14698373275)) (lf 102158438020455122562727954) (lf 3178821) (lf 927847081589604396)) (node (lf 57727649128457) (lf 942187) (lf 2953117731) (lf 122609103339594)) (node (lf 92487031319405306755432466) (lf 7986667575) (lf 864776894657298456) (lf 990895278289027080))) (node (node (node (lf 1187857) (lf 7248609300) (lf 1187857) (lf 1187857)) (lf 106115624304824) (lf 3375385) (lf 95661001654312)) (node (node (lf 120958896832669) (lf 846774591044419634) (lf 120958896832669) (lf 120958896832669)) (lf 65426781003847) (lf 3408215) (lf 7822284274044454305838)) (node (lf 33538393350187) (lf 1639378441600868458) (lf 702640709660016656) (lf 7784726536)) (node (lf 135802102669491) (lf 8389615707) (lf 954858784151683096) (lf 120953259130888))) (node (node (node (lf 3422724115) (lf 114360350244902) (lf 3422724115) (lf 3422724115)) (lf 7047012361) (lf 3375401) (lf 954868679756480552)) (node (node (lf 1237135) (lf 103361878196284) (lf 1237135) (lf 1237135)) (lf 12765696388745191309338) (lf 3211625) (lf 1117012562409111604)) (node (lf 91277957943849737030778894) (lf 62129722695729) (lf 1116971880478474256) (lf 909818389160312840)) (node (lf 103916399648939) (lf 114852675792886373586534460) (lf 1080981565829988376) (lf 103358119936012))) (node (node (node (lf 14429905047) (lf 114360618680362) (lf 14429905047) (lf 14429905047)) (lf 1504262753983479822) (lf 3424567) (lf 1116988373152940076)) (node (node (lf 12953329809) (lf 14496366660) (lf 12953329809) (lf 12953329809)) (lf 14832853205) (lf 3252619) (lf 14965833736)) (node (lf 35737416622097) (lf 68727329415221) (lf 7600842263873569800208) (lf 111055640854536)) (node (lf 35738221977645) (lf 2056415) (lf 927827290380140572) (lf 6979878924))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 7248609292) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 68723839311901) (lf 1958111) (lf 1116978477548273692)) (node (node (lf 1261025489527685128) (lf 12348882992) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 8781650092566125297806) (lf 3391803) (lf 113254932578348)) (node (node (lf 30239724216359) (lf 114362497695814) (lf 30239724216359) (lf 30239724216359)) (lf 16980353237) (lf 3391869) (lf 105015709843494)) (node (lf 62125695672361) (lf 13724936103172250681428) (lf 954842291477315600) (lf 7248150536))) (node (node (node (lf 1206988891270258698) (lf 97863514603540) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 516143) (lf 3178765) (lf 3490021416)) (node (node (lf 51131384569877) (lf 13959495728) (lf 51131384569877) (lf 51131384569877)) (lf 1744981) (lf 3342661) (lf 1116998268757737516)) (node (lf 1333122667527872520) (lf 66528037642281) (lf 136347495333923) (lf 14966161512)) (node (lf 64325524299827) (lf 1693423836756623476) (lf 95660598951960) (lf 13959200776))) (node (node (node (lf 82208726765350394861289480) (lf 801731996492890150) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 680003) (lf 3375389) (lf 981880382318559272)) (node (node (lf 188431) (lf 103366441893948) (lf 188431) (lf 188431)) (lf 119311441649815) (lf 3318163) (lf 1116994970222805044)) (node (lf 33538393350157) (lf 7584211051) (lf 8855139796094808195088) (lf 103358119706632)) (node (lf 136902151184567) (lf 16846119099) (lf 138546787024920) (lf 103358119706636))) (node (node (node (lf 46731190542357) (lf 93463052156970) (lf 46731190542357) (lf 46731190542357)) (lf 12175328513094792527882) (lf 3391789) (lf 1080980466318344232)) (node (node (lf 2214830097) (lf 990895279094595644) (lf 2214830097) (lf 2214830097)) (lf 1810525) (lf 3285391) (lf 8043735279319965663286)) (node (lf 1071961176664260774) (lf 13577380161132323209264) (lf 837748699420786704) (lf 91267250044936)) (node (lf 9224227824150620029082) (lf 139104999932092) (lf 85765396955164) (lf 7785021452)))) (node (node (node (node (lf 22541666230281) (lf 91266444738580) (lf 22541666230281) (lf 22541666230281)) (lf 68723570745373) (lf 8658067569) (lf 1080949679992504348)) (node (node (lf 1946378251) (lf 103361878130736) (lf 1946378251) (lf 1946378251)) (lf 132505178595473) (lf 3522875) (lf 136347495333932)) (node (node (lf 12215238823) (lf 111058459885642) (lf 12215238823) (lf 12215238823)) (lf 1827031) (lf 3359103) (lf 12818645040)) (node (lf 35737416572945) (lf 8121147507) (lf 7822284257551779889168) (lf 97864319909896))) (node (node (node (lf 1140973575) (lf 103361072824340) (lf 1140973575) (lf 1140973575)) (lf 1564847) (lf 3440913) (lf 113254932512808)) (node (node (lf 85837127663781805736280076) (lf 14496399408) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 64327672045637) (lf 3244363) (lf 1080981565829988396)) (node (lf 58827831877675) (lf 7449976939) (lf 79167790186512) (lf 3221323784)) (node (lf 1499191) (lf 136905775325369) (lf 131948911853592) (lf 7785185288))) (node (node (node (lf 10035244966473436872712) (lf 91267250126886) (lf 10035244966473436872712) (lf 10035244966473436872712)) (lf 6912925767) (lf 3490077) (lf 116553870114856)) (node (node (lf 1319063) (lf 12348915780) (lf 1319063) (lf 1319063)) (lf 136903762043093) (lf 3473761) (lf 1116998268757737524)) (node (lf 11068532865974057410602) (lf 16175194319) (lf 819734300642836496) (lf 7247921160)) (node (lf 1531963) (lf 68727329366109) (lf 981890277923356696) (lf 91262686642188))) (node (node (node (lf 10182981059645284720658) (lf 93466273382442) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 14832771275) (lf 3440943) (lf 95661001654316)) (node (node (lf 4362346521) (lf 103361878523964) (lf 4362346521) (lf 4362346521)) (lf 51133398294557) (lf 3457393) (lf 9298239982621621616704)) (node (lf 26941189365801) (lf 16175186128) (lf 981863889644126224) (lf 93465468026888)) (node (lf 68723839311931) (lf 1056879) (lf 1080949679992406044) (lf 12348882956)))) (node (node (node (node (lf 1006739467) (lf 4563795988) (lf 1006739467) (lf 1006739467)) (lf 139101174472861) (lf 1056881) (lf 7822347314543632957468)) (node (node (lf 6107389979) (lf 115454224400432) (lf 6107389979) (lf 6107389979)) (lf 50033618231379) (lf 3506497) (lf 864793387331960876)) (node (node (lf 26940786663433) (lf 120954064535644) (lf 26940786663433) (lf 26940786663433)) (lf 193522637176864) (lf 116553870237720) (lf 14966128708)) (node (lf 1466419) (lf 7986896983) (lf 9298239956233342550032) (lf 891816085010481160))) (node (node (node (lf 11745239183) (lf 7785185300) (lf 11745239183) (lf 11745239183)) (lf 11806492703664705503264) (lf 3277077) (lf 131948911886376)) (node (node (lf 120957017759898) (lf 7248609328) (lf 120957017759898) (lf 120957017759898)) (lf 12544308438262509879316) (lf 3490127) (lf 1135039055815114796)) (node (lf 12483674283) (lf 68727060930667) (lf 963849490866044944) (lf 108856348868616)) (node (lf 11437512784544503578646) (lf 2056315) (lf 116553870049304) (lf 108859436351496))) (node (node (node (lf 114359947894926) (lf 846767996659007526) (lf 114359947894926) (lf 114359947894926)) (lf 14362984647) (lf 3490079) (lf 138546787024936)) (node (node (lf 1269911) (lf 891816085010546748) (lf 1269911) (lf 1269911)) (lf 1794139) (lf 3162467) (lf 1117009263874179124)) (node (lf 91277957943850287122169894) (lf 1974385) (lf 954842291477217296) (lf 801731996492808200)) (node (lf 94905178124558541550665754) (lf 114852675792889672658419772) (lf 1080980466318344216) (lf 93461709930508))) (node (node (node (lf 3691192343) (lf 891806189405896746) (lf 3691192343) (lf 3691192343)) (lf 1695823) (lf 3375413) (lf 927837185984806956)) (node (node (lf 532513) (lf 108859436351556) (lf 532513) (lf 532513)) (lf 8389369885) (lf 3178869) (lf 14966128703)) (node (lf 35737416622121) (lf 7852679251) (lf 783705503489703952) (lf 103358119936008)) (node (lf 33539064438813) (lf 14093889000144529899582) (lf 819740897712635932) (lf 103361341259788)))) (node (node (node (node (lf 5033517067) (lf 6979715092) (lf 5033517067) (lf 5033517067)) (lf 138551351550108) (lf 3219847) (lf 9298113862040845713436)) (node (node (lf 15944730714125) (lf 7248314416) (lf 15944730714125) (lf 15944730714125)) (lf 120410953392339) (lf 3195205) (lf 954868679756480556)) (node (lf 1333091880732508168) (lf 13060808272824844697634) (lf 4496654376) (lf 14966980712)) (node (lf 12483739827) (lf 16712130775) (lf 954848888546885656) (lf 103361072824328))) (node (node (node (lf 9346855575561) (lf 7785480212) (lf 9346855575561) (lf 9346855575561)) (lf 106115624304800) (lf 3408153) (lf 837765192095219752)) (node (node (lf 270359) (lf 97864320057394) (lf 270359) (lf 270359)) (lf 47834326425623) (lf 3424599) (lf 8855301942174068244526)) (node (lf 26941055131661) (lf 1639371844329750572) (lf 6420169578360718196752) (lf 91262015406088)) (node (lf 135802102669479) (lf 8389615675) (lf 105557411659800) (lf 7248609288))) (node (node (node (lf 5570207763) (lf 114360350310438) (lf 5570207763) (lf 5570207763)) (lf 7046995977) (lf 3424553) (lf 1080969471201902632)) (node (node (lf 1564815) (lf 891816087292264508) (lf 1564815) (lf 1564815)) (lf 12765696388194831515674) (lf 3178861) (lf 1117024657037197364)) (node (lf 96218744414351) (lf 70926084153393) (lf 1134986279256391696) (lf 114360349671432)) (node (lf 138001394393267) (lf 139105067049149) (lf 1135026961187029016) (lf 4563795980))) (node (node (node (lf 10330320810210796666888) (lf 93465736970282) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1504262753983447054) (lf 3473719) (lf 1135002771930857516)) (node (node (lf 319523) (lf 120953527566404) (lf 319523) (lf 319523)) (lf 139103053766869) (lf 3424633) (lf 122608834625544)) (node (lf 62126769446959) (lf 68727597867093) (lf 8855220860888101011472) (lf 13959036936)) (node (lf 35738221977629) (lf 2056383) (lf 954848888547016732) (lf 7248314380))))) (node (node (node (node (node (lf 2617319431) (lf 7785480204) (lf 2617319431) (lf 2617319431)) (lf 33538661785629) (lf 1958079) (lf 1134992876326191132)) (node (node (lf 1261025489527668744) (lf 103358656905264) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 8781650092016033906830) (lf 3440955) (lf 116553870114860)) (node (node (lf 56628540137479) (lf 118760544206918) (lf 56628540137479) (lf 56628540137479)) (lf 14832803997) (lf 3416479) (lf 105014769516586)) (node (lf 35737416605713) (lf 13724918087124272185396) (lf 981863889644191760) (lf 7785021448))) (node (node (node (lf 1206988891270283277) (lf 12348588052) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 1581247) (lf 3326221) (lf 100059182366760)) (node (node (lf 85835946946058649289785356) (lf 13959528496) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 64327135158341) (lf 3424585) (lf 1135012667535654956)) (node (lf 1400875) (lf 7584161833) (lf 136347495456820) (lf 14966227048)) (node (lf 64324987412501) (lf 1693419988264583272) (lf 3489988632) (lf 14496071688))) (node (node (node (lf 10035172900632860393480) (lf 846767993437683750) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 178126521409602) (lf 3391773) (lf 1080959575597105192)) (node (node (lf 516119) (lf 103366441926716) (lf 516119) (lf 516119)) (lf 9076798002144061571222) (lf 3375457) (lf 927847081589604404)) (node (lf 59927477755949) (lf 7584211023) (lf 79167790317584) (lf 4563566600)) (node (lf 12886417590) (lf 2072701) (lf 954863182198259736) (lf 6979485708))) (node (node (node (lf 46732801155093) (lf 909820588183650346) (lf 46732801155093) (lf 46732801155093)) (lf 12175328519691862294538) (lf 3457325) (lf 1080983764853276712)) (node (node (lf 4362346525) (lf 990895279363031100) (lf 4362346525) (lf 4362346525)) (lf 6241869909) (lf 3375473) (lf 9298113876334496874550)) (node (lf 1071961176664260750) (lf 13577380161132188991536) (lf 864770297587662864) (lf 93461709930504)) (node (lf 9224227823600260169882) (lf 16980345020) (lf 837755296490520604) (lf 97863514603532)))) (node (node (node (node (lf 1677860873) (lf 93461709930516) (lf 1677860873) (lf 1677860873)) (lf 106115557187741) (lf 1056893) (lf 1116978477548339228)) (node (node (lf 3959660571) (lf 108856349327408) (lf 3959660571) (lf 3959660571)) (lf 16174948497) (lf 3350935) (lf 138546787024940)) (node (node (lf 12215238823) (lf 13959594088) (lf 12215238823) (lf 12215238823)) (lf 1827023) (lf 3383707) (lf 14966128688)) (node (lf 62126769446953) (lf 8121147495) (lf 8855301925681393827856) (lf 14497021960))) (node (node (node (lf 3154255887) (lf 103361341259796) (lf 3154255887) (lf 3154255887)) (lf 1581121) (lf 3457297) (lf 116553870049320)) (node (node (lf 85837127663781805736230924) (lf 14496464944) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 51132995510293) (lf 3342667) (lf 1080983764853276716)) (node (lf 90068884478223274941366282) (lf 7315742795) (lf 783705503086870544) (lf 12348129288)) (node (lf 65424633258023) (lf 16712122584) (lf 95660598984728) (lf 114362497417224))) (node (node (node (lf 10035244966473436856328) (lf 801732000116785190) (lf 10035244966473436856328) (lf 10035244966473436856328)) (lf 14362984647) (lf 3522845) (lf 119852807651368)) (node (node (lf 1319055) (lf 14497022056) (lf 1319055) (lf 1319055)) (lf 14564376788) (lf 3490145) (lf 1135012667535654964)) (node (lf 1433647) (lf 16175194287) (lf 837748699420753936) (lf 7784792072)) (node (lf 33539064487979) (lf 68727329366077) (lf 954876376337989656) (lf 846767993437601804))) (node (node (node (lf 10182981059645553156114) (lf 936852087995072554) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1704138) (lf 3457327) (lf 819750793317302316)) (node (node (lf 270361) (lf 114362497417284) (lf 270361) (lf 270361)) (lf 68725718605853) (lf 3482023) (lf 9298276011418640646208)) (node (lf 35737416622125) (lf 16175186128) (lf 1080943082922672144) (lf 93466273333256)) (node (lf 33539064504365) (lf 1007735) (lf 1134992876326158364) (lf 103358656905228)))) (node (node (node (node (lf 2885787659) (lf 115454224236564) (lf 2885787659) (lf 2885787659)) (lf 105565801365660) (lf 8657969217) (lf 7896161312436369653788)) (node (node (lf 12550643867) (lf 14496071728) (lf 12550643867) (lf 12550643867)) (lf 63228026216531) (lf 3522881) (lf 954865381221548076)) (node (node (lf 57727649128487) (lf 7785513064) (lf 57727649128487) (lf 57727649128487)) (lf 193522637176864) (lf 85764860043292) (lf 12818677828)) (node (lf 32439284441139) (lf 7986896951) (lf 85764591550488) (lf 909830483788398600))) (node (node (node (lf 13892722831) (lf 108858631045140) (lf 13892722831) (lf 13892722831)) (lf 106115557171361) (lf 3293461) (lf 136347495268392)) (node (node (lf 990895282853224602) (lf 7785480240) (lf 990895282853224602) (lf 990895282853224602)) (lf 121510599237843) (lf 3162451) (lf 1135043453861691436)) (node (lf 1425579) (lf 68726792478765) (lf 1080943082922508304) (lf 6979420168)) (node (lf 11437512784544503480342) (lf 8389615731) (lf 117653515894808) (lf 13959495688))) (node (node (node (lf 13959954577) (lf 91266444984358) (lf 13959954577) (lf 13959954577)) (lf 7047012421) (lf 3522847) (lf 954865381221548072)) (node (node (lf 1269903) (lf 103361072889916) (lf 1269903) (lf 1269903)) (lf 50033349713947) (lf 3309923) (lf 1117010363385823284)) (node (lf 91277957943850287122169870) (lf 62129856946225) (lf 963849490866176016) (lf 846767993437601800)) (node (lf 94905178124558541550600218) (lf 114852675792889672658288700) (lf 1117009263874179096) (lf 846770192460890124))) (node (node (node (lf 5838675991) (lf 93465468239914) (lf 5838675991) (lf 5838675991)) (lf 61028197556295) (lf 3424565) (lf 954858784151683116)) (node (node (lf 10805813393) (lf 111057922768964) (lf 10805813393) (lf 10805813393)) (lf 68725718556701) (lf 3277173) (lf 4228251656)) (node (lf 26941189333009) (lf 7852679219) (lf 6862972500923845558288) (lf 4563795976)) (node (lf 68723570860077) (lf 2056439) (lf 837755296490553372) (lf 103361878130700)))) (node (node (node (node (lf 24740957921293) (lf 7248150548) (lf 24740957921293) (lf 24740957921293)) (lf 532543) (lf 3227907) (lf 9298140883638609985564)) (node (node (lf 18143888187405) (lf 7785185328) (lf 18143888187405) (lf 18143888187405)) (lf 14363033811) (lf 3227973) (lf 963875879145439276)) (node (lf 1333122667527872550) (lf 7047274567) (lf 131948911853603) (lf 122609640210514)) (node (lf 1491123) (lf 16712130743) (lf 981870486713761816) (lf 103361341259784))) (node (node (node (lf 26939175854093) (lf 7785512980) (lf 26939175854093) (lf 26939175854093)) (lf 106115624272032) (lf 3424537) (lf 864786790262095912)) (node (node (lf 270351) (lf 114361155551282) (lf 270351) (lf 270351)) (lf 1540295949585891350) (lf 3359067) (lf 8855392014166615818286)) (node (lf 59926672416811) (lf 1639378441399517228) (lf 702640710196887568) (lf 3221389320)) (node (lf 135801968418983) (lf 8255135803) (lf 116553870114840) (lf 7785480200))) (node (node (node (lf 15944596496403) (lf 990883184466690086) (lf 15944596496403) (lf 15944596496403)) (lf 180326886850568) (lf 3162411) (lf 1135012667535654952)) (node (node (lf 8191210140627507527822) (lf 909830485801779260) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 9224371956933029675162) (lf 3244397) (lf 1135039055815114804)) (node (lf 131403384971431) (lf 13577380161132323242088) (lf 783705503087034384) (lf 990883183660941320)) (node (lf 103916399583387) (lf 16980590812) (lf 1135043453861691416) (lf 13959036940))) (node (node (node (lf 10330320810210796666888) (lf 97861098684464) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 114912858300615) (lf 3506487) (lf 100059182432300)) (node (node (lf 352291) (lf 7248609348) (lf 352291) (lf 352291)) (lf 121510733455517) (lf 3449251) (lf 14966128648)) (node (lf 62125695688721) (lf 68727597867061) (lf 9297942718657935556624) (lf 14495907848)) (node (lf 68723839311925) (lf 2023663) (lf 963856087935975452) (lf 108858631045132))))) (node (node (node (node (node (lf 4764803079) (lf 7785512972) (lf 4764803079) (lf 4764803079)) (lf 68723570810925) (lf 1126035162746568894) (lf 837755296490618908)) (node (node (lf 1269787) (lf 114361826246704) (lf 1269787) (lf 1269787)) (lf 16174948559) (lf 3473723) (lf 117653515960364)) (node (node (lf 88859811084653856798556166) (lf 108858899759174) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 16980353181) (lf 3473789) (lf 12818350128)) (node (lf 62126769446957) (lf 13724936101522781667380) (lf 1080943082922737680) (lf 97863514603528))) (node (node (node (lf 1171471) (lf 12348882964) (lf 1171471) (lf 1171471)) (lf 1564859) (lf 3375377) (lf 102258474057768)) (node (node (lf 85837127537679366701088780) (lf 115456506216496) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 46734814781461) (lf 3457353) (lf 1080980466318344236)) (node (lf 32438747504683) (lf 8121032745) (lf 702640708586242064) (lf 1342275592)) (node (lf 64325524299797) (lf 1693423836756623464) (lf 116553870016536) (lf 6979878920))) (node (node (node (lf 10035244958226898321416) (lf 91264028901414) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 1630279) (lf 3440925) (lf 1135002771930857512)) (node (node (lf 10551816850932691550222) (lf 103366441992252) (lf 10551816850932691550222) (lf 10551816850932691550222)) (lf 9076798002144061472918) (lf 3408225) (lf 954868679756480564)) (node (lf 59926672416781) (lf 7584210991) (lf 783705503087001616) (lf 108856348934152)) (node (lf 16644513974) (lf 68727732084845) (lf 954865381221548056) (lf 7247921164))) (node (node (node (lf 46732801187861) (lf 118758664699946) (lf 46732801187861) (lf 46732801187861)) (lf 14698537163) (lf 3359023) (lf 1117024657037197352)) (node (node (lf 270365) (lf 103361341620284) (lf 270365) (lf 270365)) (lf 8389369947) (lf 3408241) (lf 8855392024062220468288)) (node (lf 1071961176664227982) (lf 16175186128) (lf 954842291477250064) (lf 93463052107784)) (node (lf 1548349) (lf 1056891) (lf 864776894657396764) (lf 103366441533452)))) (node (node (node (node (lf 2751602697) (lf 97859890708500) (lf 2751602697) (lf 2751602697)) (lf 139101174472891) (lf 8658034801) (lf 1134992876326256668)) (node (node (lf 6107144219) (lf 111055641018416) (lf 6107144219) (lf 6107144219)) (lf 131955422773392) (lf 3375425) (lf 954863182198259756)) (node (node (lf 1425575) (lf 13959594092) (lf 1425575) (lf 1425575)) (lf 23623368796) (lf 3408255) (lf 105015306387506)) (node (lf 62125695639569) (lf 8121147479) (lf 8855391997673941401616) (lf 12348915720))) (node (node (node (lf 5301739535) (lf 108856349327380) (lf 5301739535) (lf 5301739535)) (lf 11806492703664705601568) (lf 3490065) (lf 117653515894824)) (node (node (lf 121508719730843) (lf 120953259130928) (lf 121508719730843) (lf 121508719730843)) (lf 64327672045589) (lf 3359055) (lf 1135026961187029036)) (node (lf 90068884532266470469812234) (lf 7315742763) (lf 79168327057424) (lf 103358119641096)) (node (lf 11437260579116744491030) (lf 16712122552) (lf 3490021400) (lf 118760543928328))) (node (node (node (lf 10738606222) (lf 936852087726637094) (lf 10738606222) (lf 10738606222)) (lf 1687751) (lf 3359007) (lf 131948911951912)) (node (node (lf 1564833) (lf 12348915816) (lf 1564833) (lf 1564833)) (lf 16644776150) (lf 3514795) (lf 1117005965339246644)) (node (lf 26941189349415) (lf 16040714415) (lf 864770297587630096) (lf 765703198936973320)) (node (lf 94902964506261946789871642) (lf 68727329235005) (lf 963886874261880856) (lf 91266444738572))) (node (node (node (lf 1237015) (lf 846770195413827626) (lf 1237015) (lf 1237015)) (lf 1802442) (lf 3506479) (lf 837765192095219756)) (node (node (lf 4362346513) (lf 118760543928388) (lf 4362346513) (lf 4362346513)) (lf 8389369941) (lf 3506545) (lf 9298140914424935563348)) (node (lf 26941189365777) (lf 1974480) (lf 1116971880478507024) (lf 97859890708488)) (node (lf 33539064504349) (lf 1007727) (lf 783712100156801052) (lf 114361826246668)))) (node (node (node (node (lf 5033271307) (lf 14495907860) (lf 5033271307) (lf 5033271307)) (lf 138551351550138) (lf 1056833) (lf 8043735265026314502172)) (node (node (lf 14698127515) (lf 120952453627952) (lf 14698127515) (lf 14698127515)) (lf 102158438002440724053245970) (lf 3547567) (lf 1080966172666970156)) (node (lf 57727112241161) (lf 23623368736) (lf 85766403620892) (lf 122608834904134)) (node (lf 92487031301390908245950482) (lf 7986798647) (lf 85764859985944) (lf 114361826246664))) (node (node (node (lf 13892968591) (lf 13959528468) (lf 13892968591) (lf 13892968591)) (lf 869299194305118368) (lf 3326229) (lf 138546786959400)) (node (node (lf 120958896808090) (lf 7785513008) (lf 120958896808090) (lf 120958896808090)) (lf 14765695186) (lf 3424597) (lf 1116988373152989230)) (node (lf 1523883) (lf 68727060930605) (lf 702640709391581200) (lf 7247855624)) (node (lf 101717107957927) (lf 8389615723) (lf 131948911886360) (lf 14496366600))) (node (node (node (lf 1543675923) (lf 91266713419814) (lf 1543675923) (lf 1543675923)) (lf 4765294601) (lf 3162407) (lf 1080966172666970152)) (node (node (lf 1826971) (lf 103361341325372) (lf 1826971) (lf 1826971)) (lf 12765696388745191374874) (lf 3342691) (lf 1080983764853276724)) (node (lf 91277957943850287122137102) (lf 62129856913457) (lf 1080943082922639376) (lf 91264028819464)) (node (lf 94905178124557991190806554) (lf 114852675792889672121417788) (lf 1135023662652096536) (lf 93465736462348))) (node (node (node (lf 5838921751) (lf 891806191687614506) (lf 5838921751) (lf 5838921751)) (lf 43435743043599) (lf 3359031) (lf 1080959575597105196)) (node (node (lf 12953329821) (lf 13959495748) (lf 12953329821) (lf 12953329821)) (lf 12839492372788973043740) (lf 3309941) (lf 12818186248)) (node (lf 62125695688745) (lf 68727597867123) (lf 7084333429808762830864) (lf 108856349163528)) (node (lf 68723570860061) (lf 2056431) (lf 864776894657429532) (lf 108856349327372)))) (node (node (node (node (lf 1206980094371930122) (lf 7785021460) (lf 1206980094371930122) (lf 1206980094371930122)) (lf 516155) (lf 3260675) (lf 9298239962830412316700)) (node (node (lf 33537050976269) (lf 108858631045168) (lf 33537050976269) (lf 33537050976269)) (lf 14631469267) (lf 3260741) (lf 981890277923356716)) (node (lf 10920940892388331929608) (lf 7047274535) (lf 131948912074792) (lf 14967046248)) (node (lf 1523891) (lf 16577650871) (lf 1134992876326060056) (lf 103361878130696))) (node (node (node (lf 26939175854089) (lf 765703199339659302) (lf 26939175854089) (lf 26939175854089)) (lf 565315) (lf 3473689) (lf 927837185984806952)) (node (node (lf 221207) (lf 97863783481394) (lf 221207) (lf 221207)) (lf 1540295949585793046) (lf 3391835) (lf 954863182198259764)) (node (lf 59927477723179) (lf 1639378441600868396) (lf 7084252365015470014480) (lf 97859890479112)) (node (lf 9076653869361651925142) (lf 16980599003) (lf 131948911951896) (lf 7785512968))) (node (node (node (lf 29139004465171) (lf 91266713714726) (lf 29139004465171) (lf 29139004465171)) (lf 180326886834184) (lf 3309867) (lf 963886874261880872)) (node (node (lf 1318945) (lf 114361826607164) (lf 1318945) (lf 1318945)) (lf 9224371956933029609626) (lf 3309933) (lf 1135043453861691444)) (node (lf 131403384971407) (lf 13577312605488510992432) (lf 79168327221264) (lf 91266444738568)) (node (lf 138001394393259) (lf 16980590780) (lf 85764860084252) (lf 6979715084))) (node (node (node (lf 1261025489527685140) (lf 97863514603568) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 131405666967751) (lf 3522871) (lf 102258474123308)) (node (node (lf 417827) (lf 7785480260) (lf 417827) (lf 417827)) (lf 16980353243) (lf 3506553) (lf 14966128652)) (node (lf 35737416605737) (lf 66528305913909) (lf 837748699420852240) (lf 120952453464072)) (node (lf 35738221912093) (lf 2023647) (lf 981870486713892892) (lf 13959528460))))))
set_option maxRecDepth 524288 in
private def p14401 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xdc418b405782360b8c02b86df05ce1b6404b840d0ca2170400880ed0a46162418b84c9099610f4216868b0302149602580c30105148e07a80b28883021421e84c9062d107e22084928237015c32881e7023603dc07a86cb0b12062c4b2411b8b821b7c0f3840d01da0c4c268849502360a5c365411b8dbe10342e080ed0626131c27184c50902132422d843d0ca2004402b81e7041a1a2c36183bb07ae251c2e08651038e020c03780bf00ea074c0ea86d5032604f41cf811b020207021dac6cf064a0d141b14371899a13ba15bc34d02c903161a7816480af183436f82f300ad01c6025843106c5015e32885c10022183407086df03ce103418984c9098a131c21e845b097a25242718083010a02fc062807500ae01c403180ab0daa1b4c3e982b7083e0ed429183d502460dc419284d30db60d041b4452383ce0ed41eb81470d151126026842d0891107e36982f3081a149429182f90db20ee44a183d5002e0e1426b841e8fa70a4414d86d90a230ee416b450f862614361eb846189c6131a22ac46108a9142e005801d0099141607b894688a7000c22944f19246253a26ac0c709a910c621884f08a0706043454501805e012a27ec40d05e60c4a152c2a5102513e6395878302821d9227ac7df1166050443444ed89d60d82245c48b09a1133e073894c8987050c3e944b388220c4a119c0f712a5088e0bf896a82af088c0ab401b8662006a10ec21d046505561118154825f03f4097412d81fa04b224bc0ef123d06d611081b4821303ec084410781f6041a0a8c22302a1098e1208262836308840d841af844206ba0e8c21f03a10566111815882a7088c0a9419981fe066214bc21d122d08be10e822e848b08fc122424384860a5a228c49708a1125624b84948917125c245447f892e11fa218c4970861031e26780c68897133c225448d899e12ca217c4cf085d11062678440884b123421240038986000a275c4ed09d512c627684b0894f13b4253446d89da11b2232c4ed08c912de27e84b688eb13f423a44bb89fa12ea252c4fd0949138e2828502897f141425f44838a0a120a231c50508c5134e28684d28843143421044bd8a1a12f2257c50d095d1206286848088ef143423b44d789c613d2260c4f9098112ae27c84aa8637140418d44198a02106225ac50109690fce28783f289ab14441f944d38a160fca18dc4d30635115626b831a88a7135418d40c788a6031a228c455018d113e22880c68843113c06340038842000a20fc41f0005107620e800288331064001444581ce0c542638505088a0234054850307760f54262850d090225de0d281d292eb09a413e827083af087c0eb41cf843e073a0e9c21f03a5075610f81d484cb0904132429984860a6249fc227127d24ae184892a8fb3089c3ec494f81e2253a49ec417127924b611f892c8127087c04941638456058a0b4c22b02d1070611481c083cb089c0f241e1844e0782164c30b05910b1e18582c6858b0c2c16241bf845206fa48ec227123908e61128238846f089411b42e186120b8216ec30905b90b7e18482de92a303dc4a84933845224ca4b9c07f12e3132421ec4fd0879010e071801d00860304052445b89fa116a23cc4fd08f125be1a6836889ef128427b445988ce11624b6c0f7047510d621a84f692d706040c1858c92d30234054496781ce1344054844d892e11324b2c0f30fc1258e4b18545030e155a4b1c185032218ca4b0c29305ad24fe1e081e0814f25140534919899213ee27e84fa920b039c178831291f30fd41ee48a7913a207c15388a68fc3105c189893f1235078e11381e288c31234230419781fe065a3ecc3c103c5055e0168156816b025405a47d788120df41ea41678456059a3eac22501ee08da09fc13f0fa61f5409e87f28fa7246409c87d6827f1f4c3ec813f0fc121c60a1887091df241447c825911dd11760a0845c920b096c12b890492bf249421147cf8232044c3e7495d8ec21e0c08a87ba92b7102c1ea4959908e045c44c445d865e08fc07e8015025e117412244a18986128221ac4c30869255e2518437891a10da4aac0670151254e019805292a3084c11d4231881a087407982010461253e209831488e303e411d401b803604b202ac50108e1014602a80cd00a106ce11081b2927b087449e44678a1a119a4a6c315014e252e26389498a0a1112493c927095d08f611281c30479251e112823c928b03040244943811e0b624a0c34702ee0d8a141c30d006e0a0a49fc493099b133c266493d81e608ca049c3bd0126074a49ac309044e0f0c20340b9806603e402740b7816e032405c48cd863624d419e48c9834a0ac402c806c8f1b2334464878c92770f042034939877e0f72464c25b119124de1e5833c926b136c28084d2925f127426ec4f909b91176497845c92670e7c03c81be926307640cf492f8a021262496c2b1048910ce271843289ff110426784fe86d70a1c1a5836a92570efc16e4929865a0cf2141c34f050505961158164850b0c341a78284924f143427244a98a0212a2492c50108b913661e6833c8837106c26c41618456058222bc50108ad248e0268921899610b6276842c8477089411d491f805a05e4025491d841a03dc11d491b843a08c2021c01d008521c60a3813b10e11ebe12a825b0f5d24660a48145027e1f4a48bc0f3045d) (ReplayFast.packedGroup 6 0x1c5a13ac2bb057209dc13a84d487f30a8c15a87010e261c74392892d00b616a21f5c0d107fe0c1c1fc87010e460b8c186871b04d61c6437f8713065a005c29982450b361734251849d013e109426e892906720fac1a285b487ff0fe438085d70a661c4a1fcc0d106060c142cf80e70612176c151840307fe1c941fc83a1075a0ad4389871d048a0a5422743f981a20b8c20185dd071e104418980d7899213ec1d340d181a21c8418483f90b3a035c05943f987f20f72150c30b06120a8221ac435070d16762ce82e905e6176a37ec2cf0e3d0d2601883488bb30c2c166871e8b9f0c2c2e745b58826007c4c880e7028e0dc418a45a992ae01a2299c2b10e490dc61b8836288070c2c2d485b5080617640c1870c8807100c1b6830b0b520a34299800f0df9185e30d82e70c2d1f86196898c8b3b1f842ce4993839604da4c8c0170041098e00b832d04c5221e1e083de82130c7c08444df836e0672035c43700d512861cf8886886701b4219849f04890cf625084df0679066e11382290335263e22b8106931b0914497833a8943128449642a7854e091249bc32f126d1c0e0b781850d75042e38182290456042a4c5c1cd0d25262631081790c5113fe27f807e930f04bc4c04985802a00824c1c32f06350b0616082cc93030054011497f86ea0e12381c229044a0714381497d843e0eec269497b87760f5a2e0c0f1005e170418b497981320f0c16e496b81da00342204953811a0eec0e9492381e20c5a48dc20b03ee1a5a44fc4790909118644f825711310f6623083d886bb132426584fb09d60d741d348a589160c4a1aec3f106b911fe23f84d088df039c04782e908de0c4a357c8a50d5e0ba430248a585ce0bcc2ff488780f20b223f0c2e70b3d1f761dc84928fa703b404146df80e61b4a36dc32504b91b4e20886b781da1f4a227c4f70705113603b844c889303c4221c6b700950b1614d82c4807f1124052403d811a087c071803f014a00f4020844f087a01ea01fc447088610f4210803f00f50426002810888bf0d3c22f46cb801a020a361c0bf03a91a2e05480bf00f5194603080e1015118361dc83d68b8309e4258c4b1099516260ca80928a1f06540e942c780f20b1a286c18f031218d2276c46107a9124e206850e891f025c059445f806e059a226c399036510ae215807a889711340554445866e0624206894f0a1a132c1f784ec86cb0bcc22242e184d60b82062c03701890c7618e800708a504be21284a2823f040408f4003825e0014001845e8113017c0444231895610720f4c1ff03d1015e073806304622412013c02700ae01420f4c91b0156112c24940278b1207a436580570d16009c0c288870fba052445241e9804e25b42c4868b03d2060432841e98c1a1624345801d0fba015e0f4828d00ad02d604680b480af015c07685c080af1b6c02b836512461b2a05ac1f712d5015e36d80570c1a07a407a8027091e1b2c34587e1016a1b4c361448f83d203d4013823a80af015c36d436583d2009c238405783d2009c34584710d9607fc02b4071864a003c038423192e202120f4c1e90b12123c013896d12a507a62c4848f0d16009c4b686cb082e0d944bc823103d21b7c36183c1004e1f841f14231882e08c23f0c2e3060e1f8410086de86930d240aa497986ca039236cc307016d1b4e345841303d20392118c5090461123e306858901c61b4c247842d099613f436f86d90621140e2068314891f1944281848e8da71b6c36985889283132c275842d098a119c0c7802d068e25040ab811700951b6601382e305d20f8c1df86d892d70eec0ea44a7894e132a4a9c6cb030a1a2a4a6c00d0095248e0c3868a924301cc48bc0f1001a1f4e18b897101051436209850d129d1b5609b8160885710f421546d38c1a1a2c0c48413003a038c2e086cf801a013435bc921062d0396284891680af105407280570a13124c24bc4cd062d022604480a887d7039c0c4801d129e0fac26580c1085a0122248c3450da911362268508891f0a1c367800f0a0110be03a808287d7039c36943b58fa609e2141c26705050d9607485c086bf099c138c09907860b7a109c36507d60d7a08dc0e70629015e07284151235014e1eb83ef06c1009e32881e700ae046c10986cb0d1605fc20b80f31236124c21780270b12014c007804b092e00bc35b86cf069a0a1c1b34053804e162402b811b04261b2c0f386510d1605fc079841712361244275848f0902124c21782110d861b6c0078325009a012c1b18365028203041f781d4804f015c08d8213060e084436180f5004e0a3413840278d96079c07986510d1605fc20b891b092213ac24784670db6009c02982890769009e01380330d6e0d1c0938154923f00cc0b24917882e246a3e9c26104dd1b4e4a7846f929602aa15bc4cd08dd0a5e01982b68237183432885c10236162400585030da60a5a36ac02f04f11b4e39580a10e790a5e32880570236162428185c10016183414b877e8237170430680e70ca21b4c1718271051a0a2436d86cf064a104c36a834502360d8a369c651002218340738057052e1b4c3bf86510daa0dbc36d46d3851a0a2418886db0d9e132c19284130daa0d142758362852f039c18880e703ce131c2688949092a0a5c365820f0d860234054806306061b4a14bc417052d1b560c1868a8237)) (q (ReplayFast.packedGroup 6 0x1a92194c3290aca06342a24329831e064431441e187ee0f7c0f042a7809e037c117c509045d07860f08147028a1fc20f0c1e1054e0ddc194818d08810dde47488d510560ac41bb86b30c661f8435383cb02e623744718677069e0be413443778322063424d863683c308ec07c8377065213540f084c3079a0c0435944c390c2044c3de437791d2235411d80f9098621bc22788510fe21e6c0898376898720ac49684a3084a1fc43cd804113090c0631b818f0ae10a9e35086a50c52063c24d83d1079a244c48688ff107609ac402890b1322027c21285f709460c1418082a7053e244224dc8e911aa20ac46f83cb125a238c251826b084a1fc44c888dc82bb01b40ae88ce840f00cc0b0415d80da239c0ae81431005057603688e707ee0f7c48a8839034e1a24194818d02ba073642f81130f750576194844f03c221ec26f84d50d26073445f406d840e01b40ae8145028e1f9a220c68903fa1aca0bcc1790ced05761ac83f707fa0f7c1d786b30d6205741ac827f8d120df44634207893601b41fe83af07ee0f7c11c88c504fe061c220820706421bb224dc06d07fa0ebc1fb83df047223140ae8441093607f419086b489370c8435144418642009a20dc3cf0c65100e06480d5009d0dde0208544866b01d435b43298c6e188c0fe82090c5225b42ef419986ea04e602c819880db01b409c427f84fe081c100820b0c1625b4364427f8dba08140fc861f12da1baa0aec3f707be110209fc27f049d041e12d87ec80db01b409f81450286130c3fd88070f8e113c49687d10932045422b850b020e1cda09fc15d022a04643ce8147027e113c3e6415d87ee0f7c285840306b2051c28f86690a3a191409f87f50fda1f0c19a815d125a1f3424c849b063e106c19483770635100e3f988d711d620b4438892d089e126442984570805142e0a6816f02e20d4414485568807041c3ce41eb8cba082c2f3406d83d601b420143cf864218d2036c3f707be01b408a81190ec20d6435983cd0ec501b61fb83df0c6618dc1ac806d0c660d641e7826b09fa010412d854510ae23d4144831f000a005c1a88021029a263c21144fd84b61fea1e7c25b12020f3c47d440383d6100c255c11502321d52201c63306b2235c12d879c83d7100c1fb83df09560464036835903d6078626f81e080db1cdc3df87a90e960ac4496809f034e128c21b842500da000401144ab8c6618dc25585df12da18a40bd89630c4200cc278c0f5009d12ae104862288070fdc1ef840306b218cc35981190f3e1e44255874304d60ac43f087948807235c475882d0562100c08c879c896b01640cb44038c6e18b425a830505f2177c31880e7080512d641687f3016e239405085de840718dc2ef82030c5112c60c586a089571e7c1e5879888831acc0f5868903fa0824350891d0c0107ae3598697095607ac4b686a0827304e4220814502861ffa220c7ef028e238209cc13907ee110408a8859109e0d641ef84b0888318cc1ac88e1121e188c0d3883682731104227813888830fdc26f81e107be11020f0c3f703c2113e0ae81348883137c22084b509aa113c0ae813289ab08ec4b684ab031e03e429c856303ee15c2227c44f06b21acc34b81eb0d41113e45e8879039a113c34b44b582321e5a220c6330c6e189c220835912da23840f5862889631acc1e6885a8957180448d86b2889f0d640c6898b117904e62278145027221e2227c8e1027a21b2220c5df0c6618dc313835903ee2382210c0ed0881107e07486ce883b038c285440385ce1f721b2c1f106c90ffe113893a87f30c0c1ee42fd82820bf2084c11702110fae0fb89528773039c27e401b81fa006a1c2c3590c650bf600a832f02590b1e1cf82c6812f0bf404b4383872206ca16ec315096209ea04bc29b012e0b721b9c0110fa50cee06980cb01650c361b9830d0676096447b430d861a1e8a1b9c373061a1e821b9c8ed0677096c12b8902861b1ed412a87ac86170c3401a80dc86130c2418586c700c21722185c06700c616ea184c5990c1201943084233851a08ca0f4c0e7082e07a216ac33708160d8215dc02f068a09ea068c263065a09cc068833a85730fdc1ee4093811a07bc20880e705d20c4c26484c5098e13ec24089490752024c0d280a88543039c054429981ce02aa0cbc375032d094e0c7804a80b7094c12d830b061a016a129c30b061a094c37d427781e213c213ac0fd1305090e03f841f045d04be0978022820f0c7c0028117020d03461a9828e813b00bc224405b84a61c4200cc0190e25007e20e84ab04c5006639282750e4a0274122849f09ae09dc14c83730e02016c1508383070a018400f801907921c8a00fc2e70e4100661dc809d048a126425a824300ea128c21286f305c6007c00c86fe803f0b540688718803303b418984c9098a10f425e842101060b6400c803b003d0a861d0830b0df909de13b829985421c7213bc725048a126425a83730532016c380427585621c02126c141126d01ae03584a281a30c241868268813b034417183eb0e3e176415182b507f21c04389871d0e4a016c1b9892d093212d414c83b9049a250c25e87230dfe13141e4809d06250936068871f0bb20fe415a871d0e4a0dcc380805b05461c4c4968499096a0a6404783eb077212a420186f306160c3437f8723013a0f241318275049a) (q (ReplayFast.packedGroup 6 0x19d233bc9510b4215143158637081a25ac2e0806504c218b4322c30504dd18e601a834d0cce18e42d686450cf20c04070806107ee0d940408571087a0fe426486770acd19e601a834d0b5a19140ba800b01c201841fb8365010219ec21e83f9099219d433bc2f1062118e601a834d0cce16842a28621060203a401685a10bbe01841a5862b06820d9431b8085062213143a484af04f609543a2436580c208241dc82f309920d9426345738c7206040b585728c7315240b786388c8f191c0b7855a8b5b14ac0ba85ac8ccf157c31181750cd5197631a856f02ea19e2322c53902ea17ba30fc57102ea19ea299c533030605c42d143d985e60ee410483d88a87150c2f545938cd206042c946118c3e1844305461f80c2018c368461180ca186228ec6110a3a17c2308c06100c61a122f3c00b0dbd17664b383148b23070c1d745438c0206042a1430d8a1a060c186429992960a622c6c667030216421a8c351065115ee14982bc889701cc1c142bf871e0afa13fc413062d061e0fd844e82c323bc0b04179830e09fc2b681790d410b0e22582c30bce1a840b986768ab3104c35b450b85a20a6c16744fd8e6e13f440144b1832a158a24dc7bb11fa095c48343b5899a1234187831705c602f41da444b8586179c31940bb811e112c306408587ee0b8c1ee4081810a02ec0404365887a252434540a9817e02a2194c3290c9d0d6e17983b9129602b21a8c6890302161a194c62303121522164c2c90306142a164c5370312177a15ac22f06a218cc2b681750ced088e11183290c6612c42b641c5881a0d92036c2d1059e0ad4164403580da071401a430d8ab2062433341c5861a051c39687eb04b61fa20c3c1c5030e06240b88576861b0d6c467422f845e06240b881830a8d088e24d8223030e06242a7430b85fe0f72161c2c3030e05c40c1863c8587176432d816d0c8909463df813d0ed9077641e81470f9105863db87af0f49035606a81dd02c108d63d987bd04aa1eaa117c22f0aae05ac2bd422f82de060432240d985860942036c23500da036401a41c58e0616340b6857a81bf104449040d983ce0ff418680d90806037c06580cd01f203d40e28215061607040ec8161045e17660bf816b0d7508be117865a861b17642ab816b061a15ea2ecc16f03020c34322449b8936088c2ab429f887a11e427d838300fe06941d1423580da00d40c181710312061c14f823501b2151c186c34f049e0a3c186429f87ee0ff42a7863d01b20d3c06580f5049e072410d83ad07ba0fe417f82cd053e0b222d4c4110b3f03b418b435186a205dc0c7855c8a6716b40bb85a0894f01cc35b43518a8a05f43104301801a1a8a0f0c4a7062d07760ee86d482bb0044314403580da00d40ae83010d1207844a380f70b6e0d44300437788220dda0f0c689046a14cc358863301b215b40f0800b0b6d14ce0e180d90cb90c060ae853300d907862ec87bc82bb00d403683fd0b3e0ebc0f089470a3e03dc286815d0602187c295853906a3018441341e18b3e00d403681e703c2179c0ae8033009e037c07a8351104e018411785f686a316840c685b083c30ff41d783f706a216a40f088d08b3f00d4308806c83c30dfc1be859f07f2078235ac0e706ed1a960f3844e8d2701844b983168c23057430882350d26036435283018f7a1d241be81a506021e1c107819e8d4b03640ae861f0a56057430f80d90d4700442a2461f831e0104402861f06fa067c10786368d27057411a80d90a1a070c32ec19d0cba1e1c3de81a50e911436286856e8cbb04440ce861f0082151408984c310160694426461f900a1f140d287e48c230ff419481c50806036406580f5042a0c2c0e08931040e179e2f3817b031a18822f3c62902ee19c20aec623031a05dc0c786810cd602e42af4035806a0d640ae83fd075e1ac42dac3270c65057601a815d00d9113e079822e82bb0d6434481e707ee18cc08a81190bce057435885b70b6a1ce43b187ab0e9a113c0328061048a261c3b6415d8386057435045e78222067439d8763034a1d4a0aec18b0ada036406f822e806b01b401a815d119d17762db86a10bb703ac11745d987ee16d61bf837d0d4e0fe435945a98abe0644340459f8ace064434d415d922a079c41c88030f7601040ae840301b2037c07c80f5042a0c2c42f8113045e18a2185c3f7089e137c0f2415d8a8a157c08981a510be137c45f403586b600d40ae40d986160364027459d84b2096c47845338d4216dc07581e7045f105c117415d8d1205743194035806a0d6a28fc0f9128d0f3e351818d0c690d6e465825b0f1d0d4635181910add00d601a806c84ff09fc0be817b0ac909fe33881910ab9078635281910ae100d60f381e1046a09fc08782a7006909fe13f81e703c202e41e7818f064615ba13fc1e703c208d41ad81c302220a9c13f803586a218840be8545006a013a13fc0b904fd0a9e08c895c84ff18942d089210a8907861ad832903c205ec0c6862100660a9a0f0c6290d02057608c87bf0e9625740d284df0f1101b6036815d03c209fc0a288c284ff01b40ae81e104fd0dde06b831684ff0fdc1fe83df075e0ddc35986b10a3e09fa1bbc3771186147e1e688d08a3b01942fd450b831e14e2185c4050806013c185803306a113561c883a6893706140c0865a86ef18dc180818d08e2) (ReplayFast.packedGroup 6 0x169c2d985c50b8e079c0ca81510b7200240c081830a6208cc2e9400992a2175c09885d501ee169c2d9823d0b8a24742e3896d03ce16f40ca81510b720eec0d48125025204ac06285cd03a2074c05f8091040e14c400485d3069a04440b14009832a144c2058337068a159c27484ef09ca11e4246897d035e0aec1ca83970011081e088820683a325442eb81310baa03dc2d385b3047a171448e85c712da079c2de819502a216e40d48125018a173424384eb03a2174c1a282d483a304c42ea85bd123a171c07b823d0b8a065424484cd12a2175c2d385b312da079c0a885b9052e14c42068922835325442eb81310baa03dc2d385b3047a171448e85c712da079c2de819502a216e41dd81d1090a12242438475099a11940d4814b07960f2419b85d3046614c4078831482a30eec0b58103024e05440e883f1090e11b40a941318b6625442eb81850b4e25b410682d70ba604c40c0816b0a6208cc2dc4131916e25bc3f18141026221aa16bc183066e22da0fac1f105ad05460fa83bb024e054406080c303aa227c0da415183ea049c1dd815108d611a423c84830d8606d2215c47b0361107600580e900c210ac20e417d82fa0d1c114c41306e20bda010c0410041089e04f8022833708ac0cd82270265066e38a87070e0a11cc09e8229045619b4113866f03361c3c0ca866a88e7042c0a7870487d303f400a8418801303ec00443838b5617ac030864e85af06541dd837d08e611dc240838285270fa41f38293057a0b5c25f84b88afb070c3ea41e381320f0c0f14265865a099200dc0fd003515e6114839d080d15de439887504b21d9a2bac549001a16922b9c011001e14ba276c1df026d0c3e20682ef07020eec276830e882b10540794567868a0d822aec39b05960eb22a1c1910a850afe03a82be8ab703a436545598022156217bc41312450abe0c0841c85530abc49682a905ed10d646483750869153e3be88a904b622520b4c13702d1152e2a7889485570aac44b88b105622062284c55f0d12063c31144c1912e096c3bf40bb81c6082c00e80ba88ab0fdc1b440f381e61422109c325042503ae07480ea855b152c13f42a989821272152c2a9054a229a155c2ad103e0aac40942ad855e0ab444e417382e6063435e401b8662115400d408781ce018c04345559106220412d87708107004404145518e66095439a445384b6095c48440098012114a0bdc6410cb205ec331454f915a0ac440b42a9914e0aa4158889284a3039c128454d8ef6228c12d889088c311843c0877704aa1dd2230c46104b2096c446454b88260dc212ec0e704b9151e04782e90541150e20a821c854b0a9440a45098a1224f229dc2570ff90396079841701c9122e1dc848b01690e0e1c180bf03a514de17d83dc88f711b423d40eb81d6038429f452d81e60c5a04bc411012d0976046825083c3078412e450d81e6039c0768598889b065422644ff809e00cc161408785e2021a239c473035109ee1be841104f50e9e1c7807509fe0e9a214c0630c950d46073808d04fe122c0e7429f80e60e4414f40d785e202a204bc097071e035a194c32903060d42164c2c90a850c36186858c884f164c0c181890ab51026016867287f3103403082f301510326064823a875310241d440d381a624aa1d4c0e707510ed648c8300875308241d440a981c20c4c26484c7087a2524054807e87530bcc1be827b84f60c4a1d2c32106010e8e1788063062225c403e424381d6090a1bdc07301da1a4a121c06103f6090a1b9c3210b690d6e28e85af0b66019c2cb430187520fa41d242df8a1a1ac2159c38100ce0aca14cc4110d6909ee26484c709f6138c1d183ed0fad094614c831084930a341b741fd80ca17a20d6c07306e506161bd837d0b7905fe039816f881a1ada01ac1fd089d00c601a836f00620a3401a416d864e097a09dc25911fd025e2088316810f25cc1884031806a0d340188045808a021c04b817f02d615da04bc56502e61572043c0450a8a151c0b6854e808b01140c0818b02ea19c2022c989030a05bc31e4031806a0d3404b8031030205ac29680110ae60d2c2bc8341008a25b448e895103ce04cc2ba857d077610341da86b70842094424480bf12ed01161a6852d0a76038403083f706ca02042be843d09920f7417183108063025c01a834b069a011429485470aa2021c4b6891d12a2079c2a68647024e0eec018834107fa03b42068317098a119c24084af12fa05640e8827b020206b40c982490a961554056c0790381021e01a8097008a021c1a685730a5214dc030874b028e1c9a043c5290a6e03841a6857300c208142a3834b0aa200c41fb83410276156c1fc855305e20c4426284c7095e252413d8087015904ee294853701c20184102840d05e60d6c16e8087828e095c12c88fc808b0d342b9834b02de168c31f800d005e021c2f0896d123a25440f3863b0c8e0eec00680e9081a1adc49180bf098a132c240842d03aa04ec0224087805e03a41fb8341040a00740308045084e10a4257894904f202b4052826105c6021c04782df0c85025e31c80f7128e00d44b681e712a224741a6866706960fdc1a086770b5a187c20680ed0c8a158c18086b70776108418b807300ea019426385610ad2159c27181c3012e19742b582e70fad19160ba867312d6170403282610c8a)))) (q (q (ReplayFast.packedGroup 6 0xca6497833882d30c943584037869e00dc0b440bb866e102c05d431b86f20c6a18ac0f704790c3e01981f912c90c362d780110c4506fe0ce81e281bb0bc417781be8163103404e40af816202bc06e42f584920b0c018812684ef028c13b42cf80661422162c81b116a069443f42b78062247c161417b80c20202098c13102f50ace445881105622212011c9810046005c432427b85ea0aca12bc209056d07a601981e8845f00cc27a421785620b12100c40f06b906060c0841c808700cc021401b8482006a0ffc1f1061d062e0c580f283bf035c31141dd877e0a520aec15d0b61025604a8216839f218c12d8764837f0b9430e418983fe073c0a08200830722243b9825b110905864448773022e21120a3c8630fb6050444d413d806613e207dc03301f501ae158806a80670414019410783be04ca067c0ed04f5013e06780db009d00ce019822f028e0144144824e806700cc062824f027901361fa81db037d00ce0188369020e00cc12b82ed0172058c0268161084e0b240c481810306077429a41898592109c0c481dd86520df403081dc84af095c0a3c14703ff07fc2a8825b0a75095e088845f049d0956006855682c3083409b404d841e04da019c96f044600cc2788107009a08520a3c14704010136111810703b2077c12a8257051200c416b824f009a0b3c0b0425780a2088a12ac223006600c40888166831314a40c485aa83ff1fdc3fc82590e6104f60e7813d0401051612781608287050c418874904ae20d20a1c14304b609543a341438e8a09644174107820e05140a184fc820f041c0ff4201893616743d482550f61073e2bb8201039e1da2100c25504ae1daa083c201028e041c3f84201861a239a0f0c1e1062a234a0ffc79d028e1cba0f5c1eb03fe08042f6431591b6096c3c9430d84b6235a059c0b3061a14bc0338526861b018c032853c816714c42c180610a81025607a809501650c2e0768011023905c620880f1001e05c206bc065082e07ec06b42fd834a12d20ddc3c1041e0f8200cc22503760062176c39d0b210b7e191830080e300bc1a2807082a322cc44d825b0f05006600c815085af00642bc42bd80320ffa14ac019080d037600c80dc82e70a541c982bc80b7023c0b940258016009200cc01900b6096412a86f885ab0e1c18c84d8858b069421a406b80d624b20d8c3450826124449381b0856f0e0417a83d4853b103448b429b877e0c2a0fbc08f03ed01260788048852f104c1b140bb85da02ea08dc41302350a3614e8978851707fc4b240d385360b1417d80d2850b0da41fe83ae84a707c42c4423b80e601ea11bc3bf0a6d08ce20b852c81df03bc2a1422181c20e8a105c0e706c9081e20683d883ef0bb432841d181d2002c20981d083cb11fc226415980c2002c040407b81d2002c03d414f8822135203cc5bf066e170a036c079073e01b4163414b829e052c0ac855283c307843c8825911a9078612b82550f3503ce20b80f283a300bc22141cf84b621da0e4c30307c106c60c48360835f01842a34071831e01c20d4c1f712d1065e074800b04a5032610780c90fb1064601b8284830b070c11c40cb83860e740df80cb047905de2fb818b0a7103e607c823c82e7039c17485d882e30c9c0f0416b84120fe2095c12b0475058e18682de82b306342c54153873a0ec20a8c4ed080d053e2c7866303161b9a0a5c18f03221962098c1730d7205dc373412b819a059a094c0090b91049e0198166823b09fc26484a50db5041601883688207040c2a280110a55040e007800d0b4102b61cf80ac81f722dc3f1814110d502ae04681f7015503560cf8932817b053c17e409180aa03ec1ba8059063610640828196809b07244994047808e02f40264053844201cc228400980a614c42d3800f0b66169c00480530a6206042cd801d0e5501de1e083e280a716cc05c847100a616e409385c700ee175410785d7030a09242eb85d3066e05c445b4077817201dc2eb85b300a6049407c85b9024e171c107893f046e070c0ce40778b6601dc12485d280ef169c28f81c3012201dc0814091866e102c2de80090b3608240948053024a25ec1eb860d0b8e0ecc2e88099033a079203bc3470306141c27582d480a703e4029823d0baa01dc2eb81850b6602e42dc80770bae00242cd85a702d60b5c2e9813100a101de05c805301f208f42d385d5064e169c2d985b902d611c4107813310d1014e02985d700ee174c2e285bd08e2083c2e381950012166c04681e7039e121423c848708da169c095896f0b7101de02985d70b6617142d38183012201dc1f8832501aa040e05c85b881ab040c0a984590239024607c85bd032a02442e3407780a6175c004859b00ee02340a585c680ef014c2eb85b30b4e060c2e280f90b7a00242cd8205044a05442dc803308e2083c2e381cf090a11e40d981b100ee040406a4151868e040c2158152829703e4048c20f0475014e2d980910ba6014c0c185a682530024179859a80a702442e983370012166c105840b02961194231850709ce0bcc029410d8f0a22d412d889c8123169c2d980910b8a04a42dc8103021a04d441f4131851617341a482b7077104ae08181af0362030c1f8815881230244094c28d069a0db2048c5b902d6169a03bc06f00ee173c06e400981ee25442eb81310baa16f411e891d12da) (q (ReplayFast.packedGroup 6 0x1d22012c00101461d7c04d8025012207341228499124a015405e876b1262264c0a940a3800201bc000811902260244012809b0082202c01980a3075e217c05ac1a7079a05c2051c2450932128c02a8425130a210409b81cb03b20664426409b8122000405181190226026c40540a381220004051809b0e91028e0488001022a1cec04dc2b100dd024600080910232044c42a409180021e9c08a8756804b009439a80250002045439440258f9e000605a87df016a22cc04881610146256404d8149048a128c21b8425072e000404f8024812302d405189590136091424c8055012221a411780c681230e5c05a8931026e02440b782c5039604e2063c245094610940078984816b028c12d895881370e5c158809a81471e143c08775072e0ac41ea8783048a028c24e831906ea13743b7819f039611743b2893102c2052426c40a38f020e5c1ea87510eea0ac411f831f048a126424f849d00aa09d426b84dd0eca04dc0e581990ede24c40b081a70145026e3c283e110950246421876f022e21fa035c7431052096c415404f8bd6007431940098012165403385a4803f090400b801e808b0114027819b04b61bda022c10b020208ac1128044809f0fec2028401044a1c2c1b4804f02f1004e158823f06ea01640b6824500d610cc1e483c70932127c070809b00aa135c17e819912fe01cc05a8391090a12242418479018e0fcc0da8013065602420bac3d706cd05ce0198888814705240b940a182ea028c05087f082eb08d44714173879a0b520b8c16d06320cf20b7c8b506ea21fa0b6c38709ee09120a9c7490f0e06643de414384d209ba09dc1e10276069c0a140db85460b04152403f81b600fa014c2eb005101a60258431052d0006113809f000201a209ac74d1076096c419412f90fa204c0d2889c823b04740fe85e2823b018421440b191821e2c12d88ba80e300cc1c2404585ea0112037c379098501b61da85a8807f13b409a8294805b038c00e803e8053023c4b0401b8b2e00b4300801b0c0a1034076859f0992134421e84fb092a00a42ef81ad016217cc2fb80f90c0617c41be82de809b003408e40298a72003400d8605081a00b4300859f099610b426484a50bbe0b241928071032e107c12f8245005204ba016c01b0c0a103401682490a7201b430185df00160a7408e84a700de05dc2f9818505ae070c0268218823b103414e80df81861122042c00b0fa501b612485390036181403685fd081a03b418b8085099101b612485390bbe006c302840d01da0c5c26284bd0016179c0b785f3017e0e8400d860502e2091c25082c70522142c2ff86af0a21006e076802d078a177c008806d049214e40c585f7023a180c06f841102e20c9c0c883770b521adc21082470bfa0e241f6838d0716132426284cb018602fc25081dd057a129427d8481097a10b402582910bfe17d40b6830102ea0b6c10b801b03ad047608e81530aba17f20a9c06d0bbe092429c818b0bee0bb42f980ed010610e421e847709920c4417181bb0bea11342f8406d8bbe04741e280ed005a145c28a860108260c2c192827f0992132c268843d097613ac24a81ad016217cc2fb806d0c06070c1ce81530a3e077416582c90bfe17f410982ad00ea092c1a18173119901b607685df082609fc2688495016217dc264843d035a17cc1928011094a097c262848109f60c2c12383c5074206441bb83a50ab210842fe83ed017e085c03683a307ca17d40f381d28323177c20880ed012e0cd4191800b054d04762ef821d0bf600b41b480718a72002c07686010592104c17b811d128201c419284c50996091c2f785f9055a12f4216819107de065c1308267018217fc17282d8843b092430084130bbe147400884208163063410e4085887a01d42ad408380ea020a016c59700620aec29c802d001a18041a580850bf202c430242bb8bbe0924300841300620d042cf832506e100b6209803106820bdc26284cb095e10b42758363005a17bc1a785f9013a096415d402d81da00b44a6408581da00c4124834b0a7217e401785df0016012c21684cb010a0c42153c601049214e20dfc20d037d06660d2819882ef00cc0bb40df8b2e17cc06f860282ef05dc2ef41cd854e07321d7c4ab075d0fde20884130d610dce1b9881284d30a6c13443d787ee0f7a1e1c0670c450e5e40d83970e790ce6197833c856f092415b41f383e60f5c19c85de842b0f7410a83e485c30f0c17043ff81ca1a6a170c2e112f10ff63dd81150ec107360e688b286e7206c12d873c827f04fc23041e985d207a20b4c41b06e605a21fcc6810c46063434443f1849213fa1f1c8d91172069441443e1822e22d21ecc63105ce18da1c9c393023204543ae4179806205e4115829487af08140f685e487ab1cac08b87ca875f1e6c089885083bb08940ee43a3841e221a048c1a50121037606e8616825b00740234015802a26044af812c867307bc31341f38bc6188c0f9864882bf03b419c413582be04d21cbc117101106e60dc81db05290d761ae87da872b130445743938f72044c42e4379822a04643b1436d83860b4211ac09f100104ee11a8453027623ca1b2c5010812012a1b0c0f30c510d36019834c86bb1f7c12d872a86530ca4122434d903a20340a087c0869303cc2b24347865e263210ac3c104290ce607880e70a4d) (ReplayFast.packedGroup 6 0x10540b5801b078a01940ae808080cb019403883050d3500d601a86a10492159205cc0e9124502b61ad813480a300040288289049e1182054c08d0a1d025e1ad8018812b0b443c640938c2201aa041c0ed08220c5c26484bb057e10f41c7842f04b20dda03fc66b0abe05f43444071812a02da034c5730ae901560f58202808b03c40344019904a209c12d874080030044000811100aa0d4c01880330032189407c823d0196061416b82b5019a03dc0c981e703b6059400d8627024a0d4200cc0330022000408885a10062188c022862f0736038400c891d078201fa00cc011000200cc08885a10c46006431880ed00aa104c3138071007e006c0f9806105d202a2038c6310c6e0f644528252808b00cc02a8011000204442d080ed00e60e64038847d089a06cc3138193123a032403f40198066004400081110b4203b402a80190c5e01d4022878d03861894311839900e211f422681b30c4e064c48e81e3041e01fe00d816b0c6d01c62098496808b015420980330022000408885a1008a0e741d586250a0a006c1bd8622808b00cc00880010222168400c862f01da015401880e1126a07741d986270c6e188c02282f3003603dc11e827f03ca1892022c1f1043e00cc008800102221684076805508260c4c24984c506aa134c0e2839900360c54312401980660044000811100620e6c49a81dd0c4e18dc00c82cb0c5a07fc311401980020e6c1d64001803201541a98001056a00440188033008a189c03f8637078201c203fc03300320114313805500020d4c167816300220ea448e801a80e3032410780e1025608e40de81c6808b00cc00c804507760ef431b829b0c610116022821f00aa000401980190a8a0bdc262835302c6103c269835506ae0802022c019006601541a9800102c60fb41c4854505ee131c27184c909f60b3c20780110062011401f863706fa07c41e98071060101160e584c71292006c0f981c50c6e07742d081af0c610066000803300aa063c2af852b00aa0d4c00081630066063c191840f002200c4076807f0ac200642b8803f003601841d38569073e03840ee83c10ad6024c2b14019800201541a9816306460df403640018022147c00084710021000601880110032043c02a80310022006429983530066000431a80ed02d209fc26484fb012e053c3178625008a02b200cc127123e00640e3405580660154082863280ab0044088803300aa041435880830d12083400d820f07521aca041c01100aa247401981050036044435880830d220e440b4829881070044088803300aa04143588001047200cc34481b70192247435983a90035015608280110066015400d80f7007e044435886970d661a240f885b7019e0b8c173848f0d59015608280330b6e00cc02a856d002204440b1800b0822108403082ce80ab045c05c8011806605b412482f5056e0b0c0ad80110d4200cc02a84f1003501561248033020100460b6824901ea059c09b82c3029a00cc008818d01060454165862f0242006c02a8622824305b412482c305ea0adc0ad84f0810700440c6816d0492059c17a82c3056e056c01984f103be006a008c0330c52059c076841304fe132421e808302da0924161814d022a059c17a82b702b600cc00884f100ae006a041c0330c5203d40b381370596020c34e4101830e1a2207ac16d0202051401982490d4203d400d8187029504060b68033020218a40a280f50286006a080c16702a603b4191827f0992116c0b3816d05ea0404008812082cf05b412480330b6216840c685b682a700cc1e7414587e205b20a1c1870c4504de0b6805105120512088c00105da044208cc1110001041e158889881e701d42bd4043887610fc4a4842d008502ee2f186230a92193c32980bb0c99037e26284cb090210b40ea80c100950116022819e818b063c208800b01be1b4a01fc3070db208440cf8137007e0cec47c81c1021e03140a1403f823203cc36c815307b60efc088803f04de25d40c4403f87ea041c01f816682a70c1c1ee40f392a203cc0a9816d820a088a079c6d90422054c4a8813701e615943148001021e25bc06286a10d3207442d8416184b61dba0a9c3070806148a03fc52b01da01cc0b08153099212cc171816d0ae2254400d855f00c201fc21c8477037612c4225416d896606ac1dc82e7003615ac2af81bf03ea158a0a9c41101da054a0b0c565082203b40a984c90465054e14f855e829709240a54021806600820a5c03307f104c6098814b029a0452074c00d01d21324265843d085a149209cc0c30179048e019828a822b092408a80f300661a9c0c6862c82330c1c15c4115822a190408bc10f0001045605c869b04921b9c20980330252167c264845b0cb20c940088122822700440bd410b811a074a022c045037102be02280ae81c3011414a40dd811e07a2063c0dd05d20bc417986ee81570bcc07383b9129602aa05ec0e91299028e04d80b1034e208439f825b1045026e0d081a3026902460c980ca80df0034105405580ea105c121402583560672000c0010066024404d80a3004a045405e81cd06b2091424c834700aa1d3c09b873b00de24c40e581990ea502f60008025022a0244051809b00660ebc0e68359048a1f8424e875909ba0cfc1e8839304d61d6a012c0a301360244000802507fa0ebc0378033016a))) (q (ReplayFast.packedGroup 6 0xf040008021033e0062010c0630eea00c43c287830e7a0084395402b80d20c140674021829200aa00cc0a300320144010406b811e0ba4128405184b600c2008c051002101a6028806c80c70144034405d80a201fa02dc0510175015602880ea80a701442bf404d80a21602024c0510a910116028855e808701442c3404180a214f201ec0510a7d00ee028858480631e443ce803b048a126425481e10062093a01dc06b05621e7a018c72f0f2e09cc13e82630f290026028828e800700c41d1896f026611541ee810506de0f1413580030a960d4c44a88ab1142219c1988328800700fc181836d0232000c004834c80630a1422a83dd06060252010c03b11c6239c3f888df0f3609ac46e801702e600c42128020807701ac47488e711aa0b8c13780a1016e0f2c1f282a905a6183c4ba813a806312b427080308043008444440398066051a01ac0af04dd00c602880d0805b0c0c10a402b856202d2009c1a5002500661f1809b0162069c4104011803208b40948055002200ac016861500ea0bdc264843d010a17a2016c055045a04a40af80190056004401682f7099610b408e82af06b500b60088413045a04a417b84c9098e132c21e8949085a00c40cb865f00ea01f401a8041005900d6000804880630304061807d001600ec32580a5099e07bc17182e90caa0a34330402d859a205a015c019045a04a402a8011082600ac2f48045017100ae015801900aa08b4094802d0c5a002401c864a805b0044022800b00861dcc04f827680570064116812900aa057c015820f005a1a1401a86a8805b004402a801903ce08b4094815f0056083c0168413009900b630d801b088a0cdc171802d018d00ae008802b003600cc031402b8056070c06a402b802208b409481e7005600c436086e100e61a540c086548063079c0088413073608b4094805300c2016c01e86e50dc607743478031019100f6116812900c2079c0398195007a0674407405388261a14026c033019100ae1d082f30772132426284c709a210f4240894909c60134037808d077607140d4848b01560fac4ad85210d7e01744bf805309e600ac1f4406f8d821b84030807300f61952026c3b9098a12040e1893303260fac03786c08033015402681c30031015607b80550022104c116812900cb000405c4063845a04a420980b880ab08f4026c1190aa5010e022804c805b09c41af82610362184a008c5d30da200b4008861900a2163c0218006809b002c39e40118022174c01f86f100a201342c74045822204c200cc0b3003100be01783450089013e1b4800100c900b602a8669005a00fc2d586630bd6013c32d80d70c9d013e3348063007e17ac016866305e201442ab81e7041e195c027825c80c719a401f85eb005a16ac3278093040a18ca016c02d0cd20156000840d00a2155c05c85aa805b01442ab802d0cb6001c01f85eb009e037411b8664805b00fc18181bb0cae17ac046864f000e07b40288557070602040164043801608140ac80610085012e1a284130b8100e6102806a802300cc003c0110b6e001c04186aa805300fc00d4011800e1aac2db80750072004400d804b0d66015434b820f00ee0b8c18182ff0d4e1ab40478293120a132426284bb097a00a202ac6890022006c031843d00a9018e3588011003607bc03183e700721214054810b01221a42031c011003616dc3448055087a13242cf40558b6e044c319404b8d1200d42db40118d1200442db40398bba00e4350803f088100e63508417000e1aac2db80750036090c34440078b6e001c3448011806a0042003c0070d6600d434440078d12006c00386a701ae1a8404b8039000e1a9c358837f0159001e02880068073070c08c8632800f00e400d800703ce07bc34b83c10391001e2b68061000e1ab402d81af07ee111c165839b076210f40e1863304761a42003c001000e0fdc05c40398d4203342ed4011807e1aca004c11d0011001e16580708007004400082e3000618a44b282ff00a9000e00882ff0072151400882d30036039c28c851b00020b8c31b840d0772132426284c7099612dc23384af1292138c216862304120714044862705f218b412b838112aa0fbc1db82070182022c02580030c42001c315828301320a4413d400784f20b7413280070461000e0ab800302a900e6008801b007218dc31180350b4100e617182490c66046c26389490b420bec316862300c602fc0434011803618c406580390a8a168400883030c59018e32881e708e1004612486330826018c48284c71292151c0f38471002100e6171801b01c603a4319894f099610b431680390002168408180bd01860882014c02907da03ca074c01b0196038c31683c30c62023c07382e30622131c4a482a103ce0b8c18884cb085a00e4000896f02ea0a1c081836481c70c0c065c631003618dc07382e30b42140c26389490196188a070c7c10fc60ac43ed40d3916a041c40d40cf84fa09ba066c1fb03f2006a054c1ef0151032e10481f6814f00cc00e80e3014d00460088360805b00cc016409981320b82064c01d083d020612a85aa80e30e6c069406d851e1532032c13f0a9900d6000840d006a05ac00d806500a202e42a28505038615bc1be832700d901960288001081a02e42b0810302fd00d620680010172000401a834901da09fc264843d0002) (q (ReplayFast.packedGroup 5 0x16bc02b800b0c45001e003800380660544001802506ba04340a481410306002412d81cf0dea24c4009876e801300cc0a881410e1208bc0098010800700240198151000600cc44c80050eea007c013800d06420062008c93110fd0026001803302a215340048461002e0bb40088119003a008c13e826f000a0be40104009805600cc0a8854d06ba11840a481830012086a015c0330a9d005e0168033002e0ac41b94017805a00cc02880e102920acc49882ab01a6204c3ba887d01fe0dd402c801704d6153200bc0e1111e00ac120832d002e0c74446402d80660432001c00300660012015c0db0a95009601983728047013c0154011809e0042003c04f000d0086027805a803f013c03c4019809e010a002c04f021a0dcc2a681a70aaa060c0a8835d004224c426f802d0eea218c44c88470072001407e80250846136c126839500d209cc13581510046006402f801e804b115c0128108805b0d7411f892d0932128c212802d0f0208bc4248869000a260402f83e8805b24b424c823f02a2096c0e78751027a03f419c832f063e0c6a010c10d06e606941628161025d002602780d90042013c00482810069008613e8068803b013c0044019911e096c3bc400f809a16ec00c86c9001e1b342058064803300642dd804d001a007402682730d920024025826104d900761b7804d050e1b1400e809d00661a0200ec04d081a003c366401986d61b12007c01d001e1a9400c401d8032079c227801d000600640f3800d007e0154030817b12d610ec21e8413129213240d7831105c60f7414d84550dd1003e0168021003a00fc286801903ce08541718311099610b400782370b6200c42e5400f8cb20ffc007812c805b00cc2d84021803a00fc28680030032079c17880670622131c2658949085a151c053829b0d3d007601f801b000600fc10a82e30066143400c81e7061e00f418884c9099610f4216802d00421664006813900f9000e00c81e7007e00bc0198003003a0394304401d807e0854171850d0032079c01983110246132c026842d003a2514128400380060064107802f006600fc00c81e7006e010c02080530092104c19280e7011a0c5c15684c509960fbc14d848109d6075401d8213028211ba01bc033007e00640f380f1006e181c2f1860b001e09fc19284cb045210b427583ef008e084c0a080de806f03c4019801903ce00c400e8037099610b4023800f0536193201bc27f06221b5c1718938805f00fc00c81e70002011400d830d0c46039c07286810006083c003827f064a00bc264805d0d06116c08f803680a300e41a682b101f500c600e806a80430394184401987be) (ReplayFast.packedGroup 3 0x200140018007008a16bc0048027018a188a004c0030b5e001c004868508260c342ae83350d0d00260038003001a01144a784d1092a0024077800e8013000c3118045000e002401380c50b5d002600580090006006c00384130afa16bc18684a70cf9002e001800d000e01144a784c709c6002400d841303ce00fc106868d0cfe0eec4bd8333000600040068007008a253c265842d01e2002c004830d008e005406f400d85de0024001801b007e1a32005c009000600a400582ef00061a32005c003008a001c20980f1129e250400186228013000c02280070826)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14401 : (runProg 6 (evenMask 217) (s14401,get4 s14401 0) p14401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h36 h40 h44 h48 h76 h82 h84 h86 h88 h90 h100 h102 h112 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u66 := (R (R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86) u90 90)
  have u114 := (R (R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86) u90 90)
  have u98 := (R u114 (R u102 (R u66 Z1757 66) 102) 114)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u114 (R u113 (R u82 Z2571 82) 113) 114)
  have u118 := (R u114 (R u113 (R u82 Z2574 82) 113) 114)
  have u122 := (R u114 (R u113 (R u82 Z2576 82) 113) 114)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have good : Claims4 f s14401 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z7031 u70 70) u116 116),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1515,(R u127 Z3259 127),(R Z5085 u86 86)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R (R Z7502 u28 28) u88 88) u98 98),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z2010,Z3589,(R (R Z5329 u86 86) u90 90)⟩,⟨⟨Z917,(R (R (R Z7768 u98 98) u118 118) u122 122),Z917,Z917⟩,(R u102 Z2383 102),Z3866,(R (R Z6160 u74 74) u116 116)⟩,⟨Z1194,Z2984,(R Z4815 u90 90),(R (R (R Z6803 u68 68) u88 88) u116 116)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u38 38),(R (R Z7097 u74 74) u98 98),(R (R Z270 u2 2) u38 38),(R (R Z270 u2 2) u38 38)⟩,(R u63 (R u15 Z1572 15) 63),Z3325,(R (R Z5193 u84 84) u86 86)⟩,⟨⟨Z689,(R (R Z7541 u44 44) u88 88),Z689,Z689⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3639,(R Z5370 u86 86)⟩,⟨(R (R Z994 u18 18) u28 28),(R u36 Z2664 36),(R Z4395 u90 90),(R Z6692 u116 116)⟩,⟨Z1294,Z3071,(R (R (R Z4921 u76 76) u84 84) u86 86),(R (R Z6839 u68 68) u98 98)⟩⟩,⟨⟨⟨Z365,(R Z7304 u116 116),Z365,Z365⟩,(R u49 (R u1 Z1678 1) 49),Z3437,(R Z5215 u84 84)⟩,⟨⟨(R u15 Z732 15),(R (R Z7631 u116 116) u122 122),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2217,Z3745,(R Z5525 u90 90)⟩,⟨Z1086,Z2806,Z4761,(R (R (R Z6736 u28 28) u68 68) u74 74)⟩,⟨Z1393,(R u127 Z3154 127),(R (R Z4977 u76 76) u90 90),(R (R (R Z6887 u70 70) u74 74) u88 88)⟩⟩,⟨⟨⟨Z471,(R (R Z7396 u116 116) u122 122),Z471,Z471⟩,Z1871,Z3525,(R Z5293 u84 84)⟩,⟨⟨(R u15 Z759 15),(R (R Z7716 u40 40) u118 118),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2347,Z3817,Z5591⟩,⟨(R Z1176 u88 88),(R Z2883 u40 40),(R Z4786 u86 86),(R (R Z6777 u68 68) u118 118)⟩,⟨Z1495,(R (R Z3226 u122 122) u128 128),(R Z5058 u84 84),(R (R (R Z6957 u70 70) u88 88) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z7054 u74 74) u88 88),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1519,(R u63 Z3265 63),(R Z5104 u90 90)⟩,⟨⟨(R u15 Z619 15),(R (R Z7519 u88 88) u116 116),(R u15 Z619 15),(R u15 Z619 15)⟩,(R u102 Z2060 102),Z3595,(R (R Z5337 u86 86) u90 90)⟩,⟨⟨Z941,(R (R Z7795 u116 116) u122 122),Z941,Z941⟩,(R u127 (R u79 Z2443 79) 127),Z3879,(R (R Z6389 u88 88) u116 116)⟩,⟨Z1198,Z3018,(R Z4824 u90 90),(R (R Z6816 u68 68) u118 118)⟩⟩,⟨⟨⟨(R u15 Z302 15),(R (R Z7118 u74 74) u98 98),(R u15 Z302 15),(R u15 Z302 15)⟩,(R u127 (R u79 Z1598 79) 127),Z3393,(R (R Z5197 u84 84) u86 86)⟩,⟨⟨Z694,(R (R (R Z7558 u44 44) u88 88) u116 116),Z694,Z694⟩,Z2146,Z3661,(R Z5402 u86 86)⟩,⟨Z1031,(R Z2669 u50 50),(R (R Z4734 u76 76) u84 84),(R (R Z6715 u68 68) u70 70)⟩,⟨(R (R Z1310 u18 18) u28 28),(R (R Z3097 u28 28) u44 44),(R (R Z4931 u76 76) u84 84),(R (R (R Z6846 u68 68) u98 98) u118 118)⟩⟩,⟨⟨⟨(R Z377 u40 40),(R (R Z7317 u88 88) u116 116),(R Z377 u40 40),(R Z377 u40 40)⟩,(R u36 Z1770 36),Z3455,(R (R Z5223 u84 84) u90 90)⟩,⟨⟨(R u79 Z742 79),(R (R (R Z7647 u28 28) u44 44) u98 98),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2241,Z3760,(R Z5539 u90 90)⟩,⟨Z1096,(R u63 Z2826 63),(R (R Z4770 u84 84) u90 90),(R (R (R Z6745 u68 68) u74 74) u116 116)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z3188,(R Z5005 u76 76),(R (R (R Z6900 u70 70) u74 74) u122 122)⟩⟩,⟨⟨⟨(R Z481 u2 2),(R (R Z7408 u88 88) u116 116),(R Z481 u2 2),(R Z481 u2 2)⟩,(R (R (R Z1923 u69 69) u97 97) u117 117),Z3538,(R Z5311 u84 84)⟩,⟨⟨(R u15 Z763 15),(R (R Z7731 u116 116) u122 122),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u48 Z2352 48),Z3828,Z5744⟩,⟨Z1181,(R (R (R (R Z2907 u88 88) u116 116) u118 118) u128 128),(R Z4793 u86 86),(R Z6784 u68 68)⟩,⟨Z1502,(R u63 Z3233 63),(R Z5066 u84 84),(R (R (R Z6972 u28 28) u70 70) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),(R (R Z7084 u74 74) u88 88),(R u36 Z161 36),(R u36 Z161 36)⟩,Z1536,(R u63 (R u48 Z3270 48) 63),Z5141⟩,⟨⟨(R u15 Z630 15),(R (R (R Z7524 u40 40) u88 88) u98 98),(R u15 Z630 15),(R u15 Z630 15)⟩,Z2083,Z3617,(R Z5349 u86 86)⟩,⟨⟨(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115),(R (R Z7841 u116 116) u122 122),(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115),(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115)⟩,(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),Z3885,(R Z6536 u98 98)⟩,⟨Z1202,(R u63 Z3025 63),Z4901,(R (R Z6829 u68 68) u98 98)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R (R Z7134 u74 74) u98 98) u116 116),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1630,Z3399,(R (R Z5203 u84 84) u86 86)⟩,⟨⟨Z713,(R (R Z7563 u88 88) u122 122),Z713,Z713⟩,Z2156,Z3684,(R Z5415 u86 86)⟩,⟨(R (R (R Z1070 u69 69) u81 81) u86 86),(R u49 Z2719 49),(R Z4744 u76 76),(R (R (R Z6721 u68 68) u70 70) u98 98)⟩,⟨(R Z1363 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z4941 u76 76) u86 86),(R (R Z6854 u68 68) u118 118)⟩⟩,⟨⟨⟨(R (R (R Z402 u68 68) u70 70) u88 88),(R Z7350 u116 116),(R (R (R Z402 u68 68) u70 70) u88 88),(R (R (R Z402 u68 68) u70 70) u88 88)⟩,(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),Z3463,(R (R Z5233 u84 84) u90 90)⟩,⟨⟨(R u79 Z746 79),(R (R (R Z7686 u28 28) u116 116) u122 122),(R u79 Z746 79),(R u79 Z746 79)⟩,(R (R (R Z2294 u76 76) u100 100) u112 112),Z3764,(R Z5569 u90 90)⟩,⟨Z1150,(R (R Z2855 u115 115) u117 117),(R Z4776 u84 84),(R (R Z6765 u68 68) u88 88)⟩,⟨Z1469,Z3197,(R Z5037 u76 76),(R (R Z6930 u70 70) u118 118)⟩⟩,⟨⟨⟨(R u15 Z517 15),(R Z7442 u118 118),(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R u102 (R (R Z1976 u70 70) u98 98) 102) u118 118),Z3553,(R Z5316 u86 86)⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R (R Z7739 u98 98) u118 118),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,(R u48 Z2361 48),Z3832,Z5851⟩,⟨Z1186,(R u49 Z2914 49),(R Z4798 u86 86),(R (R (R Z6794 u28 28) u68 68) u88 88)⟩,⟨Z1507,(R u63 Z3241 63),(R (R Z5074 u86 86) u90 90),(R (R Z6989 u70 70) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),(R (R Z7091 u74 74) u88 88),(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1551 u86 86) u90 90),Z3317,Z5175⟩,⟨⟨(R u79 Z660 79),(R (R (R Z7528 u88 88) u98 98) u116 116),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2108,Z3632,(R Z5365 u86 86)⟩,⟨Z989,(R u49 Z2518 49),(R (R Z4189 u84 84) u86 86),(R Z6620 u116 116)⟩,⟨Z1260,(R u63 Z3037 63),(R Z4910 u76 76),(R Z6835 u68 68)⟩⟩,⟨⟨⟨Z353,(R (R (R Z7170 u74 74) u116 116) u118 118),Z353,Z353⟩,(R (R Z1654 u88 88) u128 128),Z3432,(R (R Z5208 u84 84) u90 90)⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R Z7578 u98 98),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,Z2203,Z3718,Z5457⟩,⟨Z1078,(R (R Z2774 u38 38) u50 50),(R Z4752 u86 86),(R (R (R Z6730 u68 68) u70 70) u122 122)⟩,⟨Z1371,(R u63 Z3127 63),(R Z4959 u76 76),(R (R Z6878 u68 68) u116 116)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z7381 u40 40) u118 118),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u36 Z1828 36),Z3508,(R Z5261 u84 84)⟩,⟨⟨(R u79 Z751 79),(R (R Z7696 u98 98) u122 122),(R u79 Z751 79),(R u79 Z751 79)⟩,(R Z2319 u47 47),Z3794,(R Z5579 u90 90)⟩,⟨Z1155,Z2872,(R Z4782 u84 84),(R Z6771 u68 68)⟩,⟨Z1478,Z3203,(R Z5044 u76 76),(R (R Z6948 u70 70) u88 88)⟩⟩,⟨⟨⟨(R u79 Z557 79),(R (R Z7472 u40 40) u118 118),(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z2001 u40 40) u47 47),Z3575,(R Z5325 u86 86)⟩,⟨⟨(R u79 Z792 79),(R (R (R Z7760 u44 44) u98 98) u116 116),(R u79 Z792 79),(R u79 Z792 79)⟩,(R u102 Z2379 102),Z3854,(R (R Z5992 u68 68) u98 98)⟩,⟨Z1190,Z2972,Z4805,(R (R Z6798 u68 68) u88 88)⟩,⟨Z1511,(R u127 Z3255 127),(R Z5080 u86 86),(R (R (R Z6998 u70 70) u98 98) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R Z7034 u70 70) u116 116) u118 118),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1516,(R u127 Z3260 127),(R Z5086 u86 86)⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R (R Z7509 u28 28) u88 88) u116 116),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z2027,Z3591,(R (R Z5332 u86 86) u90 90)⟩,⟨⟨Z922,(R (R Z7779 u40 40) u116 116),Z922,Z922⟩,(R u102 Z2391 102),Z3874,(R Z6246 u28 28)⟩,⟨Z1195,(R Z2986 u50 50),(R Z4819 u90 90),(R (R (R Z6804 u68 68) u88 88) u118 118)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),(R (R Z7104 u74 74) u116 116),(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,(R u63 (R u15 Z1573 15) 63),Z3372,(R (R (R Z5194 u84 84) u86 86) u90 90)⟩,⟨⟨Z690,(R (R (R Z7549 u40 40) u88 88) u116 116),Z690,Z690⟩,Z2136,Z3641,(R Z5371 u86 86)⟩,⟨(R (R Z996 u18 18) u28 28),Z2665,(R Z4413 u90 90),(R (R Z6704 u116 116) u118 118)⟩,⟨Z1295,(R (R Z3094 u28 28) u44 44),(R (R Z4922 u76 76) u84 84),(R (R (R Z6841 u40 40) u68 68) u98 98)⟩⟩,⟨⟨⟨Z374,(R Z7307 u88 88),Z374,Z374⟩,(R u49 (R u1 Z1679 1) 49),Z3451,(R Z5217 u84 84)⟩,⟨⟨(R u15 Z735 15),(R (R Z7640 u28 28) u116 116),(R u15 Z735 15),(R u15 Z735 15)⟩,Z2224,Z3756,(R Z5530 u90 90)⟩,⟨Z1090,(R u63 Z2808 63),Z4765,(R (R Z6737 u68 68) u74 74)⟩,⟨Z1427,(R u127 Z3166 127),(R (R Z4978 u76 76) u90 90),(R (R Z6890 u70 70) u74 74)⟩⟩,⟨⟨⟨Z472,(R (R Z7401 u88 88) u98 98),Z472,Z472⟩,(R Z1894 u38 38),Z3528,(R Z5295 u84 84)⟩,⟨⟨(R u15 Z760 15),(R Z7727 u116 116),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2348,Z3823,Z5633⟩,⟨(R Z1177 u88 88),(R Z2884 u40 40),(R Z4787 u86 86),(R (R Z6778 u68 68) u122 122)⟩,⟨Z1496,(R (R Z3227 u118 118) u128 128),(R (R Z5059 u84 84) u90 90),(R (R (R Z6958 u70 70) u88 88) u122 122)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z7065 u74 74) u116 116),Z158,Z158⟩,Z1520,(R u63 Z3266 63),(R Z5112 u90 90)⟩,⟨⟨(R u15 Z620 15),(R (R Z7521 u88 88) u122 122),(R u15 Z620 15),(R u15 Z620 15)⟩,Z2066,Z3596,(R (R Z5338 u86 86) u90 90)⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u84 84),(R (R Z7816 u116 116) u122 122),(R (R (R Z964 u67 67) u81 81) u84 84),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,(R u127 (R u79 Z2446 79) 127),Z3880,(R (R Z6390 u88 88) u116 116)⟩,⟨Z1199,(R u63 Z3019 63),Z4852,(R (R Z6817 u68 68) u122 122)⟩⟩,⟨⟨⟨(R u15 Z305 15),(R (R Z7125 u74 74) u116 116),(R u15 Z305 15),(R u15 Z305 15)⟩,(R u127 (R u79 Z1599 79) 127),Z3394,(R (R Z5200 u84 84) u86 86)⟩,⟨⟨Z695,(R (R (R Z7559 u44 44) u88 88) u118 118),Z695,Z695⟩,Z2153,Z3665,(R Z5405 u86 86)⟩,⟨Z1032,(R u49 Z2701 49),(R (R Z4735 u76 76) u86 86),(R (R (R Z6717 u68 68) u70 70) u88 88)⟩,⟨Z1341,Z3107,(R (R Z4934 u76 76) u84 84),(R (R (R Z6847 u68 68) u98 98) u122 122)⟩⟩,⟨⟨⟨(R Z378 u40 40),(R (R Z7319 u88 88) u122 122),(R Z378 u40 40),(R Z378 u40 40)⟩,(R u36 Z1773 36),Z3456,(R (R Z5228 u84 84) u90 90)⟩,⟨⟨(R u79 Z743 79),(R (R (R Z7650 u28 28) u98 98) u118 118),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2271,Z3761,(R Z5540 u90 90)⟩,⟨(R Z1098 u18 18),(R u127 Z2840 127),(R Z4771 u84 84),(R (R (R Z6746 u68 68) u74 74) u118 118)⟩,⟨Z1447,Z3194,(R Z5007 u76 76),(R (R Z6918 u70 70) u88 88)⟩⟩,⟨⟨⟨(R Z483 u2 2),(R (R Z7410 u88 88) u122 122),(R Z483 u2 2),(R Z483 u2 2)⟩,(R u102 Z1952 102),Z3539,(R (R Z5313 u86 86) u90 90)⟩,⟨⟨(R u15 Z764 15),(R (R Z7732 u118 118) u122 122),(R u15 Z764 15),(R u15 Z764 15)⟩,Z2355,Z3829,Z5751⟩,⟨Z1183,(R (R (R Z2909 u88 88) u118 118) u128 128),(R Z4794 u86 86),(R (R Z6790 u68 68) u116 116)⟩,⟨Z1504,(R u63 Z3234 63),(R Z5070 u84 84),(R (R (R Z6979 u28 28) u70 70) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),(R (R (R Z7085 u74 74) u88 88) u98 98),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1542,(R u63 (R u48 Z3272 48) 63),Z5165⟩,⟨⟨(R u15 Z634 15),(R (R Z7525 u88 88) u98 98),(R u15 Z634 15),(R u15 Z634 15)⟩,Z2084,Z3618,(R Z5352 u86 86)⟩,⟨⟨Z976,(R (R Z7850 u116 116) u122 122),Z976,Z976⟩,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R Z4095 u76 76),(R (R Z6560 u98 98) u116 116)⟩,⟨Z1235,(R u63 Z3030 63),Z4902,(R Z6830 u68 68)⟩⟩,⟨⟨⟨(R u79 Z334 79),(R (R (R Z7136 u74 74) u98 98) u122 122),(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1631 u28 28),Z3417,(R (R Z5205 u84 84) u86 86)⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R (R (R Z7564 u88 88) u116 116) u118 118),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,(R Z2159 u44 44),Z3686,(R Z5416 u86 86)⟩,⟨(R (R (R Z1071 u81 81) u86 86) u117 117),Z2755,(R Z4745 u76 76),(R (R Z6722 u68 68) u70 70)⟩,⟨(R Z1364 u28 28),Z3124,(R (R Z4945 u76 76) u86 86),(R (R Z6855 u68 68) u122 122)⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u88 88),(R Z7351 u118 118),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3465,(R (R Z5234 u84 84) u90 90)⟩,⟨⟨(R u79 Z747 79),(R Z7688 u98 98),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2295,Z3765,(R Z5570 u90 90)⟩,⟨Z1151,Z2859,(R Z4777 u84 84),(R Z6766 u68 68)⟩,⟨Z1470,Z3199,(R Z5039 u76 76),(R (R Z6932 u70 70) u88 88)⟩⟩,⟨⟨⟨(R u15 Z518 15),(R Z7444 u98 98),(R u15 Z518 15),(R u15 Z518 15)⟩,Z1977,Z3563,(R Z5319 u86 86)⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R Z7740 u98 98) u122 122),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,(R u48 Z2364 48),Z3842,(R Z5942 u116 116)⟩,⟨Z1187,(R u49 Z2920 49),(R Z4799 u90 90),(R (R Z6795 u68 68) u88 88)⟩,⟨Z1508,(R u63 (R Z3247 u47 47) 63),(R Z5075 u86 86),(R (R Z6990 u70 70) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z213 1),(R (R (R Z7092 u74 74) u88 88) u116 116),(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1552 u86 86) u90 90),Z3320,Z5177⟩,⟨⟨Z676,(R (R (R Z7529 u88 88) u98 98) u118 118),Z676,Z676⟩,Z2110,Z3633,(R Z5366 u86 86)⟩,⟨(R (R Z991 u18 18) u28 28),(R (R u49 Z2524 49) u50 50),(R (R Z4191 u84 84) u86 86),(R (R Z6644 u40 40) u116 116)⟩,⟨(R (R (R Z1283 u81 81) u90 90) u121 121),(R u127 Z3050 127),(R Z4914 u76 76),(R (R Z6836 u68 68) u116 116)⟩⟩,⟨⟨⟨Z354,(R (R (R Z7171 u74 74) u116 116) u122 122),Z354,Z354⟩,(R (R Z1656 u88 88) u128 128),Z3433,(R Z5210 u84 84)⟩,⟨⟨(R u15 Z727 15),(R (R Z7596 u98 98) u122 122),(R u15 Z727 15),(R u15 Z727 15)⟩,Z2204,Z3719,Z5461⟩,⟨Z1079,(R (R Z2776 u38 38) u50 50),Z4753,(R (R Z6732 u68 68) u74 74)⟩,⟨Z1376,(R u63 Z3128 63),(R (R Z4968 u76 76) u90 90),(R (R (R Z6881 u68 68) u116 116) u118 118)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R Z7382 u40 40) u122 122),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u36 Z1834 36),Z3510,(R Z5265 u84 84)⟩,⟨⟨(R u79 Z754 79),(R Z7702 u116 116),(R u79 Z754 79),(R u79 Z754 79)⟩,(R Z2321 u47 47),Z3810,(R Z5584 u90 90)⟩,⟨Z1167,Z2877,(R Z4783 u84 84),(R (R Z6772 u40 40) u68 68)⟩,⟨Z1480,Z3213,(R Z5050 u76 76),(R (R (R Z6949 u70 70) u88 88) u98 98)⟩⟩,⟨⟨⟨(R Z586 u28 28),(R (R Z7486 u116 116) u118 118),(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R Z2002 u40 40) u47 47),Z3577,(R Z5326 u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z7764 u98 98) u118 118),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2380,Z3860,(R Z5996 u68 68)⟩,⟨Z1191,Z2977,Z4810,(R (R (R Z6799 u40 40) u68 68) u88 88)⟩,⟨Z1512,(R u127 Z3256 127),(R Z5081 u86 86),(R (R (R Z6999 u70 70) u98 98) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),(R (R (R Z7035 u70 70) u116 116) u122 122),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1517,(R u127 Z3261 127),(R Z5087 u86 86)⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R Z7512 u88 88) u98 98),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z2029,Z3593,(R (R Z5333 u86 86) u90 90)⟩,⟨⟨Z937,(R (R Z7788 u44 44) u116 116),Z937,Z937⟩,(R u102 Z2392 102),Z3875,(R Z6310 u98 98)⟩,⟨Z1196,(R Z2989 u50 50),(R Z4821 u90 90),(R (R (R Z6805 u68 68) u88 88) u122 122)⟩⟩,⟨⟨⟨(R (R Z273 u2 2) u38 38),(R (R (R Z7108 u28 28) u74 74) u98 98),(R (R Z273 u2 2) u38 38),(R (R Z273 u2 2) u38 38)⟩,(R u127 (R u79 Z1589 79) 127),Z3380,(R (R Z5195 u84 84) u86 86)⟩,⟨⟨Z692,(R (R (R Z7550 u40 40) u88 88) u118 118),Z692,Z692⟩,Z2144,Z3654,(R Z5372 u86 86)⟩,⟨Z1023,(R u36 Z2666 36),(R Z4415 u90 90),(R (R Z6708 u116 116) u122 122)⟩,⟨Z1298,(R (R Z3095 u28 28) u44 44),(R (R (R Z4923 u76 76) u84 84) u90 90),(R (R (R Z6843 u44 44) u68 68) u98 98)⟩⟩,⟨⟨⟨(R Z375 u40 40),(R Z7309 u88 88),(R Z375 u40 40),(R Z375 u40 40)⟩,(R (R (R Z1737 u2 2) u38 38) u50 50),Z3452,(R Z5219 u84 84)⟩,⟨⟨(R u15 Z736 15),(R (R Z7641 u28 28) u118 118),(R u15 Z736 15),(R u15 Z736 15)⟩,Z2238,Z3758,(R Z5534 u90 90)⟩,⟨Z1091,(R u63 Z2814 63),(R (R Z4768 u84 84) u86 86),(R (R (R Z6738 u68 68) u74 74) u98 98)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z3177,(R Z4984 u76 76),(R (R (R Z6898 u70 70) u74 74) u116 116)⟩⟩,⟨⟨⟨Z475,(R Z7403 u88 88),Z475,Z475⟩,(R Z1896 u38 38),Z3531,(R Z5304 u84 84)⟩,⟨⟨(R u15 Z761 15),(R Z7728 u118 118),(R u15 Z761 15),(R u15 Z761 15)⟩,(R u48 Z2349 48),Z3826,Z5637⟩,⟨(R Z1179 u88 88),(R Z2885 u40 40),(R Z4788 u86 86),(R (R Z6779 u68 68) u88 88)⟩,⟨Z1499,(R (R (R Z3229 u118 118) u122 122) u128 128),(R Z5061 u84 84),(R (R Z6968 u70 70) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u36 Z159 36),(R (R Z7068 u74 74) u88 88),(R u36 Z159 36),(R u36 Z159 36)⟩,Z1529,(R u63 (R u48 Z3267 48) 63),(R Z5113 u90 90)⟩,⟨⟨(R u15 Z621 15),(R (R Z7522 u88 88) u98 98),(R u15 Z621 15),(R u15 Z621 15)⟩,(R u102 Z2072 102),Z3613,(R (R Z5339 u86 86) u90 90)⟩,⟨⟨(R (R (R Z965 u81 81) u84 84) u115 115),(R (R (R Z7831 u40 40) u116 116) u122 122),(R (R (R Z965 u81 81) u84 84) u115 115),(R (R (R Z965 u81 81) u84 84) u115 115)⟩,(R u127 (R u79 Z2447 79) 127),Z3881,(R (R Z6392 u88 88) u116 116)⟩,⟨Z1200,(R u63 Z3023 63),Z4856,(R (R (R Z6824 u28 28) u44 44) u68 68)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z7126 u74 74) u118 118),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1606,Z3395,(R (R Z5201 u84 84) u86 86)⟩,⟨⟨Z697,(R (R (R Z7560 u44 44) u88 88) u122 122),Z697,Z697⟩,Z2154,Z3670,(R Z5409 u86 86)⟩,⟨Z1046,(R u49 Z2706 49),(R Z4736 u76 76),(R (R (R Z6719 u28 28) u68 68) u70 70)⟩,⟨Z1356,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z4937 u76 76) u86 86),(R (R Z6849 u40 40) u68 68)⟩⟩,⟨⟨⟨(R Z379 u40 40),(R Z7329 u116 116),(R Z379 u40 40),(R Z379 u40 40)⟩,(R (R (R Z1813 u67 67) u97 97) u100 100),Z3458,(R (R Z5230 u84 84) u90 90)⟩,⟨⟨(R u79 Z744 79),(R (R (R Z7679 u28 28) u44 44) u116 116),(R u79 Z744 79),(R u79 Z744 79)⟩,(R (R (R Z2290 u76 76) u100 100) u112 112),Z3762,(R Z5541 u90 90)⟩,⟨Z1129,(R u127 Z2841 127),(R Z4772 u84 84),(R (R (R Z6747 u68 68) u74 74) u122 122)⟩,⟨Z1452,Z3195,(R Z5029 u76 76),(R Z6921 u70 70)⟩⟩,⟨⟨⟨(R Z484 u2 2),(R Z7437 u40 40),(R Z484 u2 2),(R Z484 u2 2)⟩,(R (R u102 (R (R Z1973 u70 70) u98 98) 102) u118 118),Z3540,(R Z5314 u86 86)⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R (R Z7734 u40 40) u98 98),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,Z2358,Z3830,Z5752⟩,⟨Z1184,(R (R (R Z2910 u88 88) u116 116) u128 128),(R Z4796 u86 86),(R (R Z6792 u68 68) u122 122)⟩,⟨Z1505,(R u63 Z3237 63),(R Z5072 u84 84),(R (R Z6982 u70 70) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z200 1),(R (R Z7089 u74 74) u88 88),(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z1547 u86 86) u90 90),(R u63 Z3273 63),Z5172⟩,⟨⟨(R u79 Z647 79),(R (R (R Z7526 u44 44) u88 88) u98 98),(R u79 Z647 79),(R u79 Z647 79)⟩,Z2095,Z3619,(R Z5356 u86 86)⟩,⟨⟨Z977,(R (R (R Z7852 u116 116) u118 118) u122 122),Z977,Z977⟩,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R Z4125 u86 86),(R (R Z6562 u98 98) u118 118)⟩,⟨Z1236,(R u63 Z3031 63),(R (R Z4904 u76 76) u84 84),(R Z6831 u68 68)⟩⟩,⟨⟨⟨(R u79 Z335 79),(R (R Z7142 u74 74) u116 116),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1644,Z3418,(R (R Z5206 u84 84) u86 86)⟩,⟨⟨(R Z721 u70 70),(R (R (R Z7565 u88 88) u116 116) u122 122),(R Z721 u70 70),(R Z721 u70 70)⟩,Z2163,Z3697,(R Z5417 u86 86)⟩,⟨(R (R (R (R Z1072 u69 69) u81 81) u86 86) u117 117),Z2762,(R Z4748 u76 76),(R (R (R Z6728 u68 68) u70 70) u116 116)⟩,⟨(R Z1366 u28 28),(R u63 Z3125 63),(R (R Z4946 u76 76) u86 86),(R (R (R Z6866 u40 40) u68 68) u116 116)⟩⟩,⟨⟨⟨(R (R (R Z405 u68 68) u70 70) u88 88),(R (R Z7359 u98 98) u116 116),(R (R (R Z405 u68 68) u70 70) u88 88),(R (R (R Z405 u68 68) u70 70) u88 88)⟩,(R u36 Z1821 36),Z3467,(R Z5251 u84 84)⟩,⟨⟨(R u79 Z748 79),(R (R Z7694 u98 98) u116 116),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2313,Z3773,(R Z5575 u90 90)⟩,⟨Z1153,Z2863,(R Z4778 u84 84),(R Z6768 u68 68)⟩,⟨Z1471,Z3200,(R Z5040 u76 76),(R Z6935 u70 70)⟩⟩,⟨⟨⟨(R u15 Z519 15),(R (R Z7450 u98 98) u116 116),(R u15 Z519 15),(R u15 Z519 15)⟩,Z1989,Z3566,(R Z5320 u86 86)⟩,⟨⟨(R u79 Z786 79),(R (R Z7746 u98 98) u118 118),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2367,Z3847,(R (R Z5973 u68 68) u88 88)⟩,⟨Z1188,(R u49 Z2921 49),Z4801,(R (R (R Z6796 u68 68) u88 88) u98 98)⟩,⟨Z1509,(R u127 Z3253 127),(R Z5076 u86 86),(R (R Z6991 u70 70) u122 122)⟩⟩⟩,⟨⟨⟨⟨Z261,(R (R (R Z7093 u74 74) u88 88) u118 118),Z261,Z261⟩,(R u63 (R u15 Z1563 15) 63),Z3321,Z5186⟩,⟨⟨Z682,(R (R (R Z7530 u88 88) u98 98) u122 122),Z682,Z682⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3635,(R Z5367 u86 86)⟩,⟨(R (R Z992 u18 18) u28 28),(R u49 Z2597 49),(R Z4241 u84 84),(R Z6664 u116 116)⟩,⟨(R (R (R (R Z1285 u73 73) u81 81) u90 90) u121 121),(R u127 Z3051 127),(R Z4916 u76 76),(R (R Z6837 u68 68) u118 118)⟩⟩,⟨⟨⟨Z356,(R (R (R Z7172 u74 74) u118 118) u122 122),Z356,Z356⟩,(R (R Z1657 u88 88) u128 128),Z3434,(R Z5211 u84 84)⟩,⟨⟨(R u15 Z728 15),(R (R Z7616 u40 40) u118 118),(R u15 Z728 15),(R u15 Z728 15)⟩,(R (R Z2212 u44 44) u47 47),Z3733,Z5491⟩,⟨Z1080,(R (R Z2778 u38 38) u50 50),(R Z4754 u90 90),(R (R (R Z6734 u68 68) u74 74) u88 88)⟩,⟨Z1382,(R u63 Z3140 63),(R (R Z4972 u76 76) u90 90),(R (R (R Z6882 u68 68) u116 116) u122 122)⟩⟩,⟨⟨⟨Z460,(R Z7392 u116 116),Z460,Z460⟩,(R (R (R u36 Z1843 36) u40 40) u44 44),Z3517,(R Z5267 u84 84)⟩,⟨⟨(R u79 Z757 79),(R Z7709 u116 116),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2344,Z3813,(R Z5585 u90 90)⟩,⟨Z1168,(R Z2880 u40 40),(R Z4784 u86 86),(R Z6775 u68 68)⟩,⟨Z1481,(R (R (R Z3224 u118 118) u122 122) u128 128),(R Z5056 u76 76),(R (R (R Z6952 u40 40) u70 70) u88 88)⟩⟩,⟨⟨⟨(R Z587 u44 44),(R (R Z7491 u88 88) u98 98),(R Z587 u44 44),(R Z587 u44 44)⟩,Z2004,Z3578,(R (R Z5327 u86 86) u90 90)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z7766 u98 98) u116 116) u118 118),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2381,Z3861,(R (R Z6020 u68 68) u116 116)⟩,⟨Z1192,Z2978,Z4812,(R (R (R Z6801 u44 44) u68 68) u88 88)⟩,⟨Z1513,(R u127 Z3257 127),(R Z5082 u86 86),(R (R Z7006 u70 70) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z92 1),(R (R (R Z7036 u70 70) u118 118) u122 122),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1518,(R (R u127 Z3263 127) u128 128),(R Z5103 u90 90)⟩,⟨⟨Z618,(R (R Z7515 u40 40) u88 88),Z618,Z618⟩,(R u102 Z2059 102),Z3594,(R (R Z5334 u86 86) u90 90)⟩,⟨⟨Z940,(R (R Z7794 u116 116) u118 118),Z940,Z940⟩,(R u102 Z2394 102),Z3877,(R (R Z6362 u88 88) u98 98)⟩,⟨Z1197,(R Z2990 u50 50),(R Z4823 u90 90),(R (R Z6815 u68 68) u116 116)⟩⟩,⟨⟨⟨Z300,(R (R (R Z7115 u28 28) u74 74) u116 116),Z300,Z300⟩,(R u127 (R u79 Z1595 79) 127),Z3392,(R (R Z5196 u84 84) u86 86)⟩,⟨⟨Z693,(R (R Z7556 u88 88) u122 122),Z693,Z693⟩,Z2145,Z3656,(R Z5400 u86 86)⟩,⟨Z1025,(R u36 Z2667 36),(R Z4733 u76 76),(R (R (R Z6713 u68 68) u70 70) u74 74)⟩,⟨Z1307,(R (R Z3096 u28 28) u44 44),(R (R Z4930 u76 76) u84 84),(R (R (R Z6845 u68 68) u98 98) u116 116)⟩⟩,⟨⟨⟨(R Z376 u40 40),(R (R Z7310 u88 88) u98 98),(R Z376 u40 40),(R Z376 u40 40)⟩,Z1765,Z3454,(R Z5221 u84 84)⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z7642 u28 28) u122 122),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,Z2240,Z3759,(R Z5535 u90 90)⟩,⟨Z1092,(R u63 Z2815 63),(R Z4769 u84 84),(R (R Z6739 u68 68) u74 74)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z3182,(R Z4995 u76 76),(R (R (R Z6899 u70 70) u74 74) u118 118)⟩⟩,⟨⟨⟨Z478,(R (R Z7406 u44 44) u88 88),Z478,Z478⟩,(R u102 Z1899 102),Z3536,(R Z5310 u84 84)⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R (R Z7730 u116 116) u118 118),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,(R u48 Z2351 48),Z3827,Z5735⟩,⟨(R Z1180 u88 88),(R (R (R Z2906 u116 116) u118 118) u128 128),(R Z4792 u86 86),(R (R Z6783 u68 68) u98 98)⟩,⟨Z1500,(R u63 Z3232 63),(R Z5062 u84 84),(R (R Z6971 u28 28) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u36 Z160 36),(R (R Z7082 u74 74) u88 88),(R u36 Z160 36),(R u36 Z160 36)⟩,Z1530,(R u63 Z3269 63),(R Z5114 u90 90)⟩,⟨⟨(R u15 Z622 15),(R (R Z7523 u88 88) u98 98),(R u15 Z622 15),(R u15 Z622 15)⟩,(R (R Z2081 u100 100) u112 112),Z3614,(R Z5345 u86 86)⟩,⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u115 115),(R (R (R Z7832 u40 40) u118 118) u122 122),(R (R (R (R Z966 u67 67) u81 81) u84 84) u115 115),(R (R (R (R Z966 u67 67) u81 81) u84 84) u115 115)⟩,(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),Z3882,(R Z6410 u98 98)⟩,⟨Z1201,(R u63 Z3024 63),Z4886,(R (R (R Z6827 u28 28) u68 68) u118 118)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z7128 u74 74) u98 98),(R u15 Z309 15),(R u15 Z309 15)⟩,(R Z1629 u28 28),Z3397,(R (R Z5202 u84 84) u86 86)⟩,⟨⟨Z707,(R (R Z7561 u88 88) u116 116),Z707,Z707⟩,Z2155,Z3680,(R Z5411 u86 86)⟩,⟨Z1048,(R u49 Z2707 49),(R (R Z4737 u76 76) u90 90),(R (R Z6720 u68 68) u70 70)⟩,⟨(R Z1362 u28 28),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z4938 u76 76) u86 86) u90 90),(R (R Z6851 u44 44) u68 68)⟩⟩,⟨⟨⟨(R (R (R Z400 u68 68) u70 70) u88 88),(R Z7346 u40 40),(R (R (R Z400 u68 68) u70 70) u88 88),(R (R (R Z400 u68 68) u70 70) u88 88)⟩,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),Z3460,(R (R Z5232 u84 84) u90 90)⟩,⟨⟨(R u79 Z745 79),(R (R (R Z7685 u28 28) u116 116) u118 118),(R u79 Z745 79),(R u79 Z745 79)⟩,(R (R (R Z2293 u76 76) u100 100) u112 112),Z3763,(R Z5564 u90 90)⟩,⟨Z1130,(R u127 Z2852 127),(R Z4773 u84 84),(R Z6764 u68 68)⟩,⟨Z1468,Z3196,(R Z5036 u76 76),(R (R Z6929 u70 70) u116 116)⟩⟩,⟨⟨⟨Z512,(R Z7441 u116 116),Z512,Z512⟩,(R (R u102 (R (R Z1975 u70 70) u98 98) 102) u118 118),Z3542,(R Z5315 u86 86)⟩,⟨⟨(R u15 Z766 15),(R (R Z7736 u44 44) u98 98),(R u15 Z766 15),(R u15 Z766 15)⟩,(R u48 Z2360 48),Z3831,Z5846⟩,⟨Z1185,(R (R (R (R Z2911 u88 88) u116 116) u118 118) u128 128),(R Z4797 u86 86),(R (R Z6793 u68 68) u88 88)⟩,⟨Z1506,(R u63 Z3238 63),(R Z5073 u86 86),(R (R Z6985 u40 40) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),(R (R (R Z7090 u44 44) u74 74) u88 88),(R u1 Z201 1),(R u1 Z201 1)⟩,(R (R Z1548 u86 86) u90 90),(R u63 (R u48 Z3274 48) 63),Z5173⟩,⟨⟨(R u79 Z648 79),(R (R Z7527 u88 88) u98 98),(R u79 Z648 79),(R u79 Z648 79)⟩,Z2107,Z3620,(R Z5360 u86 86)⟩,⟨Z980,(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R Z4127 u86 86),(R Z6592 u116 116)⟩,⟨Z1259,(R u63 Z3036 63),(R (R Z4905 u76 76) u86 86),(R (R Z6832 u40 40) u68 68)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R (R (R Z7156 u40 40) u74 74) u118 118),(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1653 u88 88),Z3420,(R (R Z5207 u84 84) u86 86)⟩,⟨⟨(R (R Z722 u70 70) u74 74),(R (R (R Z7566 u88 88) u118 118) u122 122),(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,(R (R (R Z2187 u74 74) u98 98) u122 122),Z3710,(R Z5429 u90 90)⟩,⟨(R (R (R (R Z1074 u69 69) u81 81) u86 86) u117 117),Z2768,(R Z4751 u84 84),(R (R (R Z6729 u68 68) u70 70) u118 118)⟩,⟨Z1369,(R u63 Z3126 63),(R (R Z4949 u76 76) u86 86),(R (R (R Z6875 u44 44) u68 68) u116 116)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R Z7360 u98 98) u118 118),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u36 Z1822 36),Z3498,(R Z5255 u84 84)⟩,⟨⟨(R u79 Z750 79),(R (R Z7695 u98 98) u118 118),(R u79 Z750 79),(R u79 Z750 79)⟩,(R Z2318 u47 47),Z3774,(R Z5578 u90 90)⟩,⟨Z1154,Z2866,(R Z4781 u84 84),(R (R Z6769 u68 68) u98 98)⟩,⟨Z1473,Z3201,(R Z5041 u76 76),(R (R Z6944 u70 70) u118 118)⟩⟩,⟨⟨⟨(R u15 Z531 15),(R Z7458 u116 116),(R u15 Z531 15),(R u15 Z531 15)⟩,Z1990,Z3572,(R Z5324 u86 86)⟩,⟨⟨(R u79 Z787 79),(R (R (R Z7751 u40 40) u98 98) u116 116),(R u79 Z787 79),(R u79 Z787 79)⟩,(R Z2373 u38 38),Z3848,(R (R Z5974 u68 68) u88 88)⟩,⟨Z1189,Z2966,Z4802,(R (R Z6797 u68 68) u88 88)⟩,⟨Z1510,(R u127 Z3254 127),(R Z5077 u86 86),(R (R Z6992 u70 70) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R Z269 u2 2) u38 38),(R (R (R Z7094 u74 74) u88 88) u122 122),(R (R Z269 u2 2) u38 38),(R (R Z269 u2 2) u38 38)⟩,(R u63 (R u15 Z1569 15) 63),Z3323,Z5191⟩,⟨⟨Z688,(R (R Z7536 u88 88) u116 116),Z688,Z688⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3637,(R Z5368 u86 86)⟩,⟨(R Z993 u18 18),(R u49 Z2598 49),(R Z4243 u84 84),(R (R Z6680 u44 44) u116 116)⟩,⟨(R (R (R (R Z1286 u73 73) u81 81) u90 90) u121 121),(R u127 Z3063 127),(R Z4920 u76 76),(R (R Z6838 u68 68) u122 122)⟩⟩,⟨⟨⟨Z359,(R Z7293 u88 88),Z359,Z359⟩,(R u49 (R u1 Z1669 1) 49),Z3436,(R Z5214 u84 84)⟩,⟨⟨(R u15 Z731 15),(R (R Z7630 u116 116) u118 118),(R u15 Z731 15),(R u15 Z731 15)⟩,(R (R Z2214 u44 44) u47 47),Z3735,(R Z5514 u90 90)⟩,⟨Z1085,(R (R Z2779 u38 38) u50 50),Z4757,(R (R Z6735 u68 68) u74 74)⟩,⟨Z1390,(R u127 Z3153 127),(R (R Z4976 u76 76) u90 90),(R (R (R Z6883 u68 68) u118 118) u122 122)⟩⟩,⟨⟨⟨Z465,(R (R Z7395 u116 116) u118 118),Z465,Z465⟩,(R (R (R u36 Z1844 36) u40 40) u44 44),Z3524,(R Z5292 u84 84)⟩,⟨⟨Z758,(R (R Z7715 u40 40) u116 116),Z758,Z758⟩,Z2345,Z3816,(R Z5586 u90 90)⟩,⟨Z1171,(R Z2882 u40 40),(R (R Z4785 u86 86) u90 90),(R (R Z6776 u68 68) u116 116)⟩,⟨Z1482,(R (R (R Z3225 u118 118) u122 122) u128 128),(R (R Z5057 u84 84) u86 86),(R (R (R Z6956 u70 70) u88 88) u116 116)⟩⟩,⟨⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z7498 u88 88) u116 116),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z2009,Z3579,(R (R Z5328 u86 86) u90 90)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z7767 u98 98) u116 116) u122 122),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u102 Z2382 102),Z3863,(R (R Z6092 u70 70) u116 116)⟩,⟨Z1193,Z2981,(R Z4814 u90 90),(R (R Z6802 u68 68) u88 88)⟩,⟨Z1514,(R u127 Z3258 127),(R Z5083 u86 86),(R (R (R Z7020 u40 40) u70 70) u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14401 ok14401)
