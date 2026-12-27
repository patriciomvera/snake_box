import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s16719 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136354072559706) (lf 90117) (lf 90117)) (node (lf 1433647) (lf 945830694713180168) (lf 1433647) (lf 1433647)) (lf 1892581) (lf 3293509)) (node (node (lf 13624500363) (lf 81370235961356) (lf 13624500363) (lf 13624500363)) (node (lf 35738222026781) (lf 828743701471100948) (lf 35738222026781) (lf 35738222026781)) (lf 16980517101) (lf 16912769148)) (node (node (lf 10330428900450345582600) (lf 14966734898) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 13893197963) (lf 107763548586026) (lf 13893197963) (lf 13893197963)) (lf 8121147479) (lf 16107044888)) (node (node (lf 56628540203047) (lf 1062964968028889170) (lf 56628540203047) (lf 56628540203047)) (node (lf 134704470204565) (lf 9002956965054864048184) (lf 134704470204565) (lf 134704470204565)) (lf 2105567) (lf 9150404808059149271080))) (node (node (node (lf 1597575) (lf 1080977167783559246) (lf 1597575) (lf 1597575)) (node (lf 1089973376620322978) (lf 6979616780) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 7047258149) (lf 3391835)) (node (node (lf 13892968591) (lf 134155384815628) (lf 13892968591) (lf 13892968591)) (node (lf 138551150084252) (lf 11140382756) (lf 138551150084252) (lf 138551150084252)) (lf 8855513644349823500462) (lf 774698305040252944)) (node (node (lf 103914386186389) (lf 1564776) (lf 103914386186389) (lf 103914386186389)) (node (lf 1071978770998018190) (lf 111063023042616) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 13872528070710259515448) (lf 9297915703657241051164)) (node (node (lf 31338833174565) (lf 74772964802568) (lf 31338833174565) (lf 31338833174565)) (node (lf 9076798002144061571222) (lf 118760544206918) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8658034753) (lf 116559775957036))) (node (node (node (lf 1105927) (lf 1135026961187078234) (lf 1105927) (lf 1105927)) (node (lf 9076653868811560468630) (lf 945857082320945164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15503777959) (lf 3195245)) (node (node (lf 10403094675) (lf 1826852) (lf 10403094675) (lf 10403094675)) (node (lf 1663171) (lf 97863514603556) (lf 1663171) (lf 1663171)) (lf 7718199347) (lf 9298086833846011674640)) (node (node (lf 1826971) (lf 122610043519032) (lf 1826971) (lf 1826971)) (node (lf 102158438020455122562727954) (lf 108864805060676) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16980599027) (lf 9297996768450533867548)) (node (node (lf 12349415560) (lf 909801896485879816) (lf 12349415560) (lf 12349415560)) (lf 999919527894007962) (lf 3293453) (lf 9298086849239174463532))) (node (node (node (lf 2751668233) (lf 882780300131205128) (lf 2751668233) (lf 2751668233)) (node (lf 16644513960) (lf 9932406804) (lf 16644513960) (lf 16644513960)) (lf 15906726059) (lf 3391869)) (node (node (lf 954848892909928580) (lf 134155384815652) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7047012421) (lf 115455700910116) (lf 7047012421) (lf 7047012421)) (lf 13724918087124272316500) (lf 981877083783626776)) (node (node (lf 10805813393) (lf 1004418178912763974) (lf 10805813393) (lf 10805813393)) (node (lf 64327135158341) (lf 1769564) (lf 64327135158341) (lf 64327135158341)) (lf 139105067245757) (lf 774711499179786280)) (node (node (lf 1417261) (lf 111059801817096) (lf 1417261) (lf 1417261)) (lf 12839492374438441861148) (lf 3162407) (lf 138550948364346)))) (node (node (node (node (lf 155659) (lf 136355548954736) (lf 155659) (lf 155659)) (node (lf 131403384971407) (lf 828743699054886924) (lf 131403384971407) (lf 131403384971407)) (lf 1876131) (lf 3195211)) (node (node (lf 9887652997286160605194) (lf 1826828) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 68723570860061) (lf 882786897804951572) (lf 68723570860061) (lf 68723570860061)) (lf 16980484269) (lf 116559172075604)) (node (node (lf 12550643867) (lf 13154115652) (lf 12550643867) (lf 12550643867)) (node (lf 1654980) (lf 11409358890) (lf 1654980) (lf 1654980)) (lf 16712130791) (lf 1116992771199516696)) (node (node (lf 96218610196615) (lf 129756868477023) (lf 96218610196615) (lf 96218610196615)) (node (lf 1098995421161226388) (lf 972885284268572732) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2056415) (lf 92365419708456))) (node (node (node (lf 872488965) (lf 963886874932985940) (lf 872488965) (lf 872488965)) (node (lf 1499191) (lf 118758664650764) (lf 1499191) (lf 1499191)) (lf 7852564549) (lf 3277149)) (node (node (lf 1140957193) (lf 1004411578487455764) (lf 1140957193) (lf 1140957193)) (node (lf 1564859) (lf 945849385739436068) (lf 1564859) (lf 1564859)) (lf 140753663541484) (lf 9297933711458680799248)) (node (node (lf 103364831715482) (lf 15838576735) (lf 103364831715482) (lf 103364831715482)) (node (lf 7584096335) (lf 12348883000) (lf 7584096335) (lf 7584096335)) (lf 136905775325369) (lf 8855211860285916020764)) (node (node (lf 57728185999399) (lf 6272559592575707807752) (lf 57728185999399) (lf 57728185999399)) (node (lf 14564376788) (lf 111057654480970) (lf 14564376788) (lf 14564376788)) (lf 17249050865) (lf 136350985551916))) (node (node (node (lf 4765048839) (lf 74773166129160) (lf 4765048839) (lf 4765048839)) (node (lf 66524816023607) (lf 945866977925742604) (lf 66524816023607) (lf 66524816023607)) (lf 8121032745) (lf 3342701)) (node (node (lf 12013756563) (lf 108858027065380) (lf 12013756563) (lf 12013756563)) (node (lf 15369543813) (lf 101162049536036) (lf 15369543813) (lf 15369543813)) (lf 16443662515) (lf 1134986279256850448)) (node (node (lf 1564815) (lf 1004413780731969604) (lf 1564815) (lf 1564815)) (node (lf 118211795902611) (lf 13154189380) (lf 118211795902611) (lf 118211795902611)) (lf 16846315739) (lf 8043735265026314502172)) (node (node (lf 102816082665643) (lf 1098953083654012936) (lf 102816082665643) (lf 102816082665643)) (lf 53332555817045) (lf 3293461) (lf 1116987273641721900))) (node (node (node (lf 756683911430455428) (lf 909801897895477256) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 138001394393267) (lf 81370034765844) (lf 138001394393267) (lf 138001394393267)) (lf 15772246187) (lf 10939924496)) (node (node (lf 3691192343) (lf 1004410480183771174) (lf 3691192343) (lf 3691192343)) (node (lf 860229) (lf 6980075556) (lf 860229) (lf 860229)) (lf 136905641320661) (lf 819749693805658136)) (node (node (lf 352291) (lf 1062972120894373958) (lf 352291) (lf 352291)) (node (lf 51132995510293) (lf 852060) (lf 51132995510293) (lf 51132995510293)) (lf 141304224653501) (lf 774711501327269928)) (node (node (lf 33538124898317) (lf 9127657480) (lf 33538124898317) (lf 33538124898317)) (lf 778327) (lf 3162419) (lf 16107044928)))) (node (node (node (node (lf 1106053) (lf 102261024358458) (lf 1106053) (lf 1106053)) (node (lf 1071961176664227982) (lf 81370034634764) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1990891) (lf 3342667)) (node (node (lf 9731956875) (lf 111057050353676) (lf 9731956875) (lf 9731956875)) (node (lf 68723570745373) (lf 909808495569223700) (lf 68723570745373) (lf 68723570745373)) (lf 16175194343) (lf 9663873040)) (node (node (lf 14698373275) (lf 13557555274) (lf 14698373275) (lf 14698373275)) (node (lf 1933508) (lf 93465468436522) (lf 1933508) (lf 1933508)) (lf 16577880247) (lf 1117012562409111576)) (node (node (lf 127004935774343) (lf 129749620613212) (lf 127004935774343) (lf 127004935774343)) (node (lf 119311441748167) (lf 1098997068951617596) (lf 119311441748167) (lf 119311441748167)) (lf 1958111) (lf 8855364989270316662824))) (node (node (node (lf 2483134469) (lf 1080980466318442580) (lf 2483134469) (lf 2483134469)) (node (lf 101717107957911) (lf 13153894412) (lf 101717107957911) (lf 101717107957911)) (lf 15906676933) (lf 3440993)) (node (node (lf 10738606216) (lf 122610043224084) (lf 10738606216) (lf 10738606216)) (node (lf 11806492703664705601568) (lf 13153894436) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 17181843694) (lf 131951059927056)) (node (node (lf 86441664369572614215221262) (lf 1004411580500721714) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 794641) (lf 108864268189756) (lf 794641) (lf 794641)) (lf 141303956054201) (lf 113260167282716)) (node (node (lf 57727112224777) (lf 7453151213295266594824) (lf 57727112224777) (lf 57727112224777)) (node (lf 16644776148) (lf 115455700992082) (lf 16644776148) (lf 16644776148)) (lf 3187075) (lf 9150404810258172526636))) (node (node (node (lf 13355786375) (lf 122604673597448) (lf 13355786375) (lf 13355786375)) (node (lf 35737953443865) (lf 115455700910092) (lf 35737953443865) (lf 35737953443865)) (lf 7315742795) (lf 3309941)) (node (node (lf 46731190542357) (lf 115454224359460) (lf 46731190542357) (lf 46731190542357)) (node (lf 127008023109831) (lf 945864778902454308) (lf 127008023109831) (lf 127008023109831)) (lf 16846315699) (lf 981870486713761816)) (node (node (lf 2214830105) (lf 122610043617348) (lf 2214830105) (lf 2214830105)) (node (lf 8043744303020015894674) (lf 13288308806) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16846119099) (lf 9298113862040845713436)) (node (node (lf 129205167038635) (lf 6567806576947399835656) (lf 129205167038635) (lf 129205167038635)) (lf 51133398294557) (lf 3490073) (lf 1116988373153087534))) (node (node (node (lf 1138699) (lf 118756383383560) (lf 1138699) (lf 1138699)) (node (lf 138001260109995) (lf 107762072190996) (lf 138001260109995) (lf 138001260109995)) (lf 13429788191944845590572) (lf 1116985074618228776)) (node (node (lf 14429642899) (lf 122606687420454) (lf 14429642899) (lf 14429642899)) (node (lf 1663051) (lf 14496874534) (lf 1663051) (lf 1663051)) (lf 136905641205973) (lf 1116987273641295896)) (node (node (lf 1466531) (lf 118760812568650) (lf 1466531) (lf 1466531)) (node (lf 134704738771155) (lf 16375513192) (lf 134704738771155) (lf 134704738771155)) (lf 1153060609606975676) (lf 100066832859176)) (node (node (lf 59927477723173) (lf 846751502910849032) (lf 59927477723173) (lf 59927477723173)) (lf 1827023) (lf 3350935) (lf 13825212494)))) (node (node (node (node (lf 1597573) (lf 1080980466318344256) (lf 1597573) (lf 1597573)) (node (lf 133603213631667) (lf 111055640756236) (lf 133603213631667) (lf 133603213631667)) (lf 1876069) (lf 3277139)) (node (node (lf 11745222795) (lf 14967046156) (lf 11745222795) (lf 11745222795)) (node (lf 139100905906333) (lf 118757188763668) (lf 139100905906333) (lf 139100905906333)) (lf 16040943791) (lf 756683908678221840)) (node (node (lf 33537050976269) (lf 1769567) (lf 33537050976269) (lf 33537050976269)) (node (lf 131405532684431) (lf 134152364916786) (lf 131405532684431) (lf 131405532684431)) (lf 2039929) (lf 138546787385368)) (node (node (lf 8486285992611741450374) (lf 828737101985054728) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 135804116164807) (lf 1098997069488488516) (lf 135804116164807) (lf 135804116164807)) (lf 8658067553) (lf 1080956277062631464))) (node (node (node (lf 4630814725) (lf 9298276022413756923988) (lf 4630814725) (lf 4630814725)) (node (lf 7010591510958326464662) (lf 851980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16040911047) (lf 3309923)) (node (node (lf 3422724115) (lf 1062972117538930708) (lf 3422724115) (lf 3422724115)) (node (lf 614467) (lf 753700) (lf 614467) (lf 614467)) (lf 8255348851) (lf 8043708236831480463376)) (node (node (lf 1564833) (lf 1099000916571226162) (lf 1564833) (lf 1564833)) (node (lf 1728595) (lf 12617220156) (lf 1728595) (lf 1728595)) (lf 1153058410315055288) (lf 138548935098396)) (node (node (lf 12349415590) (lf 9127100424) (lf 12349415590) (lf 12349415590)) (lf 104576584825608357357961242) (lf 3318163) (lf 94564442964012))) (node (node (node (lf 13356032135) (lf 801715506838388744) (lf 13356032135) (lf 13356032135)) (node (lf 136901614297257) (lf 6980075532) (lf 136901614297257) (lf 136901614297257)) (lf 7181262891) (lf 3424633)) (node (node (lf 10182981046451145187332) (lf 14967046180) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1035941177349128326) (lf 945866977925742628) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 68727597867093) (lf 11274616856)) (node (node (lf 4362346521) (lf 1099000917779185732) (lf 4362346521) (lf 4362346521)) (node (lf 1744981) (lf 14497235026) (lf 1744981) (lf 1744981)) (lf 68727329366109) (lf 1134992876326617116)) (node (node (lf 8633913991695816810658) (lf 101164197019656) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 68725987057693) (lf 3227941) (lf 131953610063926))) (node (node (node (lf 5033517067) (lf 74773770788872) (lf 5033517067) (lf 5033517067)) (node (lf 9224227824150619963546) (lf 9932963860) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16980484331) (lf 1335360)) (node (node (lf 963870385950048390) (lf 1004410480452206634) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12175328519691862294538) (lf 134151559610406) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 1135043461982863572) (lf 524312)) (node (node (lf 10773348921001831055364) (lf 118761349439570) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 134704470319253) (lf 7305793459875714990136) (lf 134704470319253) (lf 134704470319253)) (lf 115457138689183988937637950) (lf 131952670539816)) (node (node (lf 12617883818) (lf 891787499184635912) (lf 12617883818) (lf 12617883818)) (lf 876647) (lf 3506497) (lf 131955623329876))))) (node (node (node (node (node (lf 155653) (lf 16107044960) (lf 155653) (lf 155653)) (node (lf 11142112669538808283150) (lf 118756383457288) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1925349) (lf 3342661)) (node (node (lf 909820593553129611) (lf 14965571596) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 68723839311931) (lf 8707691946493453205524) (lf 68723839311931) (lf 68723839311931)) (lf 16175177901) (lf 102265520652346)) (node (node (lf 6107144219) (lf 12819300408) (lf 6107144219) (lf 6107144219)) (node (lf 8634058124478159274122) (lf 111062083518506) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8121147447) (lf 16643981336)) (node (node (lf 88859811084653856798556166) (lf 14496292956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1098997070630109380) (lf 1062950674377703480) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 2105535) (lf 837761893963087912))) (node (node (node (lf 1204363) (lf 1117005965339394126) (lf 1204363) (lf 1204363)) (node (lf 1089971177395601554) (lf 134148203511820) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 7852630117) (lf 3490139)) (node (node (lf 7600842263877932630150) (lf 122605478903828) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 532543) (lf 828753594659684388) (lf 532543) (lf 532543)) (lf 1974385) (lf 7600833256674315042832)) (node (node (lf 103914654638229) (lf 852063) (lf 103914654638229) (lf 103914654638229)) (node (lf 794703) (lf 115461069619256) (lf 794703) (lf 794703)) (lf 13872528070710259417144) (lf 94568469331996)) (node (node (lf 22542605918217) (lf 74773770108936) (lf 22542605918217) (lf 22542605918217)) (node (lf 9076798002144061472918) (lf 945866978596896842) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8657969217) (lf 119858310889516))) (node (node (node (lf 2617319431) (lf 9298239996915272777818) (lf 2617319431) (lf 2617319431)) (node (lf 1515577) (lf 101161244229644) (lf 1515577) (lf 1515577)) (lf 1108016365720617126) (lf 3244397)) (node (node (lf 12013707411) (lf 122607492284452) (lf 12013707411) (lf 12013707411)) (node (lf 1728707) (lf 909828284765110308) (lf 1728707) (lf 1728707)) (lf 16577896691) (lf 981863890047156240)) (node (node (lf 1237135) (lf 891820484734795844) (lf 1237135) (lf 1237135)) (node (lf 102158438020456222074355730) (lf 115461874925636) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16980599019) (lf 85768349941788)) (node (node (lf 1400875) (lf 945830694041714696) (lf 1400875) (lf 1400875)) (lf 1126021967331868826) (lf 3326221) (lf 8855401020266358947884))) (node (node (node (lf 92918464454791) (lf 1004410478170505224) (lf 92918464454791) (lf 92918464454791)) (node (lf 1531963) (lf 891794094777729044) (lf 1531963) (lf 1531963)) (lf 16040943819) (lf 3416479)) (node (node (lf 116558702747794) (lf 12819152934) (lf 116558702747794) (lf 116558702747794)) (node (lf 860231) (lf 1098993765584617508) (lf 860231) (lf 860231)) (lf 13724936101522781798484) (lf 92365419511832)) (node (node (lf 10805805200) (lf 122610043633734) (lf 10805805200) (lf 10805805200)) (node (lf 46734814781461) (lf 1769576) (lf 46734814781461) (lf 46734814781461)) (lf 139105067180221) (lf 7600833269868454576168)) (node (node (lf 33538124898341) (lf 115457848393736) (lf 33538124898341) (lf 33538124898341)) (lf 1826911) (lf 3162411) (lf 13825065024)))) (node (node (node (node (lf 548875) (lf 138554572243056) (lf 548875) (lf 548875)) (node (lf 855780147877691534) (lf 909808493555515404) (lf 855780147877691534) (lf 855780147877691534)) (lf 1925351) (lf 3244363)) (node (node (lf 9887652997285959254020) (lf 103360468844556) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 35738221912093) (lf 7453376399873705295892) (lf 35738221912093) (lf 35738221912093)) (lf 9298240007368016167084) (lf 119857706958938)) (node (node (lf 14698127515) (lf 14966882372) (lf 14698127515) (lf 14698127515)) (node (lf 15839346884) (lf 129753781469226) (lf 15839346884) (lf 15839346884)) (lf 16712130775) (lf 6442975256)) (node (node (lf 127005338443943) (lf 129757339123820) (lf 127005338443943) (lf 127005338443943)) (node (lf 1098997070629994644) (lf 972886383780216892) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 2023663) (lf 1116985074618204200))) (node (node (node (lf 1409359877) (lf 981901273442500692) (lf 1409359877) (lf 1409359877)) (node (lf 31339772796967) (lf 1098971775351734284) (lf 31339772796967) (lf 31339772796967)) (lf 7852564517) (lf 3293533)) (node (node (lf 87970662170760) (lf 909808494965243924) (lf 87970662170760) (lf 87970662170760)) (node (lf 1564855) (lf 118758664650788) (lf 1564855) (lf 1564855)) (lf 140753663541484) (lf 9664200720)) (node (node (lf 103364630364308) (lf 16376127604) (lf 103364630364308) (lf 103364630364308)) (node (lf 6510206993) (lf 129754720993336) (lf 6510206993) (lf 6510206993)) (lf 141303956283609) (lf 100066027552796)) (node (node (lf 57727112241161) (lf 81372987424776) (lf 57727112241161) (lf 57727112241161)) (node (lf 136354006221012) (lf 1098989367538188362) (lf 136354006221012) (lf 136354006221012)) (lf 17249018097) (lf 138550008840236))) (node (node (node (lf 9597689991) (lf 666607518017028104) (lf 9597689991) (lf 9597689991)) (node (lf 31339772715033) (lf 111056849027084) (lf 31339772715033) (lf 31339772715033)) (lf 108807751488355205487820840) (lf 3285391)) (node (node (lf 14161436819) (lf 122608834625572) (lf 14161436819) (lf 14161436819)) (node (lf 1026937276495052932) (lf 1062950674377408548) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16577880275) (lf 774704900767711256)) (node (node (lf 1826959) (lf 945863680263340100) (lf 1826959) (lf 1826959)) (node (lf 133604958691475) (lf 129755526299716) (lf 133604958691475) (lf 133604958691475)) (lf 16846315707) (lf 954848889352650780)) (node (node (lf 96218878664843) (lf 91268592222216) (lf 96218878664843) (lf 96218878664843)) (lf 68725987057755) (lf 3326229) (lf 1135001672419639340))) (node (node (node (lf 92368171745412) (lf 1004413776705437704) (lf 92368171745412) (lf 92368171745412)) (node (lf 103916399583387) (lf 81370840072212) (lf 103916399583387) (lf 103916399583387)) (lf 13429788193594314408036) (lf 13087408144)) (node (node (lf 5838675991) (lf 1004413778718703654) (lf 5838675991) (lf 5838675991)) (node (lf 565257) (lf 134148203970596) (lf 565257) (lf 565257)) (lf 139104664576213) (lf 94562295316504)) (node (node (lf 417827) (lf 1099000917913403462) (lf 417827) (lf 417827)) (node (lf 64327672045589) (lf 15838576732) (lf 64327672045589) (lf 64327672045589)) (lf 139104664527037) (lf 8855211866882985787432)) (node (node (lf 59927477723179) (lf 134149546344456) (lf 59927477723179) (lf 59927477723179)) (lf 778319) (lf 3309875) (lf 16643981376)))) (node (node (node (node (lf 1138821) (lf 1080966172667019322) (lf 1138821) (lf 1138821)) (node (lf 11289920813158002606098) (lf 81370839941132) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1990851) (lf 3260753)) (node (node (lf 9731956871) (lf 115455096930316) (lf 9731956871) (lf 9731956871)) (node (lf 103916399599773) (lf 972892978165727252) (lf 103916399599773) (lf 103916399599773)) (lf 16175194319) (lf 6346436645261274316816)) (node (node (lf 1286173) (lf 14094426194) (lf 1286173) (lf 1286173)) (node (lf 1695823) (lf 101167015591986) (lf 1695823) (lf 1695823)) (lf 16577781975) (lf 1135026961187029016)) (node (node (lf 127005875364007) (lf 666607512983797768) (lf 127005875364007) (lf 127005875364007)) (node (lf 135804250415303) (lf 891820485338775620) (lf 135804250415303) (lf 135804250415303)) (lf 1958079) (lf 954855486422417448))) (node (node (node (lf 4630618117) (lf 1117009263874277460) (lf 4630618117) (lf 4630618117)) (node (lf 135802102669491) (lf 14093533196) (lf 135802102669491) (lf 135802102669491)) (lf 16443547845) (lf 3490145)) (node (node (lf 1204243) (lf 81370236551188) (lf 1204243) (lf 1204243)) (node (lf 11806492703664705568800) (lf 13288128548) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 17181843692) (lf 136349106503696)) (node (node (lf 1319067) (lf 1004418177570586674) (lf 1319067) (lf 1319067)) (node (lf 925713) (lf 111063291478076) (lf 925713) (lf 925713)) (lf 1153058410315284696) (lf 10469769244)) (node (node (lf 57728185999369) (lf 7748299118475156291592) (lf 57728185999369) (lf 57728185999369)) (node (lf 1794139) (lf 1098993765584699474) (lf 1794139) (lf 1794139)) (lf 3219847) (lf 837764095133827116))) (node (node (node (lf 11208351879) (lf 1004393985495842824) (lf 11208351879) (lf 11208351879)) (node (lf 66524816023593) (lf 1098993765584617484) (lf 66524816023593) (lf 66524816023593)) (lf 7315742763) (lf 3342709)) (node (node (lf 10182981046451145187346) (lf 115455096930340) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 127007486173319) (lf 118760543928356) (lf 127007486173319) (lf 127007486173319)) (lf 16309182643) (lf 85768349646872)) (node (node (lf 4362346525) (lf 107758515617860) (lf 4362346525) (lf 4362346525)) (node (lf 8929188018558074372242) (lf 13288407110) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 9298289549712696230074) (lf 981870487116922908)) (node (node (lf 102816082649227) (lf 7453250292487068925960) (lf 102816082649227) (lf 102816082649227)) (lf 68725718605853) (lf 3490079) (lf 1135002771931004974))) (node (node (node (lf 2885787659) (lf 122610043125768) (lf 2885787659) (lf 2885787659)) (node (lf 7010609527555859234970) (lf 115458653700116) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 13429788193594314358828) (lf 11544059948)) (node (node (lf 12282159239) (lf 1099000915765919782) (lf 12282159239) (lf 12282159239)) (node (lf 12175328519692063694914) (lf 11140825126) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 139104664461525) (lf 1135001672419213336)) (node (node (lf 10773096719422698307588) (lf 122610043666506) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 119311307530389) (lf 134156257230956) (lf 119311307530389) (lf 119311307530389)) (lf 1153060609606910140) (lf 11274813480)) (node (node (lf 59926403915789) (lf 7305793433487435923464) (lf 59926403915789) (lf 59926403915789)) (lf 12987084341976450695200) (lf 3375425) (lf 131955220676686)))) (node (node (node (node (lf 1138823) (lf 131948912312384) (lf 1138823) (lf 1138823)) (node (lf 133602945163411) (lf 115454224138252) (lf 133602945163411) (lf 133602945163411)) (lf 7315726437) (lf 3293523)) (node (node (lf 13892706443) (lf 6376095756) (lf 13892706443) (lf 13892706443)) (node (lf 103916332482716) (lf 1098997066267262996) (lf 103916332482716) (lf 103916332482716)) (lf 16040911055) (lf 8855193839290336739344)) (node (node (lf 51129237020685) (lf 1827032) (lf 51129237020685) (lf 51129237020685)) (node (lf 1071978770998051014) (lf 103366441533496) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 66528440393785) (lf 6346436651858344083484)) (node (node (lf 8486322021408760414342) (lf 846751500762972168) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 118211661586583) (lf 107759119597636) (lf 118211661586583) (lf 118211661586583)) (lf 8658067521) (lf 102266124582956))) (node (node (node (lf 10000343173) (lf 981902372954128470) (lf 10000343173) (lf 10000343173)) (node (lf 9076653869361651925158) (lf 15838576652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16040911015) (lf 3342691)) (node (node (lf 5570207763) (lf 122606686879780) (lf 5570207763) (lf 5570207763)) (node (lf 680003) (lf 852004) (lf 680003) (lf 680003)) (lf 7852679251) (lf 927820694518611984)) (node (node (lf 1826977) (lf 1004410481391730744) (lf 1826977) (lf 1826977)) (node (lf 63228026216531) (lf 12617318460) (lf 63228026216531) (lf 63228026216531)) (lf 1153058410180837560) (lf 837755296893321244)) (node (node (lf 11342758024) (lf 801715503818375176) (lf 11342758024) (lf 11342758024)) (lf 104576584825608357357895706) (lf 3178765) (lf 1080958476085624876))) (node (node (node (lf 1122313) (lf 1004400582565707784) (lf 1122313) (lf 1122313)) (node (lf 12416630952) (lf 134148203970572) (lf 12416630952) (lf 12416630952)) (lf 16040960235) (lf 3449251)) (node (node (lf 117108525670547) (lf 6376095780) (lf 117108525670547) (lf 117108525670547)) (node (lf 1035945575395639430) (lf 111056849027108) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 112434676557187077582389332) (lf 819747494782369816)) (node (node (lf 6509830169) (lf 909835982755938374) (lf 6509830169) (lf 6509830169)) (node (lf 51132995625029) (lf 14093713490) (lf 51132995625029) (lf 51132995625029)) (lf 68727329235005) (lf 9298239962830412316700)) (node (node (lf 8633859947400709554314) (lf 103363220307976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 68725718556701) (lf 3260709) (lf 136351656640566))) (node (node (node (lf 11476787339) (lf 1062924286098661384) (lf 11476787339) (lf 11476787339)) (node (lf 9224227823600260169882) (lf 129752305074196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15906726061) (lf 13826023502)) (node (node (lf 31337759285257) (lf 1062972119015325738) (lf 31337759285257) (lf 31337759285257)) (node (lf 99740291233317385788735498) (lf 828753597881057318) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1117027414004498644) (lf 14227767320)) (node (node (lf 10773348923200854310916) (lf 122610043732050) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 134704738771141) (lf 909828285973217336) (lf 134704738771141) (lf 134704738771141)) (lf 2105595) (lf 819747495453573160)) (node (node (lf 129754989961386) (lf 891787499989942280) (lf 129754989961386) (lf 129754989961386)) (lf 942183) (lf 3178821) (lf 138552693194836))))) (node (node (node (node (node (lf 90119) (lf 16643981408) (lf 90119) (lf 90119)) (node (lf 11142328850567594852366) (lf 81366276538380) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1990885) (lf 3162439)) (node (node (lf 9887580933094851559428) (lf 93464864047116) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33539064438813) (lf 972880883537641492) (lf 33539064438813) (lf 33539064438813)) (lf 16980484325) (lf 116553870237760)) (node (node (lf 10537361555) (lf 14966784056) (lf 10537361555) (lf 10537361555)) (node (lf 15906463941) (lf 14496907306) (lf 15906463941) (lf 15906463941)) (lf 7986667575) (lf 16912449560)) (node (node (lf 88859811120682653817520134) (lf 14496366687) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 972894631594852500) (lf 1098979471933538360) (lf 972894631594852500) (lf 972894631594852500)) (lf 2056439) (lf 927833887450071080))) (node (node (node (lf 1335435) (lf 1135020364117311566) (lf 1335435) (lf 1335435)) (node (lf 1089973376418857106) (lf 11408850956) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 7315693637) (lf 3178845)) (node (node (lf 1187857) (lf 12819005460) (lf 1187857) (lf 1187857)) (node (lf 516151) (lf 91266444738596) (lf 516151) (lf 516151)) (lf 7584211049) (lf 774698307187736592)) (node (node (lf 846764701413228692) (lf 1826920) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 925775) (lf 14497022008) (lf 925775) (lf 925775)) (lf 136905775554777) (lf 7600833263271384809500)) (node (node (lf 57727112241189) (lf 1098953083653816328) (lf 57727112241189) (lf 57727112241189)) (node (lf 9076798001593970114710) (lf 945866979402203210) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8657838145) (lf 11543511084))) (node (node (node (lf 4764852231) (lf 1117024657037197408) (lf 4764852231) (lf 4764852231)) (node (lf 35737953558569) (lf 1098979471933243404) (lf 35737953558569) (lf 35737953558569)) (lf 7047274537) (lf 3260781)) (node (node (lf 14161191059) (lf 122607894986788) (lf 14161191059) (lf 14161191059)) (node (lf 11953940565910645915652) (lf 945857082320945188) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16846332147) (lf 1080943082923098128)) (node (node (lf 1564823) (lf 1004411581708681284) (lf 1564823) (lf 1564823)) (node (lf 120410953392339) (lf 14497120324) (lf 120410953392339) (lf 120410953392339)) (lf 16980599003) (lf 1080949679992602652)) (node (node (lf 58827831894059) (lf 74772964999176) (lf 58827831894059) (lf 58827831894059)) (lf 1126021967331803290) (lf 3178773) (lf 8855419034664868462636))) (node (node (node (lf 92918464454789) (lf 891787499385962504) (lf 92918464454789) (lf 92918464454789)) (node (lf 103916399648939) (lf 909808493555646484) (lf 103916399648939) (lf 103916399648939)) (lf 16040943787) (lf 3383707)) (node (node (lf 116558232961156) (lf 1004400584578973734) (lf 116558232961156) (lf 116558232961156)) (node (lf 581641) (lf 14496366628) (lf 581641) (lf 581641)) (lf 13724936103172250566740) (lf 1116985074618007576)) (node (node (lf 303139) (lf 108858027245638) (lf 303139) (lf 303139)) (node (lf 64327135158293) (lf 15839461484) (lf 64327135158293) (lf 64327135158293)) (lf 141304224719085) (lf 7822194198753371848744)) (node (node (lf 24741897609229) (lf 14496628744) (lf 24741897609229) (lf 24741897609229)) (lf 794719) (lf 3326251) (lf 14227767360)))) (node (node (node (node (lf 286739) (lf 138555109113976) (lf 286739) (lf 286739)) (node (lf 1071961176664260774) (lf 945837291111350284) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1990887) (lf 3260747)) (node (node (lf 9887652997286160605188) (lf 122608700391436) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 68723839311917) (lf 972886381095862292) (lf 68723839311917) (lf 68723839311917)) (lf 7584210991) (lf 119859854442586)) (node (node (lf 12550627475) (lf 13289119814) (lf 12550627475) (lf 12550627475)) (node (lf 1933514) (lf 828755796099006506) (lf 1933514) (lf 1933514)) (lf 16712130743) (lf 136347495432216)) (node (node (lf 100616656707719) (lf 134155385634932) (lf 100616656707719) (lf 100616656707719)) (node (lf 1761367) (lf 118759873019964) (lf 1761367) (lf 1761367)) (lf 2023647) (lf 1134999473396121640))) (node (node (node (lf 2483101701) (lf 9150566961834990714964) (lf 2483101701) (lf 2483101701)) (node (lf 93696104730989123407757334) (lf 12348489740) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6778560549) (lf 3318163)) (node (node (lf 9731948680) (lf 945837291984273428) (lf 9731948680) (lf 9731948680)) (node (lf 1564847) (lf 12348489764) (lf 1564847) (lf 1564847)) (lf 16175186156) (lf 113259361976336)) (node (node (lf 103364831715476) (lf 16375513183) (lf 103364831715476) (lf 103364831715476)) (node (lf 7583948817) (lf 134152767569976) (lf 7583948817) (lf 7583948817)) (lf 141303956283577) (lf 102265050841116)) (node (node (lf 31338833158153) (lf 6936642379230459625480) (lf 31338833158153) (lf 31338833158153)) (node (lf 136354006221012) (lf 1098989367538286666) (lf 136354006221012) (lf 136354006221012)) (lf 141304157634800) (lf 819749694476828716))) (node (node (node (lf 10134560903) (lf 1004384089891045384) (lf 10134560903) (lf 10134560903)) (node (lf 66524279136297) (lf 1098989367538040844) (lf 66524279136297) (lf 66524279136297)) (lf 1925227) (lf 3178869)) (node (node (lf 7748434236364146507923) (lf 111057050353700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1630279) (lf 118760409694244) (lf 1630279) (lf 1630279)) (lf 16577880243) (lf 10469212184)) (node (node (lf 8191210140627507527822) (lf 1004418178778546244) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 133605092909203) (lf 134153572876356) (lf 133605092909203) (lf 133605092909203)) (lf 16846250203) (lf 8855392004271011168284)) (node (node (lf 129204361732267) (lf 6789149491433807593480) (lf 129204361732267) (lf 129204361732267)) (lf 53332555816989) (lf 3375385) (lf 11677466670))) (node (node (node (lf 92368641532038) (lf 945830694914506760) (lf 92368641532038) (lf 92368641532038)) (node (lf 138001394393259) (lf 101165002326036) (lf 138001394393259) (lf 138001394393259)) (lf 13429734148749317144620) (lf 89620667170844)) (node (node (lf 5838921751) (lf 1004418176765280294) (lf 5838921751) (lf 5838921751)) (node (lf 7046995977) (lf 134148204068900) (lf 7046995977) (lf 7046995977)) (lf 139104933028069) (lf 927836086473162776)) (node (node (lf 1368227) (lf 945866978798223434) (lf 1368227) (lf 1368227)) (node (lf 64327135043605) (lf 16375513180) (lf 64327135043605) (lf 64327135043605)) (lf 1153060609606975724) (lf 9150359772062875484200)) (node (node (lf 59926403964941) (lf 828737104401334280) (lf 59926403964941) (lf 59926403964941)) (lf 1827035) (lf 3326259) (lf 16912449600)))) (node (node (node (node (lf 1204357) (lf 1135009369000771642) (lf 1204357) (lf 1204357)) (node (lf 11289920815357025861650) (lf 294924) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1990819) (lf 3162451)) (node (node (lf 11745239183) (lf 122609640030220) (lf 11745239183) (lf 11745239183)) (node (lf 139100906021037) (lf 945837292588253204) (lf 139100906021037) (lf 139100906021037)) (lf 16175194287) (lf 92368640737296)) (node (node (lf 15944730714125) (lf 14966997074) (lf 15944730714125) (lf 15944730714125)) (node (lf 5302214727) (lf 107764085456946) (lf 5302214727) (lf 5302214727)) (lf 16577781943) (lf 131948912312344)) (node (node (lf 6715398561535624495238) (lf 74769206706184) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 119311441649815) (lf 972892981386952772) (lf 119311441649815) (lf 119311441649815)) (lf 9445859000902036996286) (lf 8855392010868080934952))) (node (node (node (lf 2483200005) (lf 1135023662652194900) (lf 2483200005) (lf 2483200005)) (node (lf 135802102669479) (lf 1769484) (lf 135802102669479) (lf 135802102669479)) (lf 7047274567) (lf 3514795)) (node (node (lf 1543675923) (lf 81370840555540) (lf 1543675923) (lf 1543675923)) (node (lf 565315) (lf 14093533220) (lf 565315) (lf 565315)) (lf 1990771) (lf 927820693310537744)) (node (node (lf 1319063) (lf 118759201955890) (lf 1319063) (lf 1319063)) (node (lf 7584096273) (lf 115461338054716) (lf 7584096273) (lf 7584096273)) (lf 1153058410315284664) (lf 131951865233436)) (node (node (lf 101716168335497) (lf 666607517815701512) (lf 101716168335497) (lf 101716168335497)) (node (lf 51133398278219) (lf 1098993765584797778) (lf 51133398278219) (lf 51133398278219)) (lf 3260675) (lf 8855274919476792344620))) (node (node (node (lf 13355835527) (lf 1004396184519131144) (lf 13355835527) (lf 13355835527)) (node (lf 66524816023577) (lf 14496268300) (lf 66524816023577) (lf 66524816023577)) (lf 7449960523) (lf 3252619)) (node (node (lf 10182981044251920580612) (lf 122609640030244) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1035945575865442498) (lf 108857825738788) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 9224480056519836713138) (lf 1134992876326060056)) (node (node (lf 6509830173) (lf 107759119622212) (lf 6509830173) (lf 6509830173)) (node (lf 8929206032956583854226) (lf 134153707094086) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 2072701) (lf 8855419025868775440412)) (node (node (lf 129205167055019) (lf 7748398197666958622728) (lf 129205167055019) (lf 129205167055019)) (lf 68725987057749) (lf 3178789) (lf 12214337590))) (node (node (node (lf 5033271307) (lf 74772965220360) (lf 5033271307) (lf 5033271307)) (node (lf 9224227824150620029098) (lf 14496727060) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16175177963) (lf 94568939257900)) (node (node (lf 14429642887) (lf 12819185706) (lf 14429642887) (lf 14429642887)) (node (lf 12175256455500754599946) (lf 11140923430) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 9298276040563618513108) (lf 11677319192)) (node (node (lf 10773348923201055662114) (lf 111057050501194) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 134704470319301) (lf 972880885953560632) (lf 134704470319301) (lf 134704470319301)) (lf 1139548161054703804) (lf 116559507521576)) (node (node (lf 59927477723149) (lf 882780300735184904) (lf 59927477723149) (lf 59927477723149)) (lf 876645) (lf 3408193) (lf 136353267253326)))) (node (node (node (node (lf 1204359) (lf 981897974907617358) (lf 1204359) (lf 1204359)) (node (lf 133603213598867) (lf 14495809548) (lf 133603213598867) (lf 133603213598867)) (lf 7852597349) (lf 3342675)) (node (node (lf 11745222791) (lf 6980100108) (lf 11745222791) (lf 11745222791)) (node (lf 138551150198956) (lf 81370840530964) (lf 138551150198956) (lf 138551150198956)) (lf 16040911023) (lf 9150341744470226436112)) (node (node (lf 51131384569877) (lf 1564764) (lf 51131384569877) (lf 51131384569877)) (node (lf 999912930287337614) (lf 107764488110136) (lf 999912930287337614) (lf 999912930287337614)) (lf 70926621122617) (lf 756690503600504860)) (node (node (lf 8486322024707295297670) (lf 891787497707765768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9076798002144061571270) (lf 1098986069003403332) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8658034801) (lf 11543248940))) (node (node (node (lf 13221568645) (lf 1080983764853325914) (lf 13221568645) (lf 13221568645)) (node (lf 9076653869361651925142) (lf 16375513100) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16577781959) (lf 3211625)) (node (node (lf 5570453523) (lf 122606955348004) (lf 5570453523) (lf 5570453523)) (node (lf 1614019) (lf 15838576676) (lf 1614019) (lf 1614019)) (lf 7852679219) (lf 8855364976076177129488)) (node (node (lf 1269911) (lf 1004411580903374904) (lf 1269911) (lf 1269911)) (node (lf 102158438020456222141603906) (lf 129754989428796) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 2056315) (lf 837755299040804892)) (node (node (lf 101166412513416) (lf 828737101985251336) (lf 101166412513416) (lf 101166412513416)) (lf 138003407855819) (lf 3244301) (lf 1116987273641459756))) (node (node (node (lf 1677860873) (lf 1004403881100640264) (lf 1677860873) (lf 1677860873)) (node (lf 16644513974) (lf 134148204068876) (lf 16644513974) (lf 16644513974)) (lf 16846266603) (lf 3506553)) (node (node (lf 117108525670533) (lf 14966030372) (lf 117108525670533) (lf 117108525670533)) (node (lf 8486466157489704943750) (lf 111057654333476) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13724936103172250681444) (lf 92363272028184)) (node (node (lf 4362346513) (lf 1004413780866187334) (lf 4362346513) (lf 4362346513)) (node (lf 64327672045651) (lf 129756465823826) (lf 64327672045651) (lf 64327672045651)) (lf 114852675792889672658288700) (lf 94569274638376)) (node (node (lf 8633913990596238000266) (lf 107761266884616) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 12839492374438441861204) (lf 3309861) (lf 12482773050))) (node (node (node (lf 11476885643) (lf 1062972116733624328) (lf 11476885643) (lf 11476885643)) (node (lf 1548349) (lf 134150351650836) (lf 1548349) (lf 1548349)) (lf 16175177957) (lf 1335392)) (node (node (lf 10330428896601853558792) (lf 1099000916034355242) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 14698537163) (lf 101166478721066) (lf 14698537163) (lf 14698537163)) (lf 1135041812513980628) (lf 14630469656)) (node (node (lf 1368103) (lf 115455097012306) (lf 1368103) (lf 1368103)) (node (lf 119311307415701) (lf 945857082992246840) (lf 119311307415701) (lf 119311307415701)) (lf 2105591) (lf 7600878305864728363048)) (node (node (lf 15839109290) (lf 7748542312855034740744) (lf 15839109290) (lf 15839109290)) (lf 942187) (lf 3227973) (lf 14362083414))))) (node (node (node (node (node (lf 155655) (lf 16912449632) (lf 155655) (lf 155655)) (node (lf 131403384971431) (lf 9932275724) (lf 131403384971431) (lf 131403384971431)) (lf 1876163) (lf 3162443)) (node (node (lf 9887652990688889487364) (lf 1564684) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 68723570860077) (lf 972885281584218132) (lf 68723570860077) (lf 68723570860077)) (lf 15906676909) (lf 138549404860480)) (node (node (lf 10537361547) (lf 13154902084) (lf 10537361547) (lf 10537361547)) (node (lf 15839346884) (lf 11409260586) (lf 15839346884) (lf 15839346884)) (lf 16712130803) (lf 100059853537304)) (node (node (lf 100617059377319) (lf 14967046248) (lf 100617059377319) (lf 100617059377319)) (node (lf 1098997070630109332) (lf 9003074058645175894072) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 2056431) (lf 954855485616947240))) (node (node (node (lf 7158066364012550996100) (lf 9150666037728258162766) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8929061901273685835922) (lf 945849385739436044) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 7315693605) (lf 3244381)) (node (node (lf 1140973581) (lf 14966489108) (lf 1140973581) (lf 1140973581)) (node (lf 516143) (lf 11408850980) (lf 516143) (lf 516143)) (lf 7584194665) (lf 8855211853688846254096)) (node (node (lf 87971467575444) (lf 15839256684) (lf 87971467575444) (lf 87971467575444)) (node (lf 647185) (lf 12348784696) (lf 647185) (lf 647185)) (lf 136905775554745) (lf 774704904257503260)) (node (node (lf 31338833174537) (lf 666607514057605128) (lf 31338833174537) (lf 31338833174537)) (node (lf 136903762043093) (lf 9002956974950468698186) (lf 136903762043093) (lf 136903762043093)) (lf 17249050873) (lf 131952938975276))) (node (node (node (lf 4764917767) (lf 1135039055815114848) (lf 4764917767) (lf 4764917767)) (node (lf 35737953558553) (lf 118759872757772) (lf 35737953558553) (lf 35737953558553)) (lf 8121098345) (lf 3309933)) (node (node (lf 12013723795) (lf 122608700391460) (lf 12013723795) (lf 12013723795)) (node (lf 15369674949) (lf 101161244229668) (lf 15369674949) (lf 15369674949)) (lf 16443662547) (lf 1116971880478933008)) (node (node (lf 1826967) (lf 909834883244310596) (lf 1826967) (lf 1826967)) (node (lf 133605092925651) (lf 13154091076) (lf 133605092925651) (lf 133605092925651)) (lf 16980598971) (lf 1134992876326354972)) (node (node (lf 90068884532266470469812234) (lf 74773770305544) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 9224371956382669815962) (lf 3277077) (lf 1080958476085887020))) (node (node (node (lf 79174032212100) (lf 1004411577682149384) (lf 79174032212100) (lf 79174032212100)) (node (lf 103916399648923) (lf 945837291111481364) (lf 103916399648923) (lf 103916399648923)) (lf 16846250155) (lf 3506559)) (node (node (lf 116558702747780) (lf 1004403883113906214) (lf 116558702747780) (lf 116558702747780)) (node (lf 7047012361) (lf 129756868476964) (lf 7047012361) (lf 7047012361)) (lf 139104933028083) (lf 11543085080)) (node (node (lf 319523) (lf 108858631249990) (lf 319523) (lf 319523)) (node (lf 64327672045637) (lf 16376332404) (lf 64327672045637) (lf 64327672045637)) (lf 141304224719037) (lf 8043555127638289121320)) (node (node (lf 59926403964965) (lf 9127559176) (lf 59926403964965) (lf 59926403964965)) (lf 778331) (lf 3359023) (lf 786496)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116992771199598646) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071961176664260750) (lf 118757188075532) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1892515) (lf 3293515)) (node (node (lf 3154255887) (lf 108858027065356) (lf 3154255887) (lf 3154255887)) (node (lf 68723839311901) (lf 891794097059708948) (lf 68723839311901) (lf 68723839311901)) (lf 16175194347) (lf 774698303697911824)) (node (node (lf 12550627467) (lf 14966898758) (lf 12550627467) (lf 12550627467)) (node (lf 15839346884) (lf 1062968270724628522) (lf 15839346884) (lf 15839346884)) (lf 16577880279) (lf 119853210615832)) (node (node (lf 127005875314855) (lf 6980100188) (lf 127005875314855) (lf 127005875314855)) (node (lf 12618104422856248573974) (lf 118759873118268) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2023615) (lf 927833888658145320))) (node (node (node (lf 1409392645) (lf 9298140914424935563348) (lf 1409392645) (lf 1409392645)) (node (lf 101717107957927) (lf 12616957964) (lf 101717107957927) (lf 101717107957927)) (lf 16443613413) (lf 3408225)) (node (node (lf 10738606222) (lf 118757188689940) (lf 10738606222) (lf 10738606222)) (node (lf 96718788228421268288241696) (lf 12616957988) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 140753663541484) (lf 9664462864)) (node (node (lf 270359) (lf 1004410480989077554) (lf 270359) (lf 270359)) (node (lf 925793) (lf 107764756545596) (lf 925793) (lf 925793)) (lf 136905641107641) (lf 10469507100)) (node (node (lf 57728185999397) (lf 7305577260705321746440) (lf 57728185999397) (lf 57728185999397)) (node (lf 16644776150) (lf 1098997070428012626) (lf 16644776150) (lf 16644776150)) (lf 3162371) (lf 819749696624312364))) (node (node (node (lf 11208302727) (lf 74773166325768) (lf 11208302727) (lf 11208302727)) (node (lf 66524279136281) (lf 115454895603724) (lf 66524279136281) (lf 66524279136281)) (lf 8255283307) (lf 3277173)) (node (node (lf 1220629) (lf 122609103093796) (lf 1220629) (lf 1220629)) (node (lf 98531217821735768159698950) (lf 909835981346619428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16846315731) (lf 85766202163224)) (node (node (lf 1318945) (lf 118760409915460) (lf 1318945) (lf 1318945)) (node (lf 8929206034056162730178) (lf 14497136710) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16846250171) (lf 9150539909450900865052)) (node (node (lf 102815948431499) (lf 747672311913824264) (lf 102815948431499) (lf 102815948431499)) (lf 68725718605909) (lf 3424537) (lf 954858784151830574))) (node (node (node (lf 92368641532036) (lf 1004418174752014344) (lf 92368641532036) (lf 92368641532036)) (node (lf 102816351084699) (lf 103364025614356) (lf 102816351084699) (lf 102816351084699)) (lf 13429788193594314407980) (lf 774711505823563816)) (node (node (lf 12282159251) (lf 122610043371558) (lf 12282159251) (lf 12282159251)) (node (lf 860169) (lf 101166210285606) (lf 860169) (lf 860169)) (lf 139104933028053) (lf 94564442800152)) (node (node (lf 1400995) (lf 1004418179181199434) (lf 1400995) (lf 1400995)) (node (lf 119311307530437) (lf 15838576744) (lf 119311307530437) (lf 119311307530437)) (lf 9445872513900345131196) (lf 9297933724652820332584)) (node (node (lf 33538124849165) (lf 828737105206640648) (lf 33538124849165) (lf 33538124849165)) (lf 1827031) (lf 3359031) (lf 116562057658446)))) (node (node (node (node (lf 1335429) (lf 113256140750912) (lf 1335429) (lf 1335429)) (node (lf 102816619585683) (lf 101158828146700) (lf 102816619585683) (lf 102816619585683)) (lf 8929278100447367282850) (lf 3227987)) (node (node (lf 13892722831) (lf 14496292876) (lf 13892722831) (lf 13892722831)) (node (lf 139100906021021) (lf 118757188665364) (lf 139100906021021) (lf 139100906021021)) (lf 16040943823) (lf 7600815242275805528080)) (node (node (lf 18143888187405) (lf 1769663) (lf 18143888187405) (lf 18143888187405)) (node (lf 131405532717255) (lf 14496972850) (lf 131405532717255) (lf 131405532717255)) (lf 16577650871) (lf 136347495694360)) (node (node (lf 8486322024707362447522) (lf 801715503818178568) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 135804250415255) (lf 1062968272469459012) (lf 135804250415255) (lf 135804250415255)) (lf 8658067577) (lf 9298113868637915480104))) (node (node (node (lf 4630683653) (lf 9298239993616737894484) (lf 4630683653) (lf 4630683653)) (node (lf 135801968418983) (lf 753676) (lf 135801968418983) (lf 135801968418983)) (lf 7047274535) (lf 3162467)) (node (node (lf 1812111379) (lf 1062930883168428052) (lf 1812111379) (lf 1812111379)) (node (lf 581699) (lf 1769508) (lf 581699) (lf 581699)) (lf 7986913395) (lf 79171280175120)) (node (node (lf 1319055) (lf 122610043469874) (lf 1319055) (lf 1319055)) (node (lf 1513271053890732048) (lf 14497054780) (lf 1513271053890732048) (lf 1513271053890732048)) (lf 1121531563521802424) (lf 136349911810076)) (node (node (lf 101166412513416) (lf 747672307484622856) (lf 101166412513416) (lf 101166412513416)) (node (lf 67626072694859) (lf 134148204068956) (lf 67626072694859) (lf 67626072694859)) (lf 3285391) (lf 927836086473326636))) (node (node (node (lf 13355901063) (lf 12818907144) (lf 13355901063) (lf 13355901063)) (node (lf 66524279021593) (lf 129756868476940) (lf 66524279021593) (lf 66524279021593)) (lf 8255266891) (lf 3375481)) (node (node (lf 10182981046450943836164) (lf 14496292900) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 963883583311200390) (lf 108858631045156) (lf 963883583311200390) (lf 963883583311200390)) (lf 68727597867123) (lf 774711497837576216)) (node (node (lf 2214797329) (lf 1062972120760156228) (lf 2214797329) (lf 2214797329)) (node (lf 8929206034056095482002) (lf 134153975529546) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 70926889558109) (lf 9298140883638609985564)) (node (node (lf 6862972516324592599178) (lf 765686709618032648) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 53332555767837) (lf 3195173) (lf 12214599734))) (node (node (node (lf 5033287691) (lf 74773166784520) (lf 5033287691) (lf 5033287691)) (node (lf 9224227824150620029082) (lf 9932865556) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 132507057873069) (lf 12483584058)) (node (node (lf 14429905047) (lf 14966669354) (lf 14429905047) (lf 14429905047)) (node (lf 12175328513094792527882) (lf 129753513033766) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1135043461982863588) (lf 12214255640)) (node (node (lf 88255274378863047984037892) (lf 1099000918181838922) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117112149942421) (lf 846777891189915704) (lf 117112149942421) (lf 117112149942421)) (lf 1153060609204256956) (lf 11275075624)) (node (node (lf 130304812884139) (lf 972886380290555912) (lf 130304812884139) (lf 130304812884139)) (lf 942181) (lf 3440961) (lf 14227865684)))) (node (node (node (node (lf 1335431) (lf 9150566958536455831630) (lf 1335431) (lf 1335431)) (node (lf 837769598262853778) (lf 6174310412) (lf 837769598262853778) (lf 837769598262853778)) (lf 7047258181) (lf 3359063)) (node (node (lf 13892706439) (lf 129749620613132) (lf 13892706439) (lf 13892706439)) (node (lf 138551150198940) (lf 1098959680724336660) (lf 138551150198940) (lf 138551150198940)) (lf 16040714415) (lf 94567664025616)) (node (node (lf 51131384569869) (lf 1826908) (lf 51131384569869) (lf 51131384569869)) (node (lf 1071978770998050958) (lf 108863999754296) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 66528306077753) (lf 7822176177757792567324)) (node (node (lf 1384489) (lf 945830694041518088) (lf 1384489) (lf 1384489)) (node (lf 8191327264458147414166) (lf 7748542346939895201862) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8658034785) (lf 113261241024556))) (node (node (node (lf 13221666949) (lf 1117012562409160794) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651826838) (lf 846777889042399244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16577781927) (lf 3178861)) (node (node (lf 10134659219) (lf 1564708) (lf 10134659219) (lf 10134659219)) (node (lf 1630403) (lf 16375513124) (lf 1630403) (lf 1630403)) (lf 8255332435) (lf 9150512881256066826256)) (node (node (lf 1269903) (lf 118760075100216) (lf 1269903) (lf 1269903)) (node (lf 102158438002440724053245970) (lf 134153036005436) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 8389615707) (lf 8855274910680699322396)) (node (node (lf 101166412513416) (lf 891787497707962376) (lf 101166412513416) (lf 101166412513416)) (lf 1126021967331868874) (lf 3260685) (lf 8855364991469339918380))) (node (node (node (lf 2751602697) (lf 1004406080123928584) (lf 2751602697) (lf 2751602697)) (node (lf 136351858475176) (lf 765693303332306964) (lf 136351858475176) (lf 136351858475176)) (lf 15906726091) (lf 3187075)) (node (node (lf 85771907383428) (lf 6980100132) (lf 85771907383428) (lf 85771907383428)) (node (lf 581701) (lf 115454895603748) (lf 581701) (lf 581701)) (lf 13724936103172250681428) (lf 927833887449874456)) (node (node (lf 6510092321) (lf 945864779774967878) (lf 6510092321) (lf 6510092321)) (node (lf 51132995624981) (lf 134154512400466) (lf 51132995624981) (lf 51132995624981)) (lf 139105067245805) (lf 6715389554328785485864)) (node (node (lf 8633913991695749628042) (lf 108860778528776) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 12839366271999406669852) (lf 3326245) (lf 136351925076026))) (node (node (node (lf 13624369291) (lf 1099000913752653832) (lf 13624369291) (lf 13624369291)) (node (lf 35738222026797) (lf 6936804515414115024916) (lf 35738222026797) (lf 35738222026797)) (lf 132507057823917) (lf 1597536)) (node (node (lf 10330428900450345598984) (lf 12819251250) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 15772278987) (lf 103365502009386) (lf 15772278987) (lf 15772278987)) (lf 1135043461982748884) (lf 786456)) (node (node (lf 30239724199943) (lf 115455701016658) (lf 30239724199943) (lf 30239724199943)) (node (lf 134704738771093) (lf 8707809059874974351416) (lf 134704738771093) (lf 134704738771093)) (lf 2105583) (lf 819747497601056808)) (node (node (lf 15839232173) (lf 909801897694150664) (lf 15839232173) (lf 15839232173)) (lf 106994141370981130044981282) (lf 3260741) (lf 14630518874))))))
set_option maxRecDepth 524288 in
private def p16719 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16941584a79823629e2372c32f064620243fa8473890211ca333c481095917462e885f88ccb127c10746398b6e17fa29fc53f07710bee06e812685e3200417882fa8c5f18e4317466383562aea2f2c5e50ba51986025804d0299197e09885788cab124c190464f956210a455f464b86c229c231dca3916de07b45844635892a0832316c0cb09a608922cdc2ab17dd14ee1568bf487e7167c1f9442388462fa21ddc42317d9039e12780e683eb07c40fa424d849a1b92151c2a30b350bee1f383ba85ef00d45e442b382ca14ea0b9c16502e50a9e15182b2854b0ae417d422d854a08b20c2c1670309060e0b3818284070a9c101421585720bda0bcc16502f105d60b2817482f705940bd416b82d60852311c2a317710abe15182ae858b0ad4162433f85760cfa167c2b7059d0cf615d833c86870aec1a141318c6a04c22f8c6350c45174631a85d08bbf17c42ef45c38be2170a2f6c5f10bd918ae316862a8b8318b42e0461b8c5a186a31cc6630cc1188633186208bdf19942f746378c96193a314c64b0c51189e32a86268c17195430545bd8caa16f21ffc65f07fd16be32f85ae8c2b197c30a45798cce15e21ffc63707fd174e31d83fe8b6b18e41ff41318ba604c2007c5b5001d16be2d7800e87730f9c1dc438f87d20e3a17ac2b905e90be615c82f885e70ae4179434185760d02602c3e507e5266e0af899a8dbb0aa436e42cb857a0b2a071c3ed01c52fe61548c0497e70b0c6054bf188822fc20e3c459038d2f8e2698bf297c3109c5f1446f855a11ba106c2ad0419075e0b781d683b705bc0ed41d982de07621dfc3ed077d0c0e1608302979f05c45e7431d87e20c7218dc3f106350c861f8832084770aac11d423f855608fa120c2ab04810d3e161834e84f70aa413d4275855209d2139c2a904e5065e0b68196833b05b40ce41dd82de077210fc171043d088e0b8822286af0b0c1ab435185860d420cac16d03290b6e15f82da874b0fbc1d243a387de0e8a1d0c3ef074108e61558238847b0aac11e422782e2089a110c171044108960b8822483bf05bc0ef42d9857e0b6216ac2bf05a90b5e15f82d686ab0b0c1aa439d87de0e721cfc3ef073d0f1e1f683c687870fb41e143c187da0f021e2c3ed07890b7615f82dc977f0b0c6044b9582de2fe232ec3ef0cb904b60b8812c95270aac5f0465b892a12c22e7c65b0b9d27c621f853485bb016422082dc935b027404c802693370f942d283f2901f29dc59c8119146d1e060878bbe8ef71dec1b28361150d1dee549836d17291c1e156809508dd1b762a38274859700f416546598922123c20b46318c62196c32c424d849a1c1c36e82490db51c1e12a824f0ef5093612b824d04a61c1a384c7090f02047408f89928f0326d408c89a08e1326b44cd811b13e11b9638486e48e1b2d3453e836316bd09de15482768bcb17c42f247098e12094412387808e131e2c125880e8dcb1c2437282450e19302e062835487570fbc1d54c0987da0fbc1a74c07887e10ec2ca421382d6084a0fac1f514290d4e16180c506a530162a3827698070b0c1a94c01807601aa5ffc161052e2fea13cc2a904f12ff6154854704f12fee084812897f311a404081dc97ef05840574211855a08425fac20d0fb7127424c84168bc707b42f147038e062fd43ea82550fb52fd6123824f0fd51c0e38186f704921be2300c2a9098a132413d45e9806617a20e3c16900f2071a2f4c4250589178e2128453056a05a40398033038e178c16245cb8c5a18022e4c62d0b91154e2f885ca891b102c2068552833711040cd4205891a0a9c04782048b37166c15745418a82169c2ca40b18cbe17a2056c0b1026e02b25f9c0cb06ad2fc6117819a97df009c077821b0479179e33285e68a83150c2a08416833305b40cc419b82da066a1ddc10307750c7e1f880a1063d18ce2fc86350c6504b626980cb044504ae0958133025914ee21081788a6f14ec2be85368c3f190c2ec45cd8c3e19942e64bed8ab211c25f5c3ff0c7e197c31b4be98ab20dac2714be382ca00c45f14be783e6129c228846c97cb09ac0a64bdf8bfa190e32a86428bc72f7c2f14be383e605ea5f0c51701ee08f2303c60717bf197c2fd4bdd8036004c0334bdb86ca02ec06b4bc9885605ea32ec51701ee0e8232bc0d70b8f176c259c64b0b8d12be2e886350cb911ce24984ae88df125410840e7854a03a4281822d0a4617bc332865681c715141e1406f81ce0054071406d80de004403643f588e60fd423744ad895a15fc259457788a211c2060c0c1017e053218fc49f063d083e156820e8aeb15d42bd85768c7b05c45e4461987e20c7a302c65f0c0d16c62d886048b6f16dc30c45b38b6618f25ecc60b0caa185a307c6070cbe18fa105c2ad041516e62dc860e97af0df45ea45e18cbe17825eac2bd05952f4e0b0812681eb03c407a802681df03cc077802697a3151408583c2833701640cd42b185460ac25e7c0c3044513fe0318065004d13e627f840509f12f3651281f316152f2e50a8abd03da2a9a5e4c0c30992088a5e3c135027a04a25e2c137027e04a25e1c22f04b905de0b28176978305b4206821903392efe2c1857b039e09e25decb3d094e2cea5ddcbbb177a00a40168a04977b2eec4d3803113252eee015802f006a26520f5c1eb03e22a9a5dcc15f055d) (ReplayFast.packedGroup 6 0xfb40628357096a138267dc051180133e61f783ae99eb00fc679c43117a933ae6758cf319ea0c2267bc461091521ae176886a99eb10cc6254cf399aa22c2675cceb114d33c61da8cb499df1324676c0c3044933ae1bf891a996f132465b400f8b6e003a022c0450b5d333e1b98cce99d312f42714ce787de1d263a484e099cb00542028bd499c70dd46684ce187de0fc436a4cdf86ee333a66ec36f059532860f68ca099b70fb41f88cd9810211a41814cd78992089266ac3ef075132be1f783ed19991c661f783ed07e20b5416b840b00360c0a389c039195d1c3e01f837d01c91bf61f686fc8da31b4438c870f07b21c4a38cc3cd07a61c624c3c98705de21ca669c04f00d5333e1f783ed199d33462638bbe999f03141a84ccd85862f8a3a8c3ef0e9314641d746d580a20b5a318c75107961d22290c16d03710fce1f283d509b20fcc31885208da31b4436a86d299970dd41654cc98b5614e2663c1f305ed16fe1fe83408967035c25985be998b0214661c2f519830cac1ef45eb8c3617aa63dc55907ea19242ef8be097d72fac63d4cbf80ea021a65ec3b1197616ac2ca4cbb8762142c1d44cb784ca08921d6c4bb017605940f982f70baa176c30a8637067e13841c68519075901fe03f808104f130de28b8c3682f702f40b58cb702f518e631c82c4997317742e58039085a0b1265bc0b10ba932d605e8cb4994b10b401c8ca4996b13041a04181885e13f20bfc8e302ce0aa4156818102fe174c2d7844d196701c40ef4ca5994a05ea141c2830f3932c61da83408db703ec36d4c7398e617aa236c45308d932ae01c8caa995f32940bb4cad85520aac63247f585520aac3fa4cab994a05e2654c36109c1329e28f84e0994b31cc2ee4ca383e605da650c4530775327e03a83b505f132760ba890d8c3e11b2471c8e319062434171892099370dc429c4c99809e202264bc41103bd17961d784bb0a3213820e3c4590bca071a64ac24f04aa1eb2623c5b308951dc662387709927147c1784c9186fe14e2647c41109ed3236008801d01c9322e0398086991311a404081de990f00b41594c8588b208522e3c0b90b8d320e15582ad1903110402c819c98ff00d407d85c698fb01d46384c7b894e11b263cc39118ef014416d4c7580f2116417c4c738b960b12638c5dd0b82022a26ec5db0c6e1372637c2a9055631b606584d3044d31ae0b98c698b7a021a3d8c7bd048e1ec2633c2a9055a3052632c4c90441318e14087e098c3008c07245bd8b7a1762613c03f184d317e155825c8e5b1cbc39682830e71171e06a85c70565317628c825c98b711b41fc844a98b300d406a85c702f10d4e1c8835298af130405e833e86f300ec1bc8705818a039237ec6ff0dfa0f2c3824c5588660dec1654c278866309a629c5830b1e14d2628c17b09c2313e31b85da989b1554089829e989700fc5ea4c4988660b2a623cc47048a092c37c4c478db2091c3b94195809e0652092c137027e04922f7c5ef0be5134620682d909a126b60b7816d041913461a683a4899b134426646b3804e26b43594c4589d613cc3ed4c43841e08440e6818b082d16662be858b095515460b08128822304442a883c28abb16642ae4c418122024c0134c3f8a2a090261ec1ad157530ee4ec8b2903622ab241ac3d307a220d2413c32f104d08b612780e90a0608b261cca2d03e62ab2507c11d023e283a5b2cab716ca07cc51a4c3781ee0e9236ac3cb0da930d60ad80fe820b04140924c33807a01aa5fdc12917f6041c0ee4c318026006c0354c2f855204240a64c2d821209e2615c57b09610bee17d8805004d30a60ed84971855208e1928822904f0c8c4134c1b893e02841904c1783ca22fa5f4c09b17d130165578a2f03ca2bfa5fec12301811b1e23081da8d7f0a5c5fe42b182be0ac22d1c5a30d8e0c9c41145a386620c8c35f42998532305a102c10917f105760ae82050b46179c2f982a6901b10bc27b47eb893e1faa404c03b00cd201608280db024d1fd6061821e8c5f03dc1d1455d980a18bc2ae47eb814208423efc31f172a17da3d4c01d01bd1cde17e857b0afe0f161e286e5827e1862359c1cb041d199609f83c48bf3110402c82da8bef028433242f18d660bc229ec03b0cc2009a178c8050bee20343f587370dca0bc414582810f521f7c24485470ae616a461442f18bee203439b87eb02a61b9415885f90be20cbc40485a9090215cc18687f50a7a151417845f78fd61cdc3728c1a8b9f173c2fb82a6985711a430c4bef8a8a2fba614c32f1011309e1c08bd4984b12542d484b09847100c20884fa9843073c10b8026983f041408384fe983b0414083802698370f641478b3897fb04245fe4c198a1e1652266c4cd0b29305e24481fe90030144033454f8a9e09e23fac6e5079a15cc2a288008dcb1b94359c6b302c202bc04b87f50646201260ac46103b1304e2198bd488df061c11f814308dd303e0858bee8dcb2014607832f101216a437244998416084424c81dc9823019405645d1855e174407f4c0f8542303c60488088d671acc40240ed81da0e3a607c32f1009152e2a5810d043a09ea514ca2903e62c3a606c6590955302e04a8bf69813120c2564bf5809e0662359c3310d652fbe17e83c497db05845844be98602020a5e4c2fd063d2ee6088855107892c2604b80ae8563)) (q (ReplayFast.packedGroup 6 0x4cc09f80aa91e7031c11148f180a20b620b5c4bd017205aa477c78d05221c72045c0d70012022a476c1610155162605c858891d701f40ed48e9884e32720bdc4c102f51ace4d686b291cf1f6c62148e58b0e30aa2cdc4130b35237620e8ca68b2f109c5f343f38b2e0fca2e3c0350b8d233e0188ca290bf00d40bc44f786be13da41ac165198d15de01982c4884b10942bb43cd879a20d2079c0f310bd188e2198cca86a70dcc1a942f782ca0bda2d2c5a50c45195604b8654917b0fb45e848bb805223c245cc133027e02ba454c17102de229e14e88a3854221f6084827a90df00ec072462f8a2e18ba35cc6b906620c9c40e46b98d860c8c35c4821807a019a362c05705ad1af609e8135024d134600e80f109a11aee35e86bb064e0ccc41046bb8d7a1aec19286c488c7118c18146bd86620cbc19186bc90d710e416c486780aa053242fc18d047d216e0d98c3c902f0c9c40b485582c2024c0a6483386ce0db454e481f9066215440f82e313e9215642a883385d620ca42ac81f13e5214e1728ad6909b02e415a4183886e060a423c69f0f3e0cac3d2483385de0b945c9481f85d20b7c4fd475b91c6068c42b474b899a08921f8c3f1012e05323a4c6270c2d195e24b84168c63161c30c45fb8afe161c2b645bf8b4e14ca2c4c4bd042513de05d8cb088a702ec05c8932886b0fbc1f68357898e0d5a1d5c04f00cd0d4626484f6856b00d432b8178854f18c43a5402d876a16fc64f402985c600a41f783f1054d00a6423802908a60ad42c484bb103e10d401681b108420fbc1ac883302f2176c31b8748856b207c21a81b106a20124426883306fe0ad40e0877486a3213440f843503621d6c63f83ab10660b762978cf8805300a42fd858880530fbc1f682c317c60b74429885506b20db41a88bbf19ca00a242ac81f086a06c464385db0c6e20cc25e842119cd214e0248ccf106500a61f783f1005121361ac884799aa20ca3adc0bb01721d6c22984d305b9210e19188028eb70fbc1f680b301760d5c2294603889213822fec36509c117ee668837110650b761f783f105b917a662781788bc700d406a42dd92620b74472445387de0fc447682dd12c110d61f783f110ce0b7442943ab87de0fc449e82dd11cd0cee0d88c86856b14bc1bf83aa801f210c3ad4007800e0cec0078305124a0ba4463400f801e0cec451400f886a0cec00388d9124a336c45e88dd056a003c46342b588a607b4039841b056a00cc42388e111b2333c46a835b0bd2178c2fd86030bfa098c30a85c30c8633bc045847111860f4c65a4847856a0d9c6508bdf0bd11f161ae84e2886b249421a80068f8712ec270433b800e2494426833b086b22e438c896905c2262c00789568677229c42d800719b6213442a89250b22160425581fd06762454667891a86770594210833b0e32243a19dc453086a0aec1f783ed094e2fac3e1833b0f89210e42183cd108d216e0038cdb11ed21560f981e511f5213649282e9000e0c1448548398186037a40fcce1121d1d9e05e816a8ea3335448d474f886e010c0d581828c0f10840bb44db88c20772153c8bb05ba232a0c2c15f0b4a0a9c319899a800f001c024c92505c622a467082ef1099001e675891f000e01240c2800f19be16042c6853307da0fc44bd83b5107e0c8c40f4185800e061449283ff930e0e0e67082e312c5071e4c6851f1281061628c837d075501264b9800f86fa3352003c91f19d624941c18ccf001e0ad420f8033000e01244b7897706b612ec16285fb030a0ffc0b288ce830b0fbc1f88437086a23ac16e895c8093249420f818505da01220c2c03306b6327c30382c4809324946678048800f247c6758383001e2494667800705da01264378ce105c22582003c91f19d60e0c0078925000e21ac6758007123e0e0c007892519c20b844ae4007923e33ac1c1800f0066249420f835b058a17ec30a85e107fa0fe42c083ef027605042c68459076a33c41a080070166012447e893911c20bb443f803b075e14d441680df11e604a40d2818504ca08a410f404987fa33ac48f8383001e0d6c0198925083e0b142fd8615076a0d04059860500ea0bd4678845908a217fc31486370c06170c22681c70ea2136c2ad82ed10b6217c42a887d009209940fb801303b9071e03a803b0093037c0898cc10109003e0078948805323a416e8944801f2564667894d06ba12ec492841d00ea16042c68cf90a6a00a44a282e7086a218c41688e902ce01240e3892f0ece003a0e3c82d11d2059c01d80750276050406180df022604a40e3821f0e9e1d9e01888c6838f0ae40e3474f8452096403680a5118e02140d285bb0bc206120e3c26304ca23e446381e5038d00a6667894d076a01d41f7813b02820fb41f882dd05aa0b5c474840d0022010400e805102ce218c01481ab001e24bc1128bcf01be0964094829304ca1d9c46381e511f1003e15c8cf1017a003a1c1c9510b1a33ac2c08533123e249420f80330e9e0b1430185df131a0e0c28f8941107223640d282b29073249441988ef105a0b9c439483387de0fc447782dd12c520b601d81b519a51d3e1b3898c8b130fbc1f888f305ba25aa1c1c98d0066107c2c4858107da0d9c16285ff0c6e33f41c1882d10660f2c1e684db10721d3c25a84bd097615c414b8ced126533f61b3841f07de) (ReplayFast.packedGroup 6 0xf725e6c55907b90bce1f583e708a20bca309c1af10bd0cde03a82f480d30fac1f285db0c2605dc19b819f014a01a25e5c74907bd2e4e08d83de8983031401342138982084a5bccbe3191218625a9c4e709da195a5a0c2ab0a1a1652587c49501b12bfe02c844105b1083628983a28133026410644cd899a088257dc42b18a12bd626784cb0b29026604c81dc928313142618594927f151c13d4509928224fc0a645078a12141c20b479b8a160e9c299438f81d60e3a2b6c5a70ad906863cd81a1035e06a45504aef88be0c0a573c43d0b292a961868cf3061129de2fc8211093e1c2a1abc38b06ae0e124dcc9b916891c9e2068c4286db1c9c5a38b6d06da29da3cdcb29154a2ab202ac2d505b6015430c42838f360a0c3d54ab38052249206cc5ab0961034e06c800301a52a8e08d811f14dd29e653c8a388f1b0afc551478395760b8c559471d8e3a1e3414487828a1f143c5c94a8d8a2e2a32268c50f09a1233e21388ce8b3b145c2ce492f888224ba102c29704090eb61b283ac82b7056c59441a195ea068455d4ac9977e08fa555c3a5075d2a960d28aee954710e420b4a57802a007403547bb97961eec5e681e51475007e00b801f00d528a6028886a943b2adc5b181a515e127be62784e4939f10e418b88f0939b013c0cc470d8236035c00480848c972bfc325870c8e4f1c9c53e836714e11c9e1b58369169907b60f68726937b025405541978876065a4dbc7610dae09543b647bb9796079c5e641ed94522aac0f68a1c8e4f2c3c52b81e515cd1bc639386f0836701e464241b185021eea0d6ca1514c2046c55c41a788562dca0d1c1a3034e271c4db81a91379069e0d381af0342273a0d3c9cd13dd068e0d181b3034e06b455241a383462a8c0d58ac8834706c40d18afa833310ec0cc49cd834a2732327c64f13d310ac2168b4c93970e6c1e349b996ce0db453a46638cc627a44e589b88cc72d043318aa0968306c40d18af4961727a40d789b895ff1c341b2836d1685272e0d881a513952a1e25d84e294e72d246528aba93bb29cc17482ef13b929ce4f482eb169128a60f38a289023081c61e47b393ca0bac5a246ab89a61aaa3d8c07303ca31aa3a1c42702f11bc6378874282a7054c3d841eb8f662d2416f8b5282a707ac58581e3157905460a981508f632bfc59e81e7155d1cfe3d886ea8de3204414287b884931ec412486f08e532a1c1d7415b85d20b8c5bc415182b60542140c2810e5209fc39f4827969e2d8c1708b448c97192c53947b385c60ba45a0473d964a2d8c28f8b668e4f1ecc39e827f0e4d1ed617e831c85030a2c14087b48f670a2c14087b28203079408046d38dba2f3c5fc415382b605640a986d286930ec41a483ae9047209c4118844992b10bc1a84c8b97ba06ea61bc483082524e60b781f8902f18b461b46ab81960d52348c2f10d56095434846c186461b0235bc8170d6d200e19883270fe11ab619186ac8d631ac419888028ecf12f43b3410f821e24e2643c23d036a09025d0c3b11649280e264822293ef025c18e46cf86920e820afc15f05de0b8c4fb415f94060b945d0415b82be05540ad86ce98ff1c0c5924beb88ca077a385c43905a9169609a85a48b2707f40ff829303bd054638581510e85104e0b781fc8697161c2c5841309aa0d2c01345918b26161c2c8857f17d512662c98591040e082424c4be58b2616445f187cf17c91a5e34c83230d2d310e02a82d8987b11940ed4c2b80fa05325f5cc0703392f9e0b088b9024d2efe09a8bbe97c711940ec44a1881a10442504bdf890217ea5e8c7ab0f3a25dc39148eb84ea23ac13b4bcf821e076a402c0ad015e22e44028127007631025dfc143015d2a7e2c3858b04322a7c12046a992ee1aa25c9c347074115ce2c3857f0ae52b5e16c8c36953f04f413d4a9988b6122a11dc16d02e208ea32bc49b0cad2a3607b8c3709a6090247dc2c3057e0e723d8cc950f611f4e0b882c309a6105a373c16f02da23ea068c0d10dcd136626c87d292df11f425647d1874625bc1ce47cf80f6076a26cc7d109b21f3a4fac3af13ea0ec2544c0bb05692a1e1b783a493f70a3c393479f86461e7a4fac345186d27ce13281d8935b03dc12040d18e4603443d0499b80b606ea4c5c1870371261e028831c8b9b05841f840ff8b9a03fa4bbc3d9051e02324b7c0f106a9148e5438a8d05c22a62280c13d04810e3e280838e888f06ec0c3825d0381039e22380e6893312640a645038a06093c291496b865e1e924b4c3b1068a0eba2cec0f7047d039e2ce80e692c300e40bc43ab807a0eaa437c86f12bb00740334957865e0ccc35246a38b0e15fc14b85728c43061c12e45f586660c9435142678192099a151c153051e0a8a2dec6210be904060188101191504be0188001020316f40bb40fd820204bc07e494585b202741054939821a13fa2e8c5a10ba124ce34d869712630ca434c45d182b21742497c059033108b62d0815904590fce28183f2893304fc24c820a84cf099c112491b951220cc54f490f9862076a2f7c04f009a0902157c52f04c108b611685ef055d092612486e8893309ac03e8498921709ac0ee48fd80c21d82319c2f10f3a095437345a5828602aa046c99b0c661692044c52f07610006046800101111efe19587be91f7025410548f98fd20bc412a870091ef))) (q (q (ReplayFast.packedGroup 6 0x1a4c030868e80bb017c02e86d687bb145c4d641cd839a14ea1e3c5c901a50f160c382108783205c54941d783ae026c5bc436786ce15da1d6cab312810e8e1f78c18873b0d64037836c86a703040724345807613021a1c261047d065e0cb84b08427075c03d8c2a81fb03f40ac85ce817b02f4109417b806205ea19bc30915de0c42124c2490e7d0c662d582590a710bde286823c85e7109c48688ce85d7008c00980de85bf2a8c503811d145d05a60b480730b5d0b3e1768924858710ac2f48a8682ab02ec1b284bb068105161ec81550ab9044e27884e9082d01a6156849d0b29005e32c84b0801b0b7c034873700d20514089800d07ca0bf417582f30586131c1a282d107221a2417b83c50a9a0b3c00b842f060d0bde0068497002e0f020a2c11307ca0fa441483e707ca0fa441d82fd07ce0f941f4883b001a0bac1b883750781044e17b81450292025c18c8337001a0f9c1f183e50d1a1a2c361883f0a160ccc41e849312821654254842f08ba105c1688113060a0c6a19bc3e707ca0c640a280970d860d640068333107a124c19b842f09510cde0a483e3001a0f9c1f280970d860ccc41e84931282146423984f486330c640a2813f17de05241f1800d12820d6419b84f507620f1a19bc31905fa0c6c16882bf028a05241f1800d12820d6428585950a9a005c1844319828a050c1ac800d0b16126c24b8319074a0b0c263801702250516034839f00d205143da8391062e0baa00bc43317aa005c20b42c589360b44190411382260ba41624145801a0f9c1f483a3028a0d4c25a84c9098e0e7418b897112f224d405e83430c2e182c19b889686a7162c24b8359001a1f441e0843317aa005c3c6414586b200341f186190642051416883c1058210cc5ea801706a50386160842f01c10e8e1d1839e828b250426384c3028a0e821d1c3dd001a0eb4263858b11f6125c24d83a3082d0f7600683c788660f064a782e913090eb62c5839d07420c5c1d643a38b0e0e8c09e82fd13960c721d1c0170b160d641d1831717aa0c221d6c13d028618c41e3439f85fa18621cec39f073a050c2c5832086a70bfc20b42f787d20f943fe42f386360c742c3866485d70efc1e085870dc90b7e1f583e50fe100360068922859f15242a684168577124c30c411392ce0b7c4aa4071812e0c82034c3e707ca1ffa006c919022601a4496841d00e200341b7897d0c06236a006c11300e2003416582ba80e30bbc006892d059e0d641b582cb00e10b3e496841d00d2129c2ac85ff0c5218ac322865108d60ff427142c9807a2002089c2c9123224b403482e9094e10744a983dd0ab2252c211894705de044c43042c9923224b403482e9001a0b8c177894312ca21941ee840905950b16171894280d30ba4034890882270f9c1f483e507221b5417e883a80d3003449683e707ca044c1828069112e260c4b883370c1a16dc31482ef10e20b2c1ac83df05d6046c4bc8377115d01a6006806906b20b2c49682bb06d60bbc03842bb85de21da034c00d125a01a416582bb05de212215dc2cb05760cdc177886885770b2c306862905de21dc16583e707ca0f7c08d80719896212a034c3e707ca0df41b780690c2e0bac449897d12da22b419b811b0c1a18a41ef406987d60f9c1f2860b0c4e0aec44d889111020f7c17a8069023a01c4442888b03ee1b1c26d831f1772207215dc6270c160f9c1f2833712ea2e4c4554113925a0f9c1f289890576227c4c8811306fa0dbc45b898102362f2c1754113801a044a15dc00d06b2044e16582ef10f5038622f841680f3186c328406987d60f9c03c84590549003649682c5001a10c4494400d801a261400688df080a10641f583e9058e0b2444e898f03e600c41ee855912fe01a42ea85dd0bb216c42e0862b0c8617fc23883f506d60fe419988b5010e0d4c00282cf12cd01a641a87051169003620c83e707d20b8c17784a705ee0f8425d82c907ba0b1c0068869119a256c4b88051112207cc01883ad00d222ac2db8cfb0686067c03380b3014a0384089812e801b12ec15d83e707d2114417986110c1a16e42ef85b70686003400185b5088a1d0c46d43e188020f84203860f05e6181431f8597111e212463c88968c1f21a44b88c7912b5108e22882f30c1e11aa203c96d05e6181431f859711250bde17782e3080e0bda204c36f12bd0bde20083e1080a106416382c905ed0f8642788c911ae31e446942f7894e108c30e82fd07c212f43248c7708120bdc4bc86ab1269192643686ab10b1187616a88f110e20e444364423911e25940f98c7a87c30f84438886d07220d3a1f0c4a700a231dc20482f7112e25e40f9803117e601a4457863708450bde2ac8051094e0f9c1f28391112607cc01883f500d2192431485df07c20bdc089806f115910264be83911305101e25382ef05c61024203841908020f9c1f484bb05920f7444d88db10ee25940f9803100a223c403483010b6e1d24013460386b212ec175861d0c2a177c32683dd0c06260c1be88b28c0700d4301474981660d0a162c2c512590cde1f583e7066d17fe1f383e517990bae1f383e909760cf2162c41908020f9c1f4890905d60ba416f8879130a259c63b839112fe0d8425d833d0b6e17fc16280331139180e30182b287bb0f9c1f484bb06ba0f743a4833c87bb0f9c1f2855906ba) (ReplayFast.packedGroup 6 0x218c428841f195500ae003802907fe0e0c492400780562acc4928007034a1d440a3804907020dfc3594147805216340a3802b156605f411f8925000e0694210875106b2217c62c85dd0166172421a84530992178a015c925000e04ec0d7802b0b1a00a42c0853508421d441ac8cab1926256209dc029120900ae014802b19c2052c09d893c8297052c0248751124a001c2108359035e184c2ee85c901a6046c2f288a082971d442c680290b0214d4492837d0283071c178402b8b1a00a42c085350056249442e8c9310fd04ee1718924800f04ec015892500521d441ac8851118a231c0a088e10dba220c003811b11ba0f1c328414198aa236209dc9250056214467080d585c2232a015c02b0092033c1f783af0056249402480d5045a033c014875106b20fb40e387110e2e23644c683cb13de0cea06ac9250ea22acc1bf81ab0d91033e01487510b0216346488534805700a43a885810b1a033c17382cf0056326c29a402b819e0b9c1678caf0276051c014802b124a1d441ac814b07de05041d789370a1202e406a82ed0b9225443288ce3131a12f446e42cf8ea21c7c167894d06f625ea173c05b0052033c49283ef0b1a0ce438f8ab303561b841da867d05ce12a437e42e7924a0fbc1d7871905ce258a33ec751059e25241bd867c8dc300a4559817d07da06fc370471f80521d442c083ef0b1a14d41d78386805b181430a802c8bc7178c059822308a51b2646c875107021ace3a883590b9e25421ffc14b028e04ec0a086c885bb00ec06f4029924a0b740be802885bb0ffc16e88d887ff249435987510e3e0dec1ff42dd85ba1aca38fc6b3005206941f7871f0a5e0eba38fc4210ea20d6465589508e2711842b581f709151c363d187a507961eaa372c42b19d11b7625d84bd0dba23522f2c751019e00d40bc85db0c6e17941b788988bcb1d441ac83ef070e179444a46b38d6622ea36eccaf11851b3e0d28caa8d672494116875106b20fbc1f688c111120694003811b056a02e405d86b312011b26284887301f622c22e7ccb90b9d1b0e41283270d911ace66689148cfb25cc1da897a8ba319f4403422d883a108447040e9845a03a40be899b0ba11a9e23a847d082d1a4e23c84850a0d1a3e0dc806c8cfb1ccc1e987fe8cd319a4198867c8b7b0f7412e410387a6040a02bc05710cd14fe040846903b50a8e04f80268207040c29f85bd05450cb6196893086ef02ec1a042018b1615fc29a40c5807e03141bb80e4830710e457340198bc2060c2d782011965005e00c801687d300641f444078032101a238c01908e1133e00c84ce839b00640e6434580320d12089c01902251a3600c8c0c8d17006460e45078032141a344c01916a51a1e00c8c20821f006408746838032307a32bc0190cad1a0600c88048cff0064622467b80321aca33cc019188119de00c88e685f7006417d467580321f6a29ec0190a79196600c86588a77006429d454180321502077c01901dd03d600c80f489ff006427f40278032009a20bc019082d19ce45c80828cdb15641fa4645806a12f457d462790a6271a1dfc309077e0dbc552424d84be09342ff442d87860cda1adc35b08590eb647183ac893312643224347868e189a335c8a90b69166e20a859a8c3b043430e45b1807216c2204c3a7081110a63ad88be878b12541e2436788520d9a309c4210c251996017870c869710541a5464980621ec2322c46517c9189e2068ad68ba309542e8459b8a22166a116c247045916d649c86730b6a189a314c0970c31078e51281e3142916d60b8816f0b6a1b7433b867904fe19122dac5b50c4e19122dac6810c8a07840b8816f051a0a4431485b50cd9191649c86728c7324fc14d463182e205bc43e46298cea1a1c14386828c4f05bc602461d842e09ea2e3c3910bf11496292852b0b2915c60d285c687b7162c2bf853287a30f441ed83d710810b7e16f880e8583124c06c42bf85121fb215ec7930e3e1e1c4bb87968043161c2b84019803219ac160867b064619fa00cc0a500420af400c82bf00ce207a30dc50d047d183e57e8aad03ce2caa301c25705e117fe57e8aad03ca28b22f6c25312ed0b0615f82c113ed17a655b8b0503ca28d2216c039085a18e467845cf885a25822dcc429097a02f42f68653195116d6084827280ef2e2c1708b8e808b01dc022455d885a1c4a2a6c55d0a990c6628683188b6310b40bb43638ef62e6454d8363175d165e249831a81c7335c31680c901c5133e200840d18190d3e267834e8aef26dc228455d851e1cb22a6cc630e5914163f5886b04210ef62ca83bd0a0915260fb82a08a0b2bd41aa44f5847e138e21e851718ed130619187b88953169c29a853909de0ea224ec43d0a1631da23dc051186511ce2498a2888bb116c22e8594849f03a41278c3488e3121c23d841687d31f6c20b8461041d0e161c583e9070911ae3a68819106225dc41b44518ed21d8438d89770edd111635387bf0f8d03fe2018c8e81db1e44195879881d7141407580ff01d9108e065865c88331f6438082470fd1102628586ce880f139c276841687d7142c1d040178b56005a1f1c46107c5073620881cc87d3131c07043e78afa0f962c584b087c7136c0ec807b04210f863168a92871f03ac07f838e83eb02541084061812e0aea02fc1f5157a07bc51d405d80ba)) (q (ReplayFast.packedGroup 6 0xdd625680df03c2196c33e435f82962cec24c814b1676037c174847b165d0d6e60587cf17ed0bee3cd83a706ea0faa094c5b5025204ac01d868a84d70d7c26b41938e5e0a3439c414b815a12b423e84750902064c2d580df03c209ac1ad801f18621b0c150829d02c20424154814b0c020bec0c0435b8b56196c2568475090207843e7871084d7064c2d5865b095a120406f81e111ca12c45df89cd05420a74335825b04d62a7c30140178b560f9c00b842f0a690d0e3718789048e1dfa0c9c193015903ee07d8c3a80c30c04030425384a60bc212bc5130885094e12b82530df1093658e8b21164e2c4c591835b1559064e256848103c2064c5f682a08327037c126826101be2efc1f38343009e30c445c88e5095a15240c9843f0f222bbc2f4896907851526256848101be07845fa8c0b0541093606f8bbf095a1204126826b0a911cee154811484d712b40f08161181609aa29cc3c90ead11ce29a8c550a710b9617789be850b0b8c17289c683b3119c0ec41ef83de0a1439d82870e8d07c658d8aad03e22caa1e5c887124e07cc45f428584fe0a343a041ef85160a44142881481bf02b406f85ab00ca0f2c0cf81e100be078c23081ef04b206d438387cf0d8e3054011807d01b223945df80af0b1611cc13b8161107204b411183a5099214cc1d483590e620b7c3bd87828e632cec24cc2e3166107be1e5805f01be018c2da81b901b22c3c5df82010b220bdc21784c9002d07a659d82e9165d037e03283cb03c2017c0f1846103d206d4383853f0d8e1f3c030802317ee037c16f873106461cca0f4c3cb03c2017c0f181e9177e16d43c781b9030e063c60a82190d4d07a612e849883c730140f181ef03d22a9a3bdc1ef1472281c519842115111bf65b182e9168912661e5870307c9116e0f08c670f2d0f9658d8a2d03de2ab202fc05f155e28bc0f98b3c879702b424c84ad07ca078403288e501b2124422d896f09020a74150866b07962fda24cc4ad07ca07845df80d9093205843bd4631860a12ba1f2c3e50f32239437e81e109020a8406a863105391e661d885e8841b08340ce479791ea305c44346fd8f760f9605681e1095a1e5c23081b50e0e27cc5df825d0dfa0f941204797815a12b43cb8095184a02bc0b085488f2f018c25681b90f2311840f0853f00c227cc5df878f087e06723c7c3e7047910fe57f843f0e521e365b182e3169d069e21381a68f0f144411e477b890215223b3c07d121507560ea82650ebb144412047558a2e09721e5c4170a9619e2007c00f07b20f2c3aa442388462a4a3adc7670bd717ac62b426b8d8e09ac633809102291d4628385328e530ec439483088e9b2fb4478474b93e214d4286819c8e9316a42554479890a11e42884745867620323a1ca930bf11cfe180861887c30f8432e47378a2204ea390c29d043209d2003c00705ad1c7e2d382e68e3300fc5eb47178746144c20b471388220772388cbf705411bf62be85ab190e0972288c5150a22105a170c5270a5a04ea091cae5159a0b84569412188c2105a07cc1c70246048407c426b84d601f426d46e18ac615a409d45298a5214c409d46dd89fe19e404146cf8e8a0a1440946c996ea2e3c28f8b90821f16d4087827886930d2455546c38a0e14d22b7c5a70add1ad635b83230d691b062c2857b0a691ace0288aff0a091ab6477828b051a1c8207cc0f902291a6e10e84168d33141c0a046978c521422340c22f190119f661886c68cc3051c0ce465197ba0702322ca210a3e288a061c0c3004d180e23e80168097012c4c345ed82c2042409345e58272052405745e3861a02040fe404d809a178a045c02f0b921704045417398e205ca2f1cbbf00cd17165b38ab70c8a2c5a2cfc42b10bd165661c8b2a8b1b233c2c0c61f0cd915060188cbe8a7b1ab435745258f3e1e92284c509064a210a284c7f3065e1fc2281c6c306621b0226bc0bb023600bc01685c501ad13363d587230f3a1e942f6875c864f1a5c19383310f1d132e1fd84d7089512be0f58a2913b909d64518274835705840d544a989520cbc192869900e21e3a254c7990d360c8c038879088bb09943164453925e320412c8a92886b124c30c831f0f9d093e2cf8503095e093a1ffc07d02290fbe2c5843d0c520b6202bc42702e9001e00380568307001c0c143ed800e14921e3c00709990ef6003845c8707001c1de4353800e0d4a109c007042501a6003806886e3001c3a5433b800e2502173c00716810b3e0038854845b001c65e41c7800e2ff20d5c007185d0536003853c8297001c3304147800e301a0a0c0070a81030600380c08277001c2ca4115800e053207dc85b161503560b08680810f001c02b82d8801300240018086816f02dc08a80d6819f10342658241190e2fd2046c3350f1d01260188c6880571e7404687a4800f001c48f4029885e1c4a008c0110f51001e003875100560e04559892500520d6402488c512761084367404980562acc003875106fe24940d486c88057001c06783ef075e001c067802902822492003c00700561c7c2c680290b0214d409d89250ea20d64116860305e2147c0e388e106de32ac4ac402b800e012409d80fb124a1d441ac8ab3035200ac1bd8371028e338406a88c7129a108405d82b50236223206ac9250ea20d6420f8cab01a9051e492875106b2) (ReplayFast.packedGroup 6 0xca201bc5a70a69007e00f847b006e01b4070854900e2094c2c5857f08e5038600f847b006e135a067c48903fa07fc14a8c888127246c1b484aa803f01b42f28bbf1172024c37e80370b36033c129801f091607ac4e781a107520b440d5852b0676038418841ab84a60cb43f286fb04a21dd20d0c253074e17e427a81a10ee1024e0368bbf006e114406781eb15fe024c12940cf806e0742049c1a10c36091a035c6950ef20cd43bb40378a92166c228803704c2096c155806d18620bf45df88b907e20584286801f14ae0a44052806b0a5e093c2548c1b09362fd404980cf0751024e2868bbf0482306c17f82ab11720fc40b0809703d60c14163835f0bf6195c0d5821901261cc2127c2610a5e114423d836d139e093c3ca832f0f25093e12d82ab04c214a42988a5704860e9c2fc8c77049e30fa035c78d00da096c1558bbf117215241f8816104c2143400f8c3114ae0a442cd8037048611ec03583230b7e26e415e406b8b3611ec2a4826104b601b461882fd05fe025c286801f14ae22e45df82910716044c1628356806f098412d850d0556090c01b847b007a01ac2f782710a5e1e32138c06d177e22e401e806b059e11ec618859b08a214240388c1b092e0c142fd835f121e1eec1ba40378b36098412d806d0a1a007c52b8bbf08a200dc2848271064601c460d8689139a090418884c903010c8e296852f0a1a0aac4e782e106760e0c32e85f918ee09042008cd70a8e13f2138c2ff012e14bc27884e90226195c16280710bf2287201bc25b04c21434036801f1862295c45c8bbf052200dc13840cf9836033c1d2427186da114420c403784c2096c286806d003e30c452b88b9177e0a4401b83a708a2166c2848bed03d609842988a5704b614341558243139e17e42948241049f0dc4127854704e2078c191837485230aac148403784c2096c1ed806d045215240388499143900ce26080370066281a24ccbf10931122e52b848b00d9166e184806d08f627dc2a4448b98020b3c16e44198fee0cbc3fc4291905a0a4412043438daa31dc24d862884a7094c36c877304aa0bc2194cc0b03920a7a148c03b091620e2123c419048e0ca41a1428b85220a2c3f6457789da05022a4c4510a1114ee1a38cd686d3246c4198369176d149615587368a27295408c8a9686c7300c1b1422784de325c11344d796520b8c58f44d58b0e0dbc16383c309aa195c66c414b8212052a267c5850af614ca123c6df0efa091c3c244cd88620b2a245c1610299073e0b780cb18da073c013432d8a6e31e432540ed880a122a046c93301da24cc196808c8997195c19042118cea0842260ca31005e29c2255cb9d06d62e6a24cc64f156e2d9c58b8a75168a26e401a8c730b111146030806c880701d458142b7883a132a048c0910ce5011615b804487d3102c1f440b7805e02da0e6c4030399112620586768813102c29d40df81be1a9a078c0f10811037e06f866888171b9c334414782fa051a179c1f305e50fce0b88686832f087413b410d804e04340cb435b89920d6a030cc0900c108ee11e823b01dd08e63c3816d04710f9601386790ce50d7e0fe81df068f07f413281fe8647295c0fc827106e10c0e1d7834707610afe3f386ff048e1f5a0cbc5b5032e09e2124c0c90229074659482e91639065e0e8869b04ed065615f87dc82b716d40e78277043a13fa07ac0f5074105662d484cf0956123c20383da829701f40ef40df986e0182049c54d0e390186333809301be01843838c0b029605640c3857682b3037c0308c0b02960924049845108162f44181414b961e01860a58195038212b40ac816d02b606540c786a708ea25bc0c683e7032e052c032859b0046018416c8bbf1172321c3e98bc1074a30541d786dd060a209a0cac1970126037c3b086d70ede1db412a83230ed1056e0ac814b032a07040ac8195032e32040b68063033a100432a80df029609240ad835f01aa0b2a0cac195015905660a581b907ce065c0a5809301be19bc3b086d70ede1db40ac82550ed21144564875f07e60f92191c0df01261d8419189770ec62fb438d443f8e2e04ea147c7ab051e1e72205c40b0ddd052e0a58161095a120412180df06e9102e37586f312ee1b2a0a5cb0902950f9606a876486eb2f443d2435f86be0c0c19187b70f8225dc39243038f721f243d7830301d10d7e37683230ddd0d6e26380cc86070d7c3dc40938cce024a134caaf194a2cba049c0930159093e13483708127067c049819707ce0d6c618840b177e093c6698441007a1954413872913ea0c0a1adc0df032e067c1278bf5012a02bc0b0835a849f067c0cb8261034106ae15081ab0539065e2d584b10926052e06f85248127065c04980df033e1bac3d687bd0f72052c224824e832f16ac04984b10926037c26087b68127024c0cf837504be16a40cf8c25032e06821bac19f087e067c12d81a081270f9406f8375012612645e8835e89330a8458d443f8b56196c0cb43e5833e096a049c09317ee0a745e24093833e2fdc04985ed180202b21bac251048a1ba2147c28f0e45033e35580cf06a90d7e4fd87ca86b7133417841ef8c720a820a3c8e3028d052e47e86ea81bf02b4333835f095a052c0f1846101be078445c837511ca16ac1ad86ad03de09dc487870719a60f9401e819b03d50f96117825307c9)))) (q (q (q (ReplayFast.packedGroup 6 0x274094819500ed04a6031816102510a3e26184c9081a02b400f806300ca06740268c86819f02b4014842f08c205bc2b2850d082e0cb426482cb080e05f41d68207019e0a3a203c0ad085e05bc230850d065a0b2c20b84c9080e007c03180290a020e0c04a85050762209a286c489085e10342b2855f028e142c014846102de0a3c0ed802314060a4432b84508a1702541084501800e130227ec6570c5113d633084c089e32bfc0dc42ef85d6030a169c2d316c60bbc4f242d389360c6c169862910420c22257c49b063618a427884af00d90d8e1ac836289e3126c18d862905a613c4256833289e3120c4108006895f11040dc44a18d1e06fa229c7eb0882306a116c49304590bee17d825c885312c424984ae875304ac25043a3900614f216dc42f00b2110416d839305b2320c0b6852b077a105c26284c90746127c229437f86fe0222106cc8104190d861b0855c850f067c00f842883e72ae451b81f316d50a0e1be806e817f0a0c1be82cb080232ec1d4803b0e9a02fa141c0d50e1d09fe14187ed0f5609fc3f042838aaa0a0c143828d0fb90c7618d8209063912a625487a489d312ec2fe44e58bf2306c02944df8196134c1c8836f180513760da801e87f3233c17985d707f2311a26bc051074e0d0c03344cf8cea2faa093c767024d13060dc801e895700c463e8176895312a419787a689530184198869e8943078c16f87228643064c19044998d06007a127c537049d12360be88e302da15da245c01f064511ee0378a748057078c015446b803e02b21b9c3730e0910fe21f813a844f0184113446782de30a429f8023059a026c1d3850e88cb07dc67b434b86960ea222dc50f059911460308508888b2c742ae8aac887b10f45a643c780da0c8a1dbc13b04660f1a0bbc03102ed0a9622b83b706ee2f6415240539902014c0ce418195e206045b142138b4a02ac04a8212869702540fa834b0421110e19786f0887f119c0ed44398872283c2894439950a291c08d8b8c883716d42df84cf0d2615ba187c431000d032611780c880fb08c403e811484df060c16d40cf8912033c187402782da0164013407d80fa09bc38982ce851f0e0c67b419383260a3a113c96b0f4d069e0d38abd08362aea063c115018e089a0c0cab7162e15c453a40ed81da0602145c1870fd5064e145819288172d5c5b683b516bd06163ce81850f4901a628a80688797063c12e4371828e0672041cbc5010503961b683a0817f039438280be829f085c0a7422780fa089a108c40b04210b1622d83ca839b102c0e6420988ca0822061c171018504860b781208033059c00c415b82b609e200bc017095907560b781d4854f0a9c162837082e717d4222402180422a6208fc3a5023e047450440dd806205ca041c08301b7037406d8026882b255c3d343a594fe2ddc08d8a3e817f02fc1d2438388c21b4c60a420984121f3a10fc21f05e10db62be836c86431b24178421f8f9a095437a4107818e087a041c10701050b3630c831d09360b6a15eca2f14de2ccc59c826b1669098e53a8b6706d62d820ccc31f125e066204dc09b0cae18620a7c781004d040e210811b151102a64f380a9146d03ae57f831f070501de03b8b88800f001c0f540d5802a2572003c6fd0912001c4ee852f075e0e54217801f036a20341a884150641001e4ee86fd003e03542988519066601940cf84890486001c1c883a70a12090c5f6806f0c9611ac19787f6800f22e42f2804d00a20b3402d86d507520d0c0038bed05fa053c15e826301d60ce4081832f10161fa44bb873481d70d640f08389107203aa0bdc5d1001f0cbc00740eb81d62ac44f4817a81d71574174843d15c22ba456084390b7203ac36840d58dfa0ccc1d7839507220e4c1d889dd003e01940da825d048205c406a8839071105ee5588b15168605ec518443d8aba0ba457644398aba0ba4570875b15810cce3588333065e1aba20cc02701361cfa1f8c4bd07e1102621c8c7687e313740ba400787e2001a1ffc1bb04c1082e1058c8087ef29846528a70841717dc105409d94ee027405082d68417082c57f840112890f565998b39076a2cd2086c5b51912020408643cf8a2208642808bf8871705bc0c582070d310e0e2fc865d190108d611a825c83330c7418d809f0331082e2fb8aff08121c9c105432181fe1d7412e41958a9a065439642a385a218ba04dc09b0545014e029832084af195c12b40218afe008212bc2d104ad0dd60098c6081df03bc120434f8a8a0d3a1b8c759079e1d4a1b6c5850b16163c21f40c98192088a1b4ca2f0152276a03dc07b07fd015e1fa861f00ad028e00e80a3018d0d5e2b083ec80570a0c386802a836f06dc191433585e21f9c12a86fe865b13ac279841684a3109c2c08176848b09143b8423f95fe167416a86c5087a08fa125c4e507ee137a122c24b0df2091437b424b84a2092c3ea432381f60c8c030877706621a52194c50b19910c8e3bb832f0ef10b3e0638224858f195c18d42c587a20f5429c40ed882203b215ec2bd05b5022e08d808a82071ccc3ff87e70206201a15ec48d03050a462b2855f0a490a062538b6a84e3163c2c18532849f1cf41784249844a12841b840c7818e09220d8c2810d9e06c2123c0df0922110a0d5c12b0e45032606480c70e7608820d0c7bb04ca017a070c1f50bf6) (ReplayFast.packedGroup 6 0x56e01c8744829f00e4170414d807214a2043c039010d052e01c8182829300e41f6414780720ef20a0c039028104ee01c813a82731ad419886b6824f0a9c1e683d1105e0f64415411f86f6304a051c0390492008c05140998132084208ec05f05be06aa08cc7a10f4a0f5c1e48723117a1e8a08ac42f02da132464a84170abe15940a3410d833e007c33140f1983614fc18e40278bf203c401340e983ce11b2072c4a70ed502fe01f8838817301b44ee40b1838206ec34081ee815700e4104843e8087176c31b84e88073238c45f8039034a248201cc0390a32045201cc91711c6248421b88bf084202fc452810d120602c44958cad11fe00d415985d70b66112c2ea85e1017200e40be8149027231542978857037602ac44380430e9e19c43c5869d02d20572058c8bf017e229401a88e3085624840d282b30bb618dc072891318de23fc25e80b101d21382058c0bf114a02c4074c36b123902c628c80bf114a238c45f8921034a00d415985d5016203944898c6f11fe16240b584bd0172245c01c836f0bb618dc2ef843708560434481816705560ab437282b518b21554144825f01d21a1426c85d302fe071447a40e591c622fc49081a5017e229401a82b30bba17242ea861509760d94161837717b60f4c48e40bf917e0a1c16280e5021a240c48b803911c605f4155825f037602fc14140e58fea23fc01c8519184e24ac13880e506fa33d44938559123904560868c5f1205043649082a90556045447f8c650219045601c8115184e0436121810c822b238c11582430072160c2c7811508e60464649892a822b229447181a90486045208cc03918aa245a08ac17d055606fc36d8856821b0454495403991c600e40be84c1023100e6086824311c6248448382ab117e00e40d28887058a181c2ee85cb04ba245c297892b06ce0612086c1e1021a001c25188e3124210dc483841f055622fc0d285b10bae16cc62e844a821b249c483888703c2248420f88e305520ab445f81fd03fe06942d88c890bb22444321810c8233248448382ed10ad04566298c92821b12ac626842481eb0db407a4107823a046452d410589c6090207cc16f099d03de23f830e801f018400740e786f61352072c42b07e1033e2178290818313bc2b6409b80c207fc00781f880e30c140f540298c4e0a14172400f801e00a41278071018233dc056800f0052033c20d801f036a00840fa809a819f007c230816f0ad21d4406789f3177e09742888c868183003c21886fc80e302b400f806300ca121c0fb800f005211840b788b9177e01c42888c8707e618b432e80c1000e14044c585f919120a3a060c2cb0aa220e41c34071977e121c007802908c201c42608501060a09741ed812680e3007c608804f08a2025c0608591190201c2060c16f08a61124103867b09ca0d34072407f87260272007c07f001e122406081d30fbe1142060c07f001e00a4242846b02de02b427f848909b6018c0328bbf11720254156846101ee030435983490716142c10e84d1069503062a382ad093e114c370819707d1003e03f80c10052003c0fb81c901ce0c1418f845081cf07841ce819504d1003e67b8431001e2da41748b46819f114426e87ea801f33dc218807f0182003c5e48450801f02544ee81eb003e018c3598505051613740e8800f057d01fe082807f019e33da03fc46b015a047c2608c11177e22e40fb80c10052118403f82dd05d620e40ef82770b0a1b0411d810680ff0414056811f098205f40318c11177e07dc060846100fe121c073818f04720fcc3e98c890229039e178870301f21b3439580e70e6901fe014811f015a13043a582010d8222e40fb816f090e049c1828c8900fe043413b814f0882073c038842c823f001c182811f0b0e049e3148450823f0c3c0038105015a11ac66e80c103ee0a0c45c830502de04540ad8471095e114208ac195057904162448104820f32041a4410588c2319c0ed8c150036151c0568105075e041c08a856913e62a4c27a4115820e02b4242846103b630c460a8023003605bc1c184c11782105c0c78222820f04140568485075e11840ed8c31036a041c04dc46103b630c40da8023002614fc60a816f04ba0f3c04d8450820f27cc2de4105890a11840ed801300361f3c29f8451177e119c55240f9823e0e945218119150103de1b68507075d0306060848901ee2ffc60a40f781f20254060848918ce05840148461020a158c3b38297022a03dc1d7871f0426007c12c820081f3030404a848918ce058423080f9020a0a5c083825b048a2e5426d812700260dd41be837304990416060848902c211845fd40f9812a1224633816108c205bc4de8bfb09320194031811517a603e41a98397074e1b8412e820709810306230814b018207dc3b3809511da02541568bd3038e05840b7814d03a60a72060c14b02c211845fd8095055a05840b788ed0396007c27f80c10209052e230814b0aa207dc23280cf8a7e10c41844029885e033c01484c50242161c220832d80e21142067c42f019e33dc056801f00c614041828c550c462efc147834307de0e82014c0ad00520c1462a862301d60a3e4fb8450805305f4471842f019e00a4090843b088220341f68826805300a4056801f02fa238c21780cf19ee01940b784c709860a3c0e481cb040e0cec2d6852b01ea)) (q (ReplayFast.packedGroup 6 0xebc0af8483048602fc2cc80c101e611bc03080d517ba005c1d78243017e025404781e1033e128c02e880900ce164c01e844d082203fc0918363011902c6241808e812b17e404a408f80ba005c058808f053a09fc59f8c931675023e06080bf048612b447281b9031e05f400b80610d220f9c237821f011e042423a833501be0864475827b04fa070c29f8203086a179c2f982b106561f8a060c0170e0502c612180170e06031c05f805d03720304256815b0afa03fc05840c7802e02fc12180610cd201742c5870309f203cc063865101b5031e12180170e06123c05f858b037212b4058c115039d005e05f824300c219a42d580c1002e104420286c3099213140588b0f0b56090c0a3401780c219a412180168183090c05f8061037232640e040bf803e090c19140b18d7a0bda055c5a101f9028e1ae87c28133171453a409580c21282046c55d11d22e5a044c0610cd21062034c06906a1021e09e813502860aec04340578ab2015a03dcb430b9e2ad201ac03500f501e603c84f680f7167c2ee85c90baa1854161815507a62f6a02fc06900ba01ec279842f00de022402f809b030501ee034807b00be026c113407d97860ffa03dc07b026601a42af800f04f233bc04d83a880f701a4264807b0abe003c03e827919de003c24483a880fb003c09f816111ee043c00f407b8622132403e806900be01ea03ec50b012a032203dc0690992026403e88f304ba031c03d85a70a4e07fc055407d813208c403d823300ba02fc034809b0e4601f405585a70119026603481fb044d023603484c909f60dec21c4069811a13b42b3856101320b9c058856b00d207b4034856b011a13b42b3856101320b9c058805d0182028a058c4c904ca32dc01180f8814707f4068847a81330234276805d0ac215ac06080690992159c31e88f318ca088c09683eb052a099400a801d02d22f540f680d10a450236034808d04ba31fa046c08d03ce08dc11981d2811b0234034878c811b0234264856b02e21c2c32b831708660c1a046c51703ce01a4317865d0c5a1324065808d06aa2ee44e784fb08661eca046c0690cba18b414a84c90ace1584317814b0a2e079c0b8856b03b6117413384f30cfe195c478823f01620982034c069011a3154056408d8ad60c42034c56b0622028c264808d044201a40f382370866159c2b081710a4a05ac04c80cf09c60bfc16340cf837a068c03540a389920234110806903ce08dc21985670ac205c4292809900ba028c0e6829a8147058c051406989920234112802301c601a204cc4c90866159c0b8868c811b0234264843302e219643a4408d852a09943dd841480d310cc0b8865708c60c3202ec069003e0c8c13081c700ba151c04c814e80bb01a414c801f00ba0c8c13085a7038a02340d481c70cd213b4277852704b6026409d8141019e1f7c15181d9069e054c08c40cf8cd2056435d4099811a07142b9408d80d206a400f805d064609840e381c50cd2056429381e70d121aea02ec1c500d20a640e381a900ba0a5c15784ad003e03ec04c8253019e023430787df03ad026633481670d12023202ec1c700d20abc00f81c5053206a404c825303e20172067cb2b01f62ca425680e4813301a400f81c7055e03ec27381c50b4e06a433484ed0d1a01aa034c1c7029215ac5e28069019e162c10781a9038e05242b5812b019e026414c8120828f06e40e0804f06e10486261858b085e157c2b28121028e13ec64681b905ce0dc20a3c19f06b213bc1c081a0824319a429381ca819f071c04c8299019e131c27384eb07620462067c299038e05242af85650276051c2b5812b00d21afc6778bc7013210bc0d48669082e10ec0dc81bb187e0974297837909de0462034c1c7029215ac095842f0abe159414c81a90cd201a204cc1c7029210bc2b5855f0aca0a640d486690256078c034c4610132132431e8121019e10ec0348c8b187902660a48461038e15ac2af8565053206a433482050706077404c813b0cfe0dd204cc461085e162c2618099024105260c5814902e6071c27781f916ca017c38183af0a2e079a006c00d0cbd04c60068130840f00342bc41f996ca017c2ca83af0eaa079e2b385610275062e0c581730e910686319844482930a640a484a883170a640d484148293062c0b981c70352052409585670ac204ec5ee81e682931eec0d081730532071c0ee8543184605245b241a1834208120c5c18b191a071c0d48c2706fe20243d9411982322d820c5c1a9191a062a0f3c1c10376053c11a4173838e05cc613831083b71a8c3164173835219a40e381730d120a640ed81f9178607040f38bdd102107e60b981db092e127c14c81bb03ce27cc09541e7838e13240d486bf01aa08920edc173093e0a641028be30f7612a20e9c4c1036d05ce351829903520c342568b950f7605ca0e7c6bd0479071e0e3848117be1d220e5c47904b9071e0d48332838b06a4240833280bb01744ec41bf89021aea057c0af0357025c22841a997da11420d2c57b0b52229a09cc28d0271065e3a1820a831720240e041858c4a0f7a039c0730805060e0688a748133062c04c417f95862b141da8ac682df0eac0dc4039807217320b6c039045901ee01c807a82d700e41db4169807209ba03ec03900f9031e01c80c682cf00e41ab416180720b3a0aec0390dc1) (ReplayFast.packedGroup 6 0x7601a802b05c62e7a00dca7d17562eb40818ba6802b2b3c1718adc802710c4165835919ba035418282c9001e029400986491605004e5328adb15b200bc08d80bb00dd0036182801500362eec014800d13d610ac0bc85dd002600744e981e5008900765dd842b02f217742e085d50c0a007402381e513ae046c1b5826b109a275426f89d0803b26d44d481b308b20c4c64f801d1365011e25585410152046c4d5404593fe26c41b5808a8027006c014801513d610ac182801303c207dc38484ab13c1004e00d8029002a00344f583050026007403589e700e626aa009c461001e0c1421a8332801b27ac00d800d13560dac4f3400d80362eec014842b02f217543028015060a004c0358075001a26d44d989af076a03e2006c075057210ac0bc85dd0b9217543028165000e02dc03989ed10ea27e4500831501762f6c02180e3042a16bc02281170a36147422a8047001901ce13589e280d727fc4d8803513f9004e00d8029002a0c141b789e1000e277c03a8339177610ac0bc85db0c6e17742e485d50c0a004c4f68875136a02dc18a821505ea0ff422a8457077213842f8851b0a3a081a009c9ab00ea2eec21581790bba18ac2e085c90baa181408d866501ba213400986ab0766330a009c1e100260c5407887ee8053006c00a83051382269c4e489c504d6270c1b789c5134e0dac00380290b8e06f43ba401b88621c6200ac4310e32268400d836f19e626944ca800713322eec4d0801b06de264c1b58015134610ac0bc85db0c6e237425a8c0305c60e444ce4053800e0702015cbad152200d45d2401b9326267c4d280351329004e4cb89d103ca26ea003c089000e01cc02e802b002601ac472801b08fa01840298821012a312c03e8082812b001c0308073011201740158053104201ac472801b00fa04aa044c309002700ac1828013000e01ac472801b00e60174030884701120cdc0f18bdd00fb01f44534089800e01cc182806b11ca042c1e189690df901ae00380d9058218c4044800700d6018418481bb00a62082044c00700d6239402980948037001c01580890d8e01ac030801b092203641e58c8a8037022401586c700d6001c472801b08ea14fc21a806101be0b640608821191602540ce830302bd0306003802b08ea022429f84350d8e006c16c81ea8113001c0358b0f0112188431a4089800e01ac58784950056022431083e28113001c039805300d62c3c23e806104ba111c1e281871012050c0ea812480ef0c142fb8461086900ae24180068027001c24980d900d6004c145825c8027001c030805300262024011849301b201ac472807300ba097401583af025602e439080de8057001c030801300a6208437e402388c214fc3e782ba8027001c035849309620364472807300ba303c01180130d8e09740dd88e5048608bc0d282750055008e003806b0376124c25880d911ca014c039805d00c2022401186c704ba08bc30e81a504fe078c1b4869e80a7001c0358077037606440c4818d0182124c02940c1800e01841d14077818201dc003825d0b5610a203bc00700d606d4241847500e611f4060805100c219a402e82590a2217bc1238219151a033c13f83af00ed03060038061060a03041d14073800e120c0394095961e16ac12c837080e7001c24080730542064c0f4407380e6032c391800700c2090c0c982a106d2025435240cb80e6001c23a830500d623940dd80cb08822bfc06f8493063e10d4029872103c5032e003830500c2165c1d14091832a008200ec36f07220072003c333001e01ac06580f7000e0c1404880ad00ca2f540da8063177e02bc22881370c520b342bf80d105f5032e065822681a3162c120817109fe086c32b40cb9172003c056845117d206a403581e30542033c0f784850ac605c427f854b042e195c065825c817310340c780da80d701ac23583a280d701ac160826080d711ac35d806b01a20c1423580b881f30c5417a40f381760ed40168184803b0b5416b840d003903a650f8a5b1422293c0d78042806b0d7401a408989260222073c42701d1036e20780da81cb162c07340838b6a020a071c4bf0549036e200825681ab0df42664011802200ec177406f896601ba068c1990219033e14e805d053500fe2468036807700fc01d89dc8197169c349813a8133098c04c407383260a84010406f814a01cc042402180de00841be8b3680db05bc0364021804202fa025c42707f100860658021060a00f4025809b00cd0136025804d00ce18a44fb84fd0a1e1022065c02109061422010c0210a1200840378b3706de0c1401e806111ca0efc1ea86b880432cdc62a84310196124c01040cb860a18a4164831a8193116c27e406f807a032c0378c4914de33cc2ba8b3f01922ce2065c03d19e62cf2064c55906d61fea037c06f003e04a401e886e8087010c2cf40c7888606c2060c04b104102fe0ff811c804b0b24028803d0046009405f80c1059202fc18640c1801e0f9205fc30108a1012602488ce817b290c5208a45006a285a058c28116d102360468b7e803b0074601408d950602345c340958d521a82047c5eb017902365c180351595013e3e98238802f02c412180bf038202340478017017e090c03080d50372013c0ff880900ce0a4c381803d07820f845498391076214ec1c4408d848602fc04a808f002e))) (q (q (ReplayFast.packedGroup 6 0x1ec28f82e900762ac200dc0210036074401080230036018426081eb003a0b6c18840238dfa006e01e811f08a2025c2198623184e3124010801f0a4222e45df84c100c6006c18082ff09fe03d41ad85f90995008600b8007003e06d40fe841311722efc0108c270c46114418685e30fd611a41af80cd09fd00860038310802f005c003802308a2008445c8bbf00720a8405f40218042005c1bf8c270df9008e01180170042009429786fc804b005c011802100be007c0da825d07ba0ebc37e4023802e0174010805f003e01940da824300b63124613811f0c460d64277815104ba08a45b18b1703022d6404782e3071e0bc2010c0af002e001c01087bb044d008600b801f036a11443f58137004230a401280f08043008400b80070616009c0d58061002e001c3dd87a71172007c031806517ee114418080c303de2ef413980c68043005c003801f033e00840118027802e001c185801f036a14fc3f58450804700cc0d38179004618ec0498a728047008c1748b4a8047176432184a705d2039c580402195760ba4558401788a2007c00b80610a4200842c5857f04021a2424b849b08e6044c011402188a20cb401084c10c520c0400b849d003e01940308441007e009c624802381da0c42010c4510c520c0400b832d093a025c1cf8bf7003e01940cf8061014a00dc2608027024e28dc5b48b6d157210740808b07001e02c40f987a6802f00840e880170043018400e40179652007c0cf8061164a315400183b106b20df41b7808d094e1e9c2ff800f0b2900362568017001a01c42cb401788fa01842418021000e0f9c66485a30e7a06fc00b8b3700d2003402181ea804300340f5800d060a165c0018061000e070407d8326802f0084281400d801a001c00b801f15fe06da00bc00d000e13c2006c017000e124c011800d088217e400180d901be01142648a930e060742022c0170046018400688e502da000c2e3805110120e22001c01f033e016c001400d801a008e0298007004624bc0db4023802e001c03f809d0fd60e54168819b047a30243ef821901bd005e0308007002e0f1a010c139108d005e00b85f90041005e0038045047e120c1458023002e018433480b90cba2a4c21184d3008e105c22f82bb027e153c1124047800e124c25885a90516008c4728319085e0c8461683e0808b001c24180610042110402c85f915fe320419480a100ee0aec3d98669000e20241c287031741005e00b80070915005e01085f9002e03ac18286fc802f0e6c220804515fe124c1cc815d000e005c1504045800e11fc0228477009d011600381b903ee082a021c30508ea018400384310746124c2cb831f05760b4c0438055013e08e410682c9037a0f1a020c431000e02b401e8509003e14840264017802e2c9201dc42b0085000e62a8002806b01840178c890d2d00be132825d020a0cb2016c0611036018442282550e2900ae01d80c28053041412e4021800e06e200ec8f9065e0cd200dc0970191005600381fc80270a7c048400d800e1302001c3050862001c00680d5059633741ac8013000601d400a8031003a10ac0108a6d02f21754302861500522a5454e84bb076a0cf417a838d062a006c5474029885605e42eb85b30bb618dc2ea8605005100860068015003a03542188cdd05960d64009800300ea0ae401e80070b3e17542ee85db0bae18142e485c10c6e16cc010802b0cca0294036402b88562ec45be802991ba147c1fe83fb08960c9410a40218b3e176c31b85d50062059400384bb006a02ec2d7804100ce02940078649161a2374588401d81aa10c466e82cb06b2004c1828003002a102c06a8a7d006201d421882cb06b23374003801d17662e045da811b0c2617542ee86050b8218ac662401d81aa29f403a843105960d64003801d176e2e1430985d50c0a185417c83fd06ed007606a826b14f9005600980d5086233741658359000600545758a7d04d62b8a00ac075060a10c4165835919ba035400a8a6914ce29ac25d83b5003a18342db833d071a006c1718a62803b0354534843119ba299c1da82f518ea0c5452f8a63001e0b2200ac30508620b2c1ac8cdd000e00545748ac715be147c20e84bb017613a4326861505c60cfc56a838d00370d0c1644015805e01d421882cb06b23374182800702360054562817f01e602ec0aa802d0c2e16ec305808506560bd200ac11b005e01d421882cb06b2337413588d115c2147c00a86110c1a18242a985c30c6e16cc05b80d701a6021446e824b016a055c05384b70972155c15b8131094a081a00ac43119ba0c141658ae1007a0b8c56884d7059201840078aa903660c4c4114003800e000c5108a17140a191450f8a231436107427484bb00f1000e003800314b629f45228a5314ba0ed405d84210c260ad42ea81070c0a18540108c7519e228ac58c800f08c207dc1328bdd03b9000e003842b002a284c5368a11141a147c25d83b50146193432986150bbe0d0400182b2802b10ac00380bd002a296428f80e8802b167c2eb85b30bb618dc2ea8605086200d4528851f11ba092c2aa855b056e0084251832508ca06cc51340138862337406a8305002629345258a19149200d4505401388620b2c1ac8cdd01aa0c140038013002a006c00e8a8b05c62a4200ec42b0b3e176c31b801d17462dec5d4851f09d1) (ReplayFast.packedGroup 4 0x145aa40098036007c00b8003000e069c0da8243033e078402d8061014a002451d8af716d604bc0bb84370236175c2d9844b0fd202ac3804009803e005c0cf81e100ae007c00b8003000e104c00a808109fe02cc23481b50136067c5df81e1014a2bcc51b82e30062233c024804b16a200162ea8005001614644e7802f0031000e00f819f0036005c0f0800f000600245958b29145a2ab459684a7006209445934009801e0024001c01f182201841828003008233ca004c4c1003e067c00d801703c202940d380111576285455f8abd0a3e129c00e863f0c8e190430a85c10b660024225878307f617e455b838d07222ad419f835d15710076253866d1571004600d81a7002e026c13e801f033e07840528011003a28f45b9812f119e129c2ec804b05e6190c28c844f07ea0514016401d8022006c0d3800f003e067c00b81e1014a147c0ba85db0bb2175c31b86430b66007451d812f16d6046c0518a7b018a2d7200ec4a718b5004600d81a7001e007c0cf801703c202945b78b71147204bc5f085db0bb218dc3218b6914f215641dd80c507fa1f145ad400f8982005c00f819f003607840e886fd03d62bfc2e38bed0022003c00e82e915762d6c1b08b70803b2d245588b4d14622d2c28f84a7009500460f081970022192c21e8a7307ee)) (q (ReplayFast.packedGroup 3 0x104c0da8c111172162c077825d08a20f6c17e80e5024d002600d801f002e000c00a81b5000e077c0048012800b006c00f8017000600540da80070136001407081de801317ec0fa40058006005c04d801f00c6001c20983450162018414a8293022205ea000c01b003e005c00180150102001c0d381b5033e018c5df81e1014a001455d8aa1142a2afc55e8437003a191c32085c10b66000422581ad0f0614640158028800b000c003801f033e006c00b81e1000a2dbc5b88a390b1a2da2002c01f002e000c00384130036005404084ff016611a40da809b033e2efc0f080a500122be451e8b7305c600c446780490096) (ReplayFast.packedGroup 2 0x68333015a000c00383110002000c003830c8003005c0018015000e11a40408001016200140018be7003e005c003801b002a020423481b501362efc0f0800903920d1c136800b006a14640a680988017005c00180070036007c00a8469010200241a3809b052a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16719 : (runProg 6 (evenMask 217) (s16719,get4 s16719 0) p16719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6209 := (m.poolC false [17, 40] [30] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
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
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h40 h44 h70 h76 h82 h88 h90 h96 h100 h102 h110 h112 h116
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u104 := (R u40 Z2030 40)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s16719 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5579 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1129,(R Z6870 u110 110),Z1129,Z1129⟩,(R u113 Z2525 113),Z3639⟩,⟨⟨(R u65 Z239 65),(R Z6031 u70 70),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1503,(R Z7114 u110 110),Z1503,Z1503⟩,(R u102 Z2793 102),(R (R Z4418 u26 26) u90 90)⟩,⟨⟨(R Z591 u44 44),(R (R Z6352 u24 24) u88 88),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u102 Z1901 102),(R (R Z7401 u24 24) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u63 Z3024 63),(R (R (R Z4976 u26 26) u76 76) u90 90)⟩,⟨⟨Z935,Z6667,Z935,Z935⟩,⟨Z2182,Z7677,Z2182,Z2182⟩,(R u127 Z3251 127),Z5245⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5832 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1283 u90 90),(R (R (R Z6914 u70 70) u82 82) u116 116),(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u49 Z2545 49),Z3735⟩,⟨⟨(R u79 Z346 79),(R Z6100 u70 70),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R (R Z7174 u24 24) u82 82) u88 88),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,Z2855,(R Z4788 u96 96)⟩,⟨⟨Z703,(R (R (R Z6390 u24 24) u88 88) u116 116),Z703,Z703⟩,⟨(R Z2028 u104 104),(R (R Z7504 u24 24) u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R Z3094 u44 44),Z5072⟩,⟨⟨Z972,(R (R Z6727 u70 70) u110 110),Z972,Z972⟩,⟨Z2238,(R (R Z7788 u44 44) u116 116),Z2238,Z2238⟩,(R u63 Z3271 63),(R (R Z5333 u26 26) u90 90)⟩⟩,⟨⟨⟨Z88,(R Z5865 u112 112),Z88,Z88⟩,⟨Z1393,(R Z6976 u70 70),Z1393,Z1393⟩,(R u113 Z2636 113),Z3811⟩,⟨⟨(R u65 Z437 65),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7224 u82 82) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2932 49),Z4882⟩,⟨⟨(R u79 Z750 79),(R Z6476 u44 44),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2108,(R (R Z7522 u24 24) u88 88),Z2108,Z2108⟩,(R u127 Z3151 127),Z5137⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z6756 u82 82),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,(R Z2343 u110 110),Z3378,Z5396⟩⟩,⟨⟨⟨(R u36 Z161 36),Z5991,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z7039 u24 24) u82 82) u88 88),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,(R u113 Z2733 113),Z3874⟩,⟨⟨(R Z507 u76 76),(R Z6232 u82 82),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u36 Z1821 36),(R (R Z7280 u82 82) u116 116),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R Z2989 u26 26),(R Z4932 u76 76)⟩,⟨⟨(R u79 Z786 79),Z6580,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2144,(R (R (R (R Z7557 u24 24) u44 44) u88 88) u110 110),Z2144,Z2144⟩,Z3210,(R Z5197 u96 96)⟩,⟨⟨Z1076,(R (R Z6798 u24 24) u88 88),Z1076,Z1076⟩,(R Z2372 u38 38),Z3498,(R (R Z5531 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5584 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1171,(R Z6889 u70 70),Z1171,Z1171⟩,(R u113 Z2529 113),Z3663⟩,⟨⟨(R Z271 u38 38),(R (R (R Z6048 u24 24) u70 70) u88 88),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1510,(R Z7134 u116 116),Z1510,Z1510⟩,(R u102 Z2799 102),(R Z4658 u112 112)⟩,⟨⟨(R u79 Z647 79),(R (R Z6363 u24 24) u88 88),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110),(R (R (R Z7408 u24 24) u88 88) u116 116),(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110)⟩,(R u127 Z3049 127),(R Z4989 u76 76)⟩,⟨⟨Z949,(R Z6683 u44 44),Z949,Z949⟩,⟨(R Z2187 u110 110),(R Z7692 u44 44),(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u127 Z3255 127),(R (R Z5264 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5839 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1341,(R (R Z6941 u44 44) u70 70),Z1341,Z1341⟩,(R u49 Z2549 49),Z3746⟩,⟨⟨(R u40 Z366 40),Z6136,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7196 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R (R Z2906 u104 104) u116 116),Z4798⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R (R Z6395 u24 24) u88 88),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u40 Z2038 40),(R (R (R Z7509 u24 24) u88 88) u116 116),(R u40 Z2038 40),(R u40 Z2038 40)⟩,Z3107,Z5085⟩,⟨⟨Z979,Z6733,Z979,Z979⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R Z7812 u110 110) u116 116),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,(R u127 Z3292 127),(R (R Z5338 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5955 u70 70),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1401,(R Z7010 u70 70),Z1401,Z1401⟩,(R u36 Z2667 36),Z3817⟩,⟨⟨(R u65 Z449 65),(R Z6199 u82 82),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u102 Z1757 102),(R (R Z7235 u82 82) u116 116),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u113 Z2947 113),(R Z4900 u112 112)⟩,⟨⟨(R u79 Z754 79),Z6540,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2113,(R (R (R Z7528 u24 24) u88 88) u116 116),Z2113,Z2113⟩,(R u127 Z3162 127),Z5173⟩,⟨⟨Z1051,(R Z6763 u82 82),Z1051,Z1051⟩,Z2349,Z3418,(R Z5413 u112 112)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5999,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1480,(R (R Z7049 u82 82) u110 110),Z1480,Z1480⟩,(R u113 Z2745 113),(R (R Z3994 u26 26) u90 90)⟩,⟨⟨(R u15 Z518 15),Z6256,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u40 (R u36 Z1830 36) 40),(R (R (R Z7287 u82 82) u110 110) u116 116),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,Z2994,(R Z4939 u76 76)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6596,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2154,(R (R (R (R Z7561 u24 24) u88 88) u110 110) u116 116),Z2154,Z2154⟩,Z3218,(R Z5204 u112 112)⟩,⟨⟨Z1084,(R (R (R Z6803 u24 24) u88 88) u116 116),Z1084,Z1084⟩,(R u63 (R u15 Z2420 15) 63),Z3553,(R (R (R Z5539 u26 26) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5659 u96 96) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1180 u88 88),(R (R Z6897 u70 70) u110 110),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u113 Z2534 113),Z3670⟩,⟨⟨(R u79 Z328 79),(R Z6071 u70 70),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1520,(R Z7149 u116 116),Z1520,Z1520⟩,(R u127 Z2837 127),(R (R (R Z4737 u26 26) u76 76) u90 90)⟩,⟨⟨(R u79 Z660 79),(R (R Z6370 u24 24) u88 88),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110),(R (R Z7483 u110 110) u116 116),(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110)⟩,(R u127 Z3057 127),(R Z5049 u76 76)⟩,⟨⟨Z953,(R Z6695 u110 110),Z953,Z953⟩,⟨Z2217,(R Z7726 u44 44),Z2217,Z2217⟩,(R u127 Z3260 127),Z5289⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5847 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1370,(R (R (R Z6949 u24 24) u70 70) u88 88),Z1370,Z1370⟩,(R u113 Z2573 113),Z3760⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),(R Z6152 u44 44),(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨(R Z1630 u24 24),(R (R (R Z7205 u24 24) u82 82) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R Z4823 u26 26) u90 90)⟩,⟨⟨(R u15 Z741 15),Z6416,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u40 (R u36 Z2048 36) 40),(R (R Z7513 u24 24) u88 88),(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,Z3116,(R (R Z5107 u26 26) u90 90)⟩,⟨⟨Z986,Z6740,Z986,Z986⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R Z7837 u110 110) u116 116),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,Z3318,Z5350⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5964 u82 82),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1411,(R (R Z7024 u70 70) u116 116),Z1411,Z1411⟩,(R u49 Z2706 49),Z3848⟩,⟨⟨Z472,(R Z6209 u82 82),Z472,Z472⟩,⟨Z1808,(R Z7259 u82 82),Z1808,Z1808⟩,(R u113 Z2956 113),(R Z4916 u76 76)⟩,⟨⟨(R u15 Z759 15),(R Z6552 u44 44),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2131,(R (R (R Z7535 u24 24) u88 88) u110 110),Z2131,Z2131⟩,(R u127 Z3166 127),Z5177⟩,⟨⟨Z1058,Z6780,Z1058,Z1058⟩,Z2355,Z3437,(R Z5462 u96 96)⟩⟩,⟨⟨⟨Z194,(R Z6011 u44 44),Z194,Z194⟩,⟨Z1491,(R (R Z7085 u24 24) u88 88),Z1491,Z1491⟩,(R Z2778 u38 38),Z4247⟩,⟨⟨(R u79 Z551 79),(R Z6284 u116 116),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1871,(R (R (R Z7315 u24 24) u44 44) u88 88),Z1871,Z1871⟩,Z3005,(R Z4950 u76 76)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6611 u44 44),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2165,(R (R (R Z7565 u24 24) u88 88) u116 116),Z2165,Z2165⟩,(R Z3226 u110 110),(R (R Z5222 u26 26) u90 90)⟩,⟨⟨Z1094,(R Z6835 u110 110),Z1094,Z1094⟩,(R u127 (R u79 Z2447 79) 127),Z3613,(R (R (R Z5562 u26 26) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5735 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1274,(R (R Z6909 u70 70) u82 82),Z1274,Z1274⟩,Z2541,Z3703⟩,⟨⟨(R u79 Z340 79),(R (R Z6084 u44 44) u70 70),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1546,(R (R Z7164 u44 44) u116 116),Z1546,Z1546⟩,(R u127 Z2847 127),(R Z4780 u112 112)⟩,⟨⟨Z688,(R (R (R Z6383 u24 24) u44 44) u88 88),Z688,Z688⟩,⟨Z2022,(R (R Z7500 u24 24) u88 88),Z2022,Z2022⟩,Z3071,(R (R Z5053 u76 76) u112 112)⟩,⟨⟨Z966,(R Z6719 u70 70),Z966,Z966⟩,⟨Z2229,(R Z7762 u44 44),Z2229,Z2229⟩,(R u63 Z3267 63),(R Z5307 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5852,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1388,(R (R (R (R Z6956 u24 24) u70 70) u88 88) u116 116),Z1388,Z1388⟩,(R u113 Z2632 113),Z3773⟩,⟨⟨(R u1 Z414 1),Z6164,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2917 49),Z4878⟩,⟨⟨(R u79 Z745 79),Z6448,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2083,(R (R (R Z7518 u24 24) u88 88) u110 110),Z2083,Z2083⟩,(R Z3122 u116 116),(R (R Z5114 u26 26) u90 90)⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z6750 u24 24) u82 82) u88 88),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,Z2318,Z3326,(R (R Z5369 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5979,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1429,(R (R (R Z7031 u70 70) u110 110) u116 116),Z1429,Z1429⟩,(R u49 Z2719 49),Z3860⟩,⟨⟨(R Z485 u26 26),(R (R Z6216 u44 44) u82 82),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1814 u100 100),(R Z7266 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2977,(R (R (R Z4923 u26 26) u76 76) u90 90)⟩,⟨⟨(R u15 Z764 15),Z6568,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2136,(R (R (R Z7552 u24 24) u44 44) u88 88),Z2136,Z2136⟩,Z3194,(R Z5189 u112 112)⟩,⟨⟨Z1071,(R (R Z6794 u24 24) u88 88),Z1071,Z1071⟩,Z2364,Z3491,(R (R Z5518 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6019 u116 116),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1497,(R (R (R Z7092 u24 24) u88 88) u116 116),Z1497,Z1497⟩,(R u102 Z2787 102),(R (R (R Z4378 u26 26) u90 90) u96 96)⟩,⟨⟨(R Z562 u76 76),Z6312,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1896 u38 38),(R (R Z7319 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R Z3014 u90 90),(R (R (R (R Z4968 u26 26) u76 76) u90 90) u96 96)⟩,⟨⟨(R Z888 u26 26),(R Z6655 u44 44),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2172,Z7643,Z2172,Z2172⟩,(R u63 Z3247 63),(R (R Z5232 u26 26) u90 90)⟩,⟨⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z6852 u110 110),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,(R u49 Z2514 49),Z3618,(R (R Z5569 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5581 u26 26) u90 90) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1150 u24 24),(R (R Z6875 u44 44) u116 116),(R Z1150 u24 24),(R Z1150 u24 24)⟩,(R u113 Z2526 113),Z3641⟩,⟨⟨(R Z244 u70 70),(R (R Z6036 u70 70) u82 82),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1504,Z7116,Z1504,Z1504⟩,(R u102 Z2795 102),(R Z4470 u96 96)⟩,⟨⟨(R u15 Z622 15),(R (R Z6354 u24 24) u88 88),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1923,(R (R Z7403 u24 24) u88 88),Z1923,Z1923⟩,(R u63 Z3025 63),(R (R (R Z4977 u26 26) u76 76) u90 90)⟩,⟨⟨Z940,(R (R Z6675 u44 44) u110 110),Z940,Z940⟩,⟨(R Z2183 u110 110),(R Z7683 u110 110),(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u127 Z3252 127),(R Z5247 u96 96)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5833 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1285 u90 90),(R (R Z6916 u70 70) u82 82),(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u49 Z2546 49),Z3739⟩,⟨⟨Z349,(R Z6104 u82 82),Z349,Z349⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7176 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2859,Z4791⟩,⟨⟨Z709,(R (R (R Z6391 u24 24) u88 88) u116 116),Z709,Z709⟩,⟨(R u40 (R u36 Z2035 36) 40),(R (R Z7506 u24 24) u88 88),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,(R Z3096 u44 44),(R (R Z5074 u26 26) u90 90)⟩,⟨⟨Z973,(R (R Z6728 u70 70) u116 116),Z973,Z973⟩,⟨Z2240,(R Z7804 u110 110),Z2240,Z2240⟩,(R u63 Z3273 63),(R (R Z5335 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5867,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1394,(R (R Z6978 u70 70) u110 110),Z1394,Z1394⟩,(R Z2645 u116 116),Z3813⟩,⟨⟨(R u65 Z440 65),(R Z6184 u82 82),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7230 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2940 113),(R Z4894 u112 112)⟩,⟨⟨(R u79 Z751 79),Z6535,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2109,(R (R Z7525 u24 24) u88 88),Z2109,Z2109⟩,(R u127 Z3152 127),(R (R Z5144 u96 96) u112 112)⟩,⟨⟨Z1023,(R Z6758 u82 82),Z1023,Z1023⟩,(R Z2344 u110 110),Z3380,Z5405⟩⟩,⟨⟨⟨Z173,Z5992,Z173,Z173⟩,⟨Z1447,(R Z7044 u82 82),Z1447,Z1447⟩,(R u113 Z2738 113),Z3875⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z6238 u24 24) u88 88),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u40 (R u36 Z1824 36) 40),(R Z7282 u82 82),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,(R Z2990 u26 26),(R (R Z4933 u76 76) u112 112)⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z6584 u44 44),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z2145,(R (R (R (R Z7558 u24 24) u44 44) u88 88) u116 116),Z2145,Z2145⟩,Z3212,Z5200⟩,⟨⟨Z1081,(R (R Z6800 u24 24) u88 88),Z1081,Z1081⟩,Z2401,Z3517,(R (R (R Z5534 u26 26) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5585 u26 26) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1176 u88 88),(R Z6893 u70 70),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u113 Z2530 113),Z3665⟩,⟨⟨(R Z272 u38 38),(R Z6059 u70 70),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1514,Z7137,Z1514,Z1514⟩,Z2801,(R Z4694 u112 112)⟩,⟨⟨(R u79 Z648 79),(R (R Z6364 u24 24) u88 88),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R Z7409 u24 24) u88 88),(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,(R u127 Z3050 127),(R (R (R Z5008 u76 76) u96 96) u112 112)⟩,⟨⟨Z950,(R Z6684 u44 44),Z950,Z950⟩,⟨(R Z2188 u110 110),(R Z7700 u44 44),(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u127 Z3257 127),(R Z5266 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5843 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1343,(R Z6945 u70 70),Z1343,Z1343⟩,(R u49 Z2550 49),Z3747⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z6139,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7197 u44 44) u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R (R Z2907 u88 88) u116 116),(R (R (R Z4815 u26 26) u90 90) u96 96)⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R (R Z6398 u24 24) u88 88),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R u40 Z2039 40),(R (R Z7510 u24 24) u88 88),(R u40 Z2039 40),(R u40 Z2039 40)⟩,Z3109,(R (R Z5102 u26 26) u90 90)⟩,⟨⟨Z980,(R (R Z6734 u24 24) u88 88),Z980,Z980⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z7814 u110 110),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,(R u127 Z3295 127),(R (R Z5339 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5959,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1402,(R (R Z7012 u70 70) u110 110),Z1402,Z1402⟩,Z2669,Z3823⟩,⟨⟨(R u65 Z452 65),(R Z6200 u82 82),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1762 u100 100),(R Z7236 u82 82),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u113 Z2952 113),(R Z4905 u76 76)⟩,⟨⟨(R u79 Z755 79),Z6547,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2119,(R (R Z7529 u24 24) u88 88),Z2119,Z2119⟩,(R u127 Z3163 127),(R Z5174 u112 112)⟩,⟨⟨Z1052,(R (R Z6765 u24 24) u88 88),Z1052,Z1052⟩,Z2351,Z3420,(R Z5414 u112 112)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z6000,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1481,(R (R Z7050 u82 82) u116 116),Z1481,Z1481⟩,(R Z2774 u38 38),(R (R Z3996 u26 26) u90 90)⟩,⟨⟨(R u15 Z519 15),Z6264,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u40 (R u36 Z1831 36) 40),(R (R Z7289 u82 82) u110 110),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,Z2997,(R (R Z4941 u76 76) u96 96)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6600,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2155,(R (R (R Z7562 u24 24) u88 88) u110 110),Z2155,Z2155⟩,Z3221,Z5205⟩,⟨⟨Z1085,(R (R Z6805 u24 24) u88 88),Z1085,Z1085⟩,(R u63 (R u15 Z2421 15) 63),Z3560,(R (R (R Z5540 u26 26) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5660 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1259 u26 26),(R (R Z6898 u70 70) u116 116),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u113 Z2537 113),Z3692⟩,⟨⟨(R u79 Z331 79),(R Z6079 u70 70),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1534,(R Z7158 u44 44),Z1534,Z1534⟩,(R u127 Z2840 127),Z4768⟩,⟨⟨Z671,(R (R Z6378 u24 24) u88 88),Z671,Z671⟩,⟨Z1977,(R (R Z7489 u24 24) u88 88),Z1977,Z1977⟩,(R u127 Z3061 127),(R Z5050 u76 76)⟩,⟨⟨Z961,(R Z6713 u70 70),Z961,Z961⟩,⟨Z2223,(R Z7738 u116 116),Z2223,Z2223⟩,(R u127 Z3261 127),(R Z5294 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5848 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1371,(R (R (R Z6953 u24 24) u70 70) u88 88),Z1371,Z1371⟩,(R u113 Z2575 113),Z3762⟩,⟨⟨Z406,(R Z6155 u110 110),Z406,Z406⟩,⟨(R Z1631 u24 24),(R (R (R Z7206 u24 24) u82 82) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R Z4824 u26 26) u90 90)⟩,⟨⟨(R u79 Z742 79),Z6428,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 (R u36 Z2049 36) 40),(R (R Z7514 u24 24) u88 88),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,(R Z3118 u116 116),(R (R (R Z5111 u26 26) u90 90) u112 112)⟩,⟨⟨Z990,Z6742,Z990,Z990⟩,⟨Z2295,(R Z7839 u110 110),Z2295,Z2295⟩,Z3320,(R Z5359 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5968,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1412,(R Z7026 u70 70),Z1412,Z1412⟩,(R u49 Z2707 49),Z3849⟩,⟨⟨(R Z482 u26 26),(R Z6211 u82 82),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1810,(R (R Z7260 u44 44) u82 82),Z1810,Z1810⟩,(R u113 Z2958 113),(R (R Z4917 u76 76) u112 112)⟩,⟨⟨(R u15 Z761 15),(R Z6555 u110 110),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2133,(R (R (R Z7536 u24 24) u88 88) u116 116),Z2133,Z2133⟩,Z3175,(R Z5183 u112 112)⟩,⟨⟨Z1063,Z6785,Z1063,Z1063⟩,Z2358,Z3465,(R Z5463 u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6012 u44 44),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1494,(R (R Z7089 u24 24) u88 88),Z1494,Z1494⟩,(R Z2779 u38 38),(R (R Z4258 u26 26) u90 90)⟩,⟨⟨(R u79 Z555 79),Z6292,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1892 u38 38),(R (R (R Z7316 u24 24) u88 88) u110 110),(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z3008,(R Z4951 u76 76)⟩,⟨⟨(R Z885 u26 26),(R Z6612 u44 44),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2166,(R (R Z7566 u24 24) u88 88),Z2166,Z2166⟩,(R Z3227 u110 110),(R (R (R Z5224 u26 26) u90 90) u96 96)⟩,⟨⟨Z1095,Z6839,Z1095,Z1095⟩,(R Z2477 u44 44),Z3614,(R (R Z5563 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5747 u96 96) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1277,(R (R Z6911 u70 70) u82 82),Z1277,Z1277⟩,(R u49 Z2542 49),Z3704⟩,⟨⟨(R u79 Z341 79),(R (R Z6087 u70 70) u110 110),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z7166 u44 44),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,(R u127 Z2849 127),Z4781⟩,⟨⟨Z689,(R (R (R Z6384 u24 24) u44 44) u88 88),Z689,Z689⟩,⟨(R Z2024 u104 104),(R (R Z7501 u24 24) u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3075,Z5057⟩,⟨⟨Z967,(R Z6720 u70 70),Z967,Z967⟩,⟨Z2230,(R (R Z7763 u110 110) u116 116),Z2230,Z2230⟩,(R u63 Z3268 63),(R (R Z5328 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5853 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1389,(R (R (R Z6957 u24 24) u70 70) u88 88),Z1389,Z1389⟩,(R u113 Z2633 113),Z3774⟩,⟨⟨(R u1 Z415 1),(R Z6172 u82 82),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R (R Z7212 u24 24) u82 82) u88 88) u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2920 49),(R Z4879 u112 112)⟩,⟨⟨(R u79 Z746 79),Z6456,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2095,(R (R (R Z7519 u24 24) u88 88) u116 116),Z2095,Z2095⟩,(R Z3123 u116 116),(R Z5127 u96 96)⟩,⟨⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z6751 u82 82),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,Z2319,Z3372,(R Z5370 u96 96)⟩⟩,⟨⟨⟨Z141,Z5980,Z141,Z141⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z7033 u70 70) u110 110),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,(R u113 Z2727 113),Z3861⟩,⟨⟨Z492,(R (R Z6219 u82 82) u110 110),Z492,Z492⟩,⟨(R Z1815 u100 100),(R (R Z7268 u82 82) u110 110),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2986,(R Z4924 u76 76)⟩,⟨⟨(R u15 Z765 15),Z6571,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2141,(R (R (R Z7554 u24 24) u88 88) u116 116),Z2141,Z2141⟩,Z3196,Z5191⟩,⟨⟨Z1072,(R (R Z6795 u24 24) u88 88),Z1072,Z1072⟩,Z2367,Z3493,(R (R Z5519 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6023,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1499,(R (R Z7093 u24 24) u88 88),Z1499,Z1499⟩,(R u102 Z2789 102),(R (R Z4392 u26 26) u90 90)⟩,⟨⟨Z579,Z6344,Z579,Z579⟩,⟨Z1897,(R Z7340 u116 116),Z1897,Z1897⟩,(R Z3015 u90 90),(R (R (R Z4972 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z889 u26 26),(R Z6656 u44 44),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2176,(R Z7663 u110 110),Z2176,Z2176⟩,(R u127 Z3248 127),(R Z5236 u96 96)⟩,⟨⟨(R (R Z1124 u82 82) u88 88),(R Z6853 u116 116),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,(R u49 Z2515 49),Z3632,(R (R Z5571 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5582 u26 26) u90 90) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1153 u24 24),(R (R Z6884 u70 70) u82 82),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u113 Z2527 113),Z3642⟩,⟨⟨(R Z269 u38 38),(R Z6043 u70 70),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1508,(R Z7123 u44 44),Z1508,Z1508⟩,(R u102 Z2796 102),(R Z4527 u96 96)⟩,⟨⟨(R u79 Z645 79),(R (R Z6356 u24 24) u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z1956 102),(R (R (R Z7406 u24 24) u44 44) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u63 Z3037 63),(R (R (R Z4978 u26 26) u76 76) u90 90)⟩,⟨⟨Z941,(R (R Z6679 u44 44) u116 116),Z941,Z941⟩,⟨(R Z2184 u110 110),(R Z7684 u110 110),(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R u127 Z3253 127),(R Z5260 u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5834 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1286 u90 90),(R (R (R Z6932 u24 24) u70 70) u88 88),(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u49 Z2547 49),Z3742⟩,⟨⟨Z353,(R (R Z6114 u24 24) u88 88),Z353,Z353⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7185 u82 82) u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u40 Z2865 40),(R Z4795 u112 112)⟩,⟨⟨(R Z718 u70 70),(R (R (R Z6392 u24 24) u88 88) u116 116),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u40 (R u36 Z2036 36) 40),(R (R (R Z7507 u24 24) u44 44) u88 88),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,Z3100,Z5080⟩,⟨⟨Z974,(R Z6730 u70 70),Z974,Z974⟩,⟨Z2241,(R Z7805 u116 116),Z2241,Z2241⟩,(R u63 Z3274 63),(R (R (R Z5336 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5869 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1399,(R Z6981 u70 70),Z1399,Z1399⟩,(R u36 Z2657 36),Z3814⟩,⟨⟨(R u65 Z441 65),(R Z6188 u82 82),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1737 u38 38),(R Z7232 u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u113 Z2943 113),(R Z4898 u112 112)⟩,⟨⟨(R u79 Z752 79),Z6536,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2110,(R (R (R Z7526 u24 24) u44 44) u88 88),Z2110,Z2110⟩,(R u127 Z3153 127),(R Z5145 u96 96)⟩,⟨⟨Z1038,(R (R Z6760 u82 82) u110 110),Z1038,Z1038⟩,(R Z2345 u110 110),Z3412,Z5409⟩⟩,⟨⟨⟨Z179,Z5995,Z179,Z179⟩,⟨Z1478,(R Z7045 u82 82),Z1478,Z1478⟩,(R u113 Z2739 113),Z3881⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z6244,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u40 (R u36 Z1825 36) 40),(R (R (R Z7284 u44 44) u82 82) u116 116),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,(R Z2991 u26 26),(R Z4935 u76 76)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6587 u110 110),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2146,(R (R (R Z7559 u24 24) u44 44) u88 88),Z2146,Z2146⟩,Z3214,Z5201⟩,⟨⟨Z1082,(R (R (R Z6801 u24 24) u44 44) u88 88),Z1082,Z1082⟩,(R u63 (R u15 Z2411 15) 63),Z3525,(R (R (R Z5535 u26 26) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5586 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1177 u88 88),(R Z6895 u70 70),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u113 Z2531 113),Z3666⟩,⟨⟨(R Z273 u38 38),(R Z6064 u70 70),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1515,(R Z7140 u44 44),Z1515,Z1515⟩,(R u63 Z2815 63),(R Z4696 u112 112)⟩,⟨⟨(R u79 Z656 79),(R (R Z6366 u24 24) u88 88),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110),(R Z7430 u110 110),(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110)⟩,(R u127 Z3051 127),(R (R Z5010 u76 76) u96 96)⟩,⟨⟨Z951,(R Z6688 u44 44),Z951,Z951⟩,⟨Z2189,(R (R Z7723 u44 44) u110 110),Z2189,Z2189⟩,(R u127 Z3258 127),(R Z5267 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5845,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1366,(R (R (R Z6947 u24 24) u70 70) u88 88),Z1366,Z1366⟩,(R u49 Z2551 49),Z3756⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),Z6147,(R (R (R Z402 u70 70) u88 88) u104 104),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R Z4818 u26 26) u90 90)⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R (R Z6399 u24 24) u88 88),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R u40 Z2040 40),(R (R Z7511 u24 24) u88 88),(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z3110,(R (R Z5103 u26 26) u90 90)⟩,⟨⟨Z984,Z6737,Z984,Z984⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z7816 u116 116),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,(R (R Z3316 u96 96) u112 112),(R Z5341 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5960,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1403,(R Z7015 u70 70),Z1403,Z1403⟩,Z2700,Z3842⟩,⟨⟨Z455,(R Z6203 u82 82),Z455,Z455⟩,⟨Z1765,(R (R Z7252 u44 44) u82 82),Z1765,Z1765⟩,(R u113 Z2953 113),(R (R (R Z4907 u26 26) u76 76) u90 90)⟩,⟨⟨(R u79 Z757 79),Z6548,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2125,(R (R Z7530 u24 24) u88 88),Z2125,Z2125⟩,(R u127 Z3164 127),Z5175⟩,⟨⟨Z1053,Z6767,Z1053,Z1053⟩,Z2352,Z3432,(R (R (R Z5420 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z6007,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1482,(R (R Z7083 u24 24) u88 88),Z1482,Z1482⟩,(R Z2776 u38 38),(R Z4146 u96 96)⟩,⟨⟨(R u15 Z531 15),Z6272,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u36 Z1834 36),(R (R Z7291 u82 82) u116 116),(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z3002,(R Z4944 u76 76)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6607,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2156,(R (R (R Z7563 u24 24) u88 88) u110 110),Z2156,Z2156⟩,(R Z3224 u110 110),Z5206⟩,⟨⟨Z1086,(R Z6825 u110 110),Z1086,Z1086⟩,(R u127 (R u79 Z2443 79) 127),Z3561,(R (R (R Z5541 u26 26) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5662 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1260 u26 26),(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u113 Z2538 113),Z3697⟩,⟨⟨(R u79 Z334 79),(R Z6080 u70 70),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1535,(R Z7160 u116 116),Z1535,Z1535⟩,(R u127 Z2841 127),(R (R Z4770 u26 26) u90 90)⟩,⟨⟨Z676,(R (R Z6380 u24 24) u88 88),Z676,Z676⟩,⟨(R u40 Z1978 40),(R (R Z7491 u24 24) u88 88),(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u127 Z3062 127),(R (R Z5051 u76 76) u112 112)⟩,⟨⟨Z964,(R (R Z6714 u70 70) u82 82),Z964,Z964⟩,⟨Z2224,(R Z7754 u44 44),Z2224,Z2224⟩,(R u127 Z3263 127),Z5295⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5849 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1376,(R (R (R (R Z6954 u24 24) u44 44) u70 70) u88 88),Z1376,Z1376⟩,(R u49 Z2597 49),Z3763⟩,⟨⟨(R u1 Z408 1),(R Z6159 u116 116),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2912,(R Z4851 u96 96)⟩,⟨⟨(R u79 Z743 79),(R Z6431 u44 44),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z2050 40),(R (R Z7516 u24 24) u88 88),(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R Z3119 u116 116),(R (R Z5112 u26 26) u90 90)⟩,⟨⟨Z1004,(R Z6744 u110 110),Z1004,Z1004⟩,⟨Z2300,(R Z7841 u116 116),Z2300,Z2300⟩,Z3323,Z5360⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5972,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1413,(R (R (R Z7027 u44 44) u70 70) u110 110),Z1413,Z1413⟩,(R u49 Z2712 49),Z3854⟩,⟨⟨(R Z483 u26 26),(R Z6212 u82 82),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1812 u100 100),(R (R Z7261 u82 82) u110 110),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2961,(R Z4920 u76 76)⟩,⟨⟨(R u15 Z762 15),(R Z6559 u116 116),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2134,(R (R Z7538 u24 24) u88 88),Z2134,Z2134⟩,Z3177,Z5184⟩,⟨⟨Z1064,Z6787,Z1064,Z1064⟩,Z2360,Z3488,(R (R (R Z5510 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6013 u110 110),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1495,(R (R (R Z7090 u24 24) u44 44) u88 88),Z1495,Z1495⟩,(R u102 Z2782 102),(R Z4270 u96 96)⟩,⟨⟨(R u79 Z556 79),(R (R Z6294 u24 24) u88 88),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1893 u38 38),(R (R (R Z7317 u24 24) u88 88) u116 116),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3012,(R (R (R Z4952 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z886 u26 26),(R Z6615 u110 110),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2170,(R Z7638 u44 44),Z2170,Z2170⟩,(R Z3228 u110 110),(R (R Z5228 u26 26) u90 90)⟩,⟨⟨Z1096,(R Z6845 u116 116),Z1096,Z1096⟩,(R u49 Z2510 49),Z3615,(R (R Z5564 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5828 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1280,(R (R (R Z6912 u44 44) u70 70) u82 82),Z1280,Z1280⟩,(R u49 Z2543 49),Z3706⟩,⟨⟨(R u79 Z343 79),(R (R Z6091 u70 70) u116 116),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z7167 u110 110) u116 116),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,(R u127 Z2850 127),Z4782⟩,⟨⟨Z690,(R (R (R Z6386 u24 24) u88 88) u110 110),Z690,Z690⟩,⟨(R Z2025 u104 104),(R (R Z7502 u24 24) u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3084,(R Z5062 u96 96)⟩,⟨⟨Z969,(R Z6722 u70 70),Z969,Z969⟩,⟨Z2236,(R Z7767 u116 116),Z2236,Z2236⟩,(R u63 Z3269 63),(R (R (R Z5329 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5863 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1390,(R (R (R Z6958 u24 24) u70 70) u88 88),Z1390,Z1390⟩,(R u113 Z2634 113),Z3794⟩,⟨⟨(R u1 Z426 1),(R Z6176 u82 82),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2921 49),Z4880⟩,⟨⟨(R u79 Z747 79),Z6460,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2104,(R (R Z7520 u24 24) u88 88),Z2104,Z2104⟩,Z3124,(R Z5134 u112 112)⟩,⟨⟨(R (R Z1020 u82 82) u116 116),(R Z6752 u82 82),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,Z2338,Z3375,(R Z5371 u96 96)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z5984,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z7035 u70 70) u116 116),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,(R u113 Z2731 113),Z3863⟩,⟨⟨Z503,(R (R Z6220 u82 82) u110 110),Z503,Z503⟩,⟨Z1817,(R (R Z7269 u82 82) u116 116),Z1817,Z1817⟩,(R Z2987 u26 26),(R (R Z4926 u76 76) u96 96)⟩,⟨⟨(R u15 Z766 15),Z6572,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2142,(R (R Z7555 u24 24) u88 88),Z2142,Z2142⟩,Z3200,(R (R Z5194 u26 26) u90 90)⟩,⟨⟨Z1074,(R (R Z6796 u24 24) u88 88),Z1074,Z1074⟩,(R Z2369 u38 38),Z3495,(R (R (R Z5521 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6024,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1500,(R (R Z7094 u24 24) u88 88),Z1500,Z1500⟩,(R u102 Z2791 102),(R (R (R Z4406 u26 26) u90 90) u112 112)⟩,⟨⟨(R Z589 u44 44),Z6348,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u102 Z1899 102),(R (R Z7399 u24 24) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R Z3016 u90 90),(R (R (R Z4974 u26 26) u76 76) u90 90)⟩,⟨⟨Z917,(R Z6659 u110 110),Z917,Z917⟩,⟨Z2177,(R Z7674 u110 110),Z2177,Z2177⟩,(R u127 Z3249 127),Z5239⟩,⟨⟨(R (R (R Z1125 u70 70) u82 82) u88 88),Z6857,(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,(R u49 Z2518 49),Z3635,(R (R (R Z5573 u26 26) u90 90) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5583 u26 26) u90 90) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1168,(R (R (R Z6887 u24 24) u70 70) u88 88),Z1168,Z1168⟩,(R u113 Z2528 113),Z3661⟩,⟨⟨(R Z270 u38 38),(R (R (R Z6046 u24 24) u70 70) u88 88),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1509,(R Z7132 u44 44),Z1509,Z1509⟩,(R u102 Z2798 102),(R Z4550 u96 96)⟩,⟨⟨(R u79 Z646 79),(R (R Z6362 u24 24) u88 88),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R Z7407 u24 24) u88 88) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,(R u127 Z3045 127),(R (R Z4980 u76 76) u96 96)⟩,⟨⟨Z948,(R (R Z6680 u44 44) u116 116),Z948,Z948⟩,⟨(R Z2185 u110 110),Z7687,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u127 Z3254 127),(R Z5261 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5835,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1287,(R Z6940 u70 70),Z1287,Z1287⟩,(R u49 Z2548 49),Z3745⟩,⟨⟨(R u40 Z357 40),(R (R Z6116 u24 24) u88 88),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u40 Z2871 40),Z4796⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z6394 u24 24) u88 88),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u40 (R u36 Z2037 36) 40),(R (R (R Z7508 u24 24) u88 88) u110 110),(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,Z3101,(R Z5084 u112 112)⟩,⟨⟨Z978,(R Z6731 u82 82),Z978,Z978⟩,⟨Z2271,Z7807,Z2271,Z2271⟩,(R u127 Z3291 127),(R (R Z5337 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5870 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1400,(R (R Z6987 u44 44) u70 70),Z1400,Z1400⟩,(R u36 Z2664 36),Z3816⟩,⟨⟨(R u65 Z446 65),(R Z6196 u82 82),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u102 Z1755 102),(R (R Z7234 u82 82) u110 110),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u113 Z2946 113),(R Z4899 u112 112)⟩,⟨⟨(R u79 Z753 79),Z6539,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2112,(R (R (R Z7527 u24 24) u88 88) u110 110),Z2112,Z2112⟩,(R u127 Z3154 127),(R Z5147 u96 96)⟩,⟨⟨Z1048,(R (R Z6761 u82 82) u116 116),Z1048,Z1048⟩,Z2347,Z3417,(R Z5412 u112 112)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5996,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1479,(R Z7047 u82 82),Z1479,Z1479⟩,(R u113 Z2744 113),Z3885⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z6248,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u36 Z1828 36),(R (R Z7285 u44 44) u82 82),(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2992,(R (R (R Z4938 u26 26) u76 76) u90 90)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6591 u116 116),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2153,(R (R (R Z7560 u24 24) u44 44) u88 88),Z2153,Z2153⟩,Z3216,Z5203⟩,⟨⟨Z1083,(R (R (R Z6802 u24 24) u88 88) u110 110),Z1083,Z1083⟩,(R u63 (R u15 Z2417 15) 63),Z3536,(R (R (R (R Z5538 u26 26) u90 90) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5606 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1179 u88 88),(R (R Z6896 u44 44) u70 70),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u113 Z2533 113),Z3668⟩,⟨⟨(R u15 Z308 15),(R Z6067 u70 70),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1516,(R Z7142 u116 116),Z1516,Z1516⟩,(R u127 Z2834 127),(R Z4735 u76 76)⟩,⟨⟨(R u79 Z658 79),(R (R Z6368 u24 24) u88 88),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),(R Z7481 u44 44),(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,(R u127 Z3056 127),(R (R Z5047 u76 76) u112 112)⟩,⟨⟨Z952,(R (R Z6691 u110 110) u116 116),Z952,Z952⟩,⟨(R Z2214 u44 44),(R (R Z7724 u44 44) u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3259 127),(R Z5288 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5846,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1369,(R (R (R Z6948 u24 24) u70 70) u88 88),Z1369,Z1369⟩,(R u113 Z2572 113),Z3759⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),(R Z6151 u44 44),(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨Z1629,(R (R (R Z7204 u24 24) u82 82) u88 88),Z1629,Z1629⟩,(R (R Z2909 u88 88) u104 104),(R (R (R Z4822 u26 26) u90 90) u112 112)⟩,⟨⟨(R u15 Z727 15),Z6412,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u40 (R u36 Z2047 36) 40),(R (R Z7512 u24 24) u88 88),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,Z3113,(R (R (R Z5104 u26 26) u90 90) u96 96)⟩,⟨⟨Z985,Z6739,Z985,Z985⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z7836 u44 44),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,Z3317,(R Z5348 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5963 u82 82),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1404,(R (R Z7023 u70 70) u110 110),Z1404,Z1404⟩,(R u49 Z2705 49),Z3847⟩,⟨⟨Z459,(R Z6204 u82 82),Z459,Z459⟩,⟨Z1791,(R Z7257 u82 82),Z1791,Z1791⟩,(R u113 Z2955 113),(R (R Z4910 u76 76) u96 96)⟩,⟨⟨Z758,(R Z6551 u44 44),Z758,Z758⟩,⟨Z2130,(R (R (R Z7534 u24 24) u44 44) u88 88),Z2130,Z2130⟩,(R u127 Z3165 127),Z5176⟩,⟨⟨Z1057,(R Z6776 u116 116),Z1057,Z1057⟩,Z2354,Z3434,(R Z5457 u96 96)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z6008,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1490,(R (R Z7084 u24 24) u88 88),Z1490,Z1490⟩,(R Z2777 u38 38),Z4190⟩,⟨⟨(R u79 Z550 79),(R Z6276 u44 44),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u40 (R u36 Z1837 36) 40),(R (R Z7308 u24 24) u88 88),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,Z3003,(R (R Z4948 u76 76) u112 112)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6608,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2164,(R (R (R Z7564 u24 24) u88 88) u116 116),Z2164,Z2164⟩,Z3225,Z5207⟩,⟨⟨Z1093,(R Z6826 u116 116),Z1093,Z1093⟩,(R u127 (R u79 Z2446 79) 127),Z3572,(R (R Z5559 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5728 u96 96) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1273,(R (R Z6905 u70 70) u82 82),Z1273,Z1273⟩,(R u113 Z2540 113),Z3701⟩,⟨⟨(R u79 Z335 79),(R (R Z6083 u44 44) u70 70),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1536,(R (R Z7163 u44 44) u110 110),Z1536,Z1536⟩,(R u127 Z2846 127),Z4776⟩,⟨⟨Z682,(R (R (R Z6382 u24 24) u44 44) u88 88),Z682,Z682⟩,⟨Z2015,(R (R (R Z7496 u24 24) u44 44) u88 88),Z2015,Z2015⟩,(R u127 Z3063 127),(R (R Z5052 u76 76) u112 112)⟩,⟨⟨Z965,(R Z6718 u70 70),Z965,Z965⟩,⟨Z2225,(R Z7761 u44 44),Z2225,Z2225⟩,(R u63 Z3265 63),Z5297⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5851,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1382,(R (R (R (R Z6955 u24 24) u70 70) u88 88) u110 110),Z1382,Z1382⟩,(R u49 Z2598 49),Z3765⟩,⟨⟨(R u1 Z411 1),Z6163,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R (R Z7210 u24 24) u44 44) u82 82) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2914 49),(R (R Z4855 u96 96) u112 112)⟩,⟨⟨(R u79 Z744 79),(R Z6432 u44 44),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 (R Z2054 u38 38) 40),(R (R (R Z7517 u24 24) u44 44) u88 88),(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,(R Z3121 u116 116),(R (R Z5113 u26 26) u90 90)⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R Z6748 u82 82),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2312,(R (R Z7850 u110 110) u116 116),Z2312,Z2312⟩,Z3324,(R Z5365 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5974 u24 24) u88 88),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1414,(R (R Z7029 u44 44) u70 70),Z1414,Z1414⟩,(R u49 Z2717 49),Z3858⟩,⟨⟨(R Z484 u26 26),(R (R Z6215 u44 44) u82 82),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1813 u100 100),(R (R Z7262 u82 82) u116 116),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2966,(R Z4921 u76 76)⟩,⟨⟨(R u15 Z763 15),Z6564,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2135,(R (R Z7545 u24 24) u88 88),Z2135,Z2135⟩,Z3189,Z5186⟩,⟨⟨Z1070,(R Z6789 u110 110),Z1070,Z1070⟩,Z2361,Z3489,(R (R (R Z5517 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z6015 u110 110),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1496,(R (R (R Z7091 u24 24) u88 88) u110 110),Z1496,Z1496⟩,Z2783,(R (R Z4374 u26 26) u90 90)⟩,⟨⟨(R u79 Z557 79),(R (R Z6296 u24 24) u88 88),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1894 u38 38),(R (R Z7318 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R Z3013 u90 90),(R (R (R Z4966 u26 26) u76 76) u90 90)⟩,⟨⟨Z887,Z6628,Z887,Z887⟩,⟨Z2171,(R Z7639 u110 110),Z2171,Z2171⟩,(R Z3229 u110 110),(R (R (R Z5231 u26 26) u90 90) u112 112)⟩,⟨⟨Z1111,(R Z6851 u44 44),Z1111,Z1111⟩,(R u49 Z2511 49),Z3616,(R (R (R Z5568 u26 26) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1282 u90 90),(R (R (R Z6913 u70 70) u82 82) u110 110),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u49 Z2544 49),Z3716⟩,⟨⟨(R u79 Z344 79),(R Z6095 u70 70),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z7171 u116 116),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R u127 Z2852 127),(R (R Z4785 u26 26) u90 90)⟩,⟨⟨Z691,(R (R (R Z6388 u24 24) u88 88) u110 110),Z691,Z691⟩,⟨(R Z2027 u104 104),(R (R Z7503 u24 24) u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3086,Z5066⟩,⟨⟨Z970,(R Z6725 u70 70),Z970,Z970⟩,⟨Z2237,Z7770,Z2237,Z2237⟩,(R u63 Z3270 63),(R (R Z5332 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5864 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1392,(R Z6971 u70 70),Z1392,Z1392⟩,(R u113 Z2635 113),Z3810⟩,⟨⟨(R u65 Z434 65),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2929 49),Z4881⟩,⟨⟨(R u79 Z748 79),(R Z6474 u44 44),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2107,(R (R Z7521 u24 24) u88 88),Z2107,Z2107⟩,(R u63 Z3127 63),Z5135⟩,⟨⟨(R (R Z1021 u88 88) u116 116),(R Z6755 u82 82),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,(R Z2342 u110 110),Z3376,Z5394⟩⟩,⟨⟨⟨(R u36 Z160 36),Z5988,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z7038 u82 82),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,(R u113 Z2732 113),Z3866⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z6223 u82 82) u116 116),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u40 (R u36 Z1819 36) 40),(R (R Z7279 u82 82) u110 110),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,(R Z2988 u26 26),(R Z4929 u76 76)⟩,⟨⟨(R u15 Z768 15),Z6579,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2143,(R (R Z7556 u24 24) u88 88),Z2143,Z2143⟩,Z3208,Z5195⟩,⟨⟨Z1075,(R (R Z6797 u24 24) u88 88),Z1075,Z1075⟩,(R Z2370 u38 38),Z3496,(R (R Z5530 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6028,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1502,Z7107,Z1502,Z1502⟩,Z2792,(R (R (R Z4408 u26 26) u90 90) u112 112)⟩,⟨⟨(R Z590 u44 44),(R (R Z6350 u24 24) u88 88),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u102 Z1900 102),(R (R Z7400 u24 24) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R Z3017 u90 90),(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112)⟩,⟨⟨Z934,(R Z6663 u116 116),Z934,Z934⟩,⟨Z2178,Z7676,Z2178,Z2178⟩,(R u127 Z3250 127),(R Z5243 u112 112)⟩,⟨⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R Z6859 u110 110),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,(R u49 Z2524 49),Z3637,(R (R (R Z5577 u26 26) u90 90) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16719 ok16719)
