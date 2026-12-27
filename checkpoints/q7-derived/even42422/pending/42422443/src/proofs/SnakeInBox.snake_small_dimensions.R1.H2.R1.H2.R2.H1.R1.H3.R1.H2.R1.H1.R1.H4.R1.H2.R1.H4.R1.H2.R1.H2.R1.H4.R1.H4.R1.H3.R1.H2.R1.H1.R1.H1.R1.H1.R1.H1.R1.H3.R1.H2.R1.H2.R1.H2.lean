import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s29432 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 15838576720) (lf 57349)) (node (lf 1400995) (lf 1117015860944044056) (lf 1400995) (lf 1400995)) (node (lf 11953940565910645915652) (lf 860280997248581652) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250187) (lf 107762072190996) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731907719) (lf 92369916002344) (lf 9731907719) (lf 9731907719)) (node (lf 7315234859) (lf 8264961092519480180776) (lf 7315234859) (lf 7315234859)) (node (lf 131405532717255) (lf 13154902084) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023543) (lf 1044942872669356068) (lf 2023543) (lf 2023543))) (node (node (lf 87970662170764) (lf 116561319690324) (lf 87970662170764) (lf 87970662170764)) (node (lf 3422855189) (lf 1135001672419770412) (lf 3422855189) (lf 3422855189)) (node (lf 118211661586583) (lf 6936804508817045258248) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345131196) (lf 11409162282) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1286173) (lf 1116971880478670864) (lf 1286173) (lf 1286173)) (node (lf 103916399648939) (lf 1117015860944044096) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892547) (lf 9002902897670079692812) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 8707908139066776682552) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597579) (lf 3449251) (lf 1062977062656868444) (lf 1597579)) (node (lf 1384489) (lf 8264916049926136627228) (lf 1384489) (lf 1384489)) (node (lf 15637995717) (lf 12818448420) (lf 15637995717) (lf 15637995717)) (node (lf 138554371768492) (lf 9932865556) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 11476787339) (lf 1008900885470511148) (lf 11476787339) (lf 11476787339)) (node (lf 129754989961386) (lf 8265096200508301541416) (lf 129754989961386) (lf 129754989961386)) (node (lf 7583965201) (lf 1062960575552520266) (lf 7583965201) (lf 7583965201)) (node (lf 66528306077753) (lf 15838576676) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1220629) (lf 702640708586242064) (lf 1220629) (lf 1220629)) (node (lf 11363716799950965997588) (lf 113257214492718) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 9224371956382669815962) (lf 8707908112678497615880) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 8707709977384637136946) (lf 2056439) (lf 2056439))) (node (node (lf 103914654638221) (lf 1116971880479064080) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222026797) (lf 963886876006727764) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852564549) (lf 8707908114877520871436) (lf 7852564549) (lf 7852564549)) (node (lf 3424567) (lf 1098981670956695612) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 107212047761424) (lf 10000343173) (lf 10000343173)) (node (lf 3825541129) (lf 1116978477548437532) (lf 3825541129) (lf 3825541129)) (node (lf 129206509461643) (lf 11409285162) (lf 129206509461643) (lf 129206509461643)) (node (lf 1990771) (lf 846770192460890148) (lf 1990771) (lf 1990771))) (node (node (lf 95118293049477) (lf 100066497396790) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583834159) (lf 94565516558380) (lf 7583834159) (lf 7583834159)) (node (lf 133605361344659) (lf 16376127604) (lf 133605361344659) (lf 133605361344659)) (node (lf 1153058410315284664) (lf 9002857875967457067046) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 116558702747780) (lf 756683905322778640) (lf 116558702747780) (lf 116558702747780)) (node (lf 9076653868811560468630) (lf 100063074844726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820701) (lf 909804095509135372) (lf 6241820701) (lf 6241820701)) (node (lf 8658034753) (lf 1044932977064902706) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319067) (lf 92366493253656) (lf 1319067) (lf 1319067)) (node (lf 8389107757) (lf 1008926170815397978) (lf 8389107757) (lf 8389107757)) (node (lf 15638257863) (lf 7453232284685629177876) (lf 15638257863) (lf 15638257863)) (node (lf 3342661) (lf 1062957271447371844) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208302727) (lf 123158389325848) (lf 11208302727) (lf 11208302727)) (node (lf 90068884532267570048622626) (lf 1134992876326748188) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 7315480589) (lf 105015709139000) (lf 7315480589) (lf 7315480589)) (node (lf 8121131093) (lf 101160438923300) (lf 8121131093) (lf 8121131093))) (node (node (lf 13892706439) (lf 123158389325888) (lf 13892706439) (lf 13892706439)) (node (lf 102816619585683) (lf 1008900880973955116) (lf 102816619585683) (lf 102816619585683)) (node (lf 12544308438262509879316) (lf 666607517815701512) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9298289549712696230074) (lf 1044926379995136038) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330428896601853558792) (lf 954842291477266448) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953443865) (lf 981897974504865856) (lf 35737953443865) (lf 35737953443865)) (node (lf 106390194929471084095471648) (lf 7231952416195958210572) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293449) (lf 8707746009480191049784) (lf 3293449) (lf 3293449))) (node (node (lf 6509830173) (lf 100063074762776) (lf 6509830173) (lf 6509830173)) (node (lf 516151) (lf 9127583752) (lf 516151) (lf 516151)) (node (lf 15638257833) (lf 9002812830075578630164) (lf 15638257833) (lf 15638257833)) (node (lf 3424597) (lf 129755660517446) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 1062977062656868432) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 756690503600504860) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 909832138022010900) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 7453376399873705295892) (lf 1941613) (lf 1941613))) (node (node (lf 11342520453) (lf 92369916395560) (lf 11342520453) (lf 11342520453)) (node (lf 4094009381) (lf 837761893963087912) (lf 4094009381) (lf 4094009381)) (node (lf 1071978770998051014) (lf 1044942872669577284) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986667575) (lf 111056043720740) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570207763) (lf 1008923977362178134) (lf 5570207763) (lf 5570207763)) (node (lf 4094107669) (lf 102262098051118) (lf 4094107669) (lf 4094107669)) (node (lf 1108007568553951382) (lf 8707691939896383438856) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153060609204256956) (lf 1098971775352143914) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 51131384569869) (lf 927820695592353808) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001394393259) (lf 8265096221399022469198) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925283) (lf 9002920912068589207564) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 107764756545596) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 57727112241189) (lf 85769423536156) (lf 57727112241189) (lf 57727112241189)) (node (lf 15570878660) (lf 12818546724) (lf 15570878660) (lf 15570878660)) (node (lf 7584211023) (lf 1062930883168403476) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624500363) (lf 94565516730412) (lf 13624500363) (lf 13624500363)) (node (lf 3154468903) (lf 981877085260431400) (lf 3154468903) (lf 3154468903)) (node (lf 50033618231379) (lf 1826896) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872496543863466164280) (lf 134148203970596) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 46731190542357) (lf 954842291477086224) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 1008922871206674478) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241869909) (lf 7231790286609372577804) (lf 6241869909) (lf 6241869909)) (node (lf 2023615) (lf 9002893911361545863218) (lf 2023615) (lf 2023615))) (node (node (lf 846764701413228692) (lf 85764994203672) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 4094124061) (lf 1008922872280514644) (lf 4094124061) (lf 4094124061)) (node (lf 16443580645) (lf 828743699055018004) (lf 16443580645) (lf 16443580645)) (node (lf 3440955) (lf 129754989428796) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221666949) (lf 954870333050617872) (lf 13221666949) (lf 13221666949)) (node (lf 101716168335497) (lf 8043735265026314502172) (lf 101716168335497) (lf 101716168335497)) (node (lf 1053955576127045770) (lf 891817741525762098) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577896691) (lf 1062942977795899428) (lf 16577896691) (lf 16577896691))) (node (node (lf 774704907479523466) (lf 1008913531129298998) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7583670313) (lf 7822239236948668891180) (lf 7583670313) (lf 7583670313)) (node (lf 8929206034056095482002) (lf 1099005865245966440) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615707) (lf 8560172046994641551398) (lf 8389615707) (lf 8389615707))) (node (node (lf 3691192343) (lf 8043537100045640073232) (lf 3691192343) (lf 3691192343)) (node (lf 3825655833) (lf 8265105215404137693238) (lf 3825655833) (lf 3825655833)) (node (lf 794719) (lf 1062926485121433612) (lf 794719) (lf 794719)) (node (lf 17249050873) (lf 7231970454783723536440) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269911) (lf 94562295316504) (lf 1269911) (lf 1269911)) (node (lf 103916399599773) (lf 1135030259722092640) (lf 103916399599773) (lf 103916399599773)) (node (lf 16577781959) (lf 6936741465019331723284) (lf 16577781959) (lf 16577781959)) (node (lf 3293511) (lf 127556503011396) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208417415) (lf 756690503801831452) (lf 11208417415) (lf 11208417415)) (node (lf 129205167038635) (lf 9150359772062875484200) (lf 129205167038635) (lf 129205167038635)) (node (lf 7315628113) (lf 1044940129259290680) (lf 7315628113) (lf 7315628113)) (node (lf 136905641320661) (lf 1098979471933243428) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1140973577) (lf 13087146048) (lf 1140973577) (lf 1140973577)) (node (lf 837769598262853778) (lf 8265069181109560524844) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134704470319253) (lf 828737101985251336) (lf 134704470319253) (lf 134704470319253)) (node (lf 114852675792889672658419772) (lf 101166478721066) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3959660571) (lf 1116971880478523408) (lf 3959660571) (lf 3959660571)) (node (lf 12416630952) (lf 1135020364117164096) (lf 12416630952) (lf 12416630952)) (node (lf 140752589668512) (lf 101164465455116) (lf 140752589668512) (lf 140752589668512)) (node (lf 3375385) (lf 909828285167910968) (lf 3375385) (lf 3375385))) (node (node (lf 4362346513) (lf 7516717080) (lf 4362346513) (lf 4362346513)) (node (lf 4362575929) (lf 860280996711710732) (lf 4362575929) (lf 4362575929)) (node (lf 16712016041) (lf 101165002326036) (lf 16712016041) (lf 16712016041)) (node (lf 3539287) (lf 111056849076298) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 129756465823826) (lf 1335429)) (node (lf 100616656707719) (lf 8043537106642709839900) (lf 100616656707719) (lf 100616656707719)) (node (lf 12027736550504384708614) (lf 1044916484390510612) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 110016824881924623630630956) (lf 111060607123476) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 2885787659) (lf 94562295316515) (lf 2885787659) (lf 2885787659)) (node (lf 7315365933) (lf 963862685005905960) (lf 7315365933) (lf 7315365933)) (node (lf 8781650092016033906830) (lf 13289119814) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130743) (lf 1098989367538040868) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 1117012567442522202) (lf 12013707411) (lf 12013707411)) (node (lf 7852204053) (lf 119852807749678) (lf 7852204053) (lf 7852204053)) (node (lf 67626206978131) (lf 111059801817096) (lf 67626206978131) (lf 67626206978131)) (node (lf 1007735) (lf 101167015591986) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736280076) (lf 8043744265628499492880) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001260044443) (lf 8265123242996786741326) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876069) (lf 1062926485121794060) (lf 1876069) (lf 1876069)) (node (lf 3227943) (lf 108864268189756) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630585349) (lf 3506557) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174537) (lf 9150404801462079504412) (lf 31338833174537) (lf 31338833174537)) (node (lf 15570878600) (lf 134153237332004) (lf 15570878600) (lf 15570878600)) (node (lf 16040911055) (lf 846767993437601828) (lf 16040911055) (lf 16040911055))) (node (node (lf 3020136461) (lf 10939269166) (lf 3020136461) (lf 3020136461)) (node (lf 3154485289) (lf 1116985074618597416) (lf 3154485289) (lf 3154485289)) (node (lf 133605092925651) (lf 1564764) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905775554745) (lf 6936777503711955402790) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5704491029) (lf 6198808649475800924176) (lf 5704491029) (lf 5704491029)) (node (lf 101717107859607) (lf 1008923970718318638) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605853) (lf 81373255860236) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445859000902036996286) (lf 97862709542962) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270363) (lf 85769423388696) (lf 270363) (lf 270363)) (node (lf 68723570860061) (lf 8265123247394833252438) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547845) (lf 81369229459476) (lf 16443547845) (lf 16443547845)) (node (lf 3408193) (lf 8707908141265799938108) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1543577607) (lf 89619862257680) (lf 1543577607) (lf 1543577607)) (node (lf 101166412513416) (lf 8265105201110486532124) (lf 101166412513416) (lf 101166412513416)) (node (lf 6241787979) (lf 11946156082) (lf 6241787979) (lf 6241787979)) (node (lf 16577880275) (lf 97861903990820) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154255887) (lf 102265521045562) (lf 3154255887) (lf 3154255887)) (node (lf 4362412049) (lf 837764092986343468) (lf 4362412049) (lf 4362412049)) (node (lf 51132995624981) (lf 7231754255613330292744) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599019) (lf 909818389563260966) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642899) (lf 774698303832293392) (lf 14429642899) (lf 14429642899)) (node (lf 31339772715033) (lf 1008908577555349562) (lf 31339772715033) (lf 31339772715033)) (node (lf 1843423) (lf 7231889365801174908940) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 103366441533496) (lf 3162371) (lf 3162371))) (node (node (lf 1237135) (lf 1135001672419213336) (lf 1237135) (lf 1237135)) (node (lf 103916332482716) (lf 129755190755423) (lf 103916332482716) (lf 103916332482716)) (node (lf 1908841) (lf 6789203541226405904404) (lf 1908841) (lf 1908841)) (node (lf 3539277) (lf 8707908145663846449220) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1122313) (lf 89620667170844) (lf 1122313) (lf 1122313)) (node (lf 1053944578930204834) (lf 954855485616799784) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6241689613) (lf 105015977672764) (lf 6241689613) (lf 6241689613)) (node (lf 136905641205973) (lf 103360267517988) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 2214731785) (lf 138551552344128) (lf 2214731785) (lf 2214731785)) (node (lf 8929061901273685835922) (lf 9150539918246993887276) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134154714497172) (lf 74772964999176) (lf 134154714497172) (lf 134154714497172)) (node (lf 139105067245805) (lf 7453367404769078444074) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537361547) (lf 837748699823554576) (lf 10537361547) (lf 10537361547)) (node (lf 136351858475176) (lf 1135023662652096576) (lf 136351858475176) (lf 136351858475176)) (node (lf 106994141370981130044981282) (lf 103363488743436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522841) (lf 101161244426296) (lf 3522841) (lf 3522841))) (node (node (lf 15100813469) (lf 113257214492696) (lf 15100813469) (lf 15100813469)) (node (lf 614467) (lf 12818939916) (lf 614467) (lf 614467)) (node (lf 7315742763) (lf 9002839851673342902292) (lf 7315742763) (lf 7315742763)) (node (lf 3490139) (lf 129755928952906) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 16375513180) (lf 1335431)) (node (lf 1035927981128999074) (lf 774704900902060060) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 15503909063) (lf 105015977410596) (lf 15503909063) (lf 15503909063)) (node (lf 1135037413930598572) (lf 1044916484390387732) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9597722763) (lf 927836092177694764) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884139) (lf 1116985074618204200) (lf 130304812884139) (lf 130304812884139)) (node (lf 62128917192783) (lf 13556768842) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577781943) (lf 129749620490276) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 1117015865977405536) (lf 12013756563) (lf 12013756563)) (node (lf 7852040213) (lf 138546787123246) (lf 7852040213) (lf 7852040213)) (node (lf 1126021967331868874) (lf 129751499767816) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105595) (lf 846774591849726002) (lf 2105595) (lf 2105595))) (node (node (lf 103914386186389) (lf 8265123208911926280208) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227824150619963546) (lf 9298167932724164952142) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258149) (lf 129751768203276) (lf 7047258149) (lf 7047258149)) (node (lf 3359023) (lf 12617121852) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2483200005) (lf 734172510832263184) (lf 2483200005) (lf 2483200005)) (node (lf 7046766629) (lf 9297996768450533867548) (lf 7046766629) (lf 7046766629)) (node (lf 58829979639883) (lf 860285396771553322) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584194641) (lf 91265639432228) (lf 7584194641) (lf 7584194641))) (node (node (lf 95118293049483) (lf 10939662382) (lf 95118293049483) (lf 95118293049483)) (node (lf 4362461225) (lf 94562295332908) (lf 4362461225) (lf 4362461225)) (node (lf 133604958691475) (lf 15570108511) (lf 133604958691475) (lf 133604958691475)) (node (lf 136905641238713) (lf 101166210285606) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 954848892909928580) (lf 7895909104260166680592) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 123152819290158) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389402717) (lf 801717702841630732) (lf 8389402717) (lf 8389402717)) (node (lf 8658067553) (lf 11946131506) (lf 8658067553) (lf 8658067553))) (node (node (lf 778267) (lf 92363272028184) (lf 778267) (lf 778267)) (node (lf 35738221912093) (lf 1008923971792142422) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047274535) (lf 1062930883167944724) (lf 7047274535) (lf 7047274535)) (node (lf 3547567) (lf 8707773037675025088580) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617434119) (lf 10939269144) (lf 2617434119) (lf 2617434119)) (node (lf 127555698237576) (lf 9298140883638609985564) (lf 127555698237576) (lf 127555698237576)) (node (lf 7315480645) (lf 1098983324385181746) (lf 7315480645) (lf 7315480645)) (node (lf 9224480056519836713138) (lf 1062947375842476068) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956875) (lf 117660831105088) (lf 9731956875) (lf 9731956875)) (node (lf 11215908652483279650832) (lf 927836086473326636) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 64327672045637) (lf 6789068426640514777096) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315707) (lf 1062940778772955174) (lf 16846315707) (lf 16846315707))) (node (node (lf 31337759285257) (lf 774698308261478416) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120705081) (lf 8043735281518988918842) (lf 8120705081) (lf 8120705081)) (node (lf 1843297) (lf 801717705660317708) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 7453367412465659838520) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 7516569624) (lf 1318945) (lf 1318945)) (node (lf 138551150084252) (lf 860285394489851912) (lf 138551150084252) (lf 138551150084252)) (node (lf 13282196226605860044840) (lf 97866467393556) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3244369) (lf 8707773038774536716358) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9740061028098481635332) (lf 774711505823563816) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1417261) (lf 1116985074618056744) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 909834883244310596) (lf 1695823) (lf 1695823)) (node (lf 1135043461982863572) (lf 909834881834975268) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 88520417976457) (lf 963886881576763476) (lf 88520417976457) (lf 88520417976457)) (node (lf 7852204083) (lf 981879284283686956) (lf 7852204083) (lf 7852204083)) (node (lf 1761367) (lf 91268592222216) (lf 1761367) (lf 1761367)) (node (lf 141304224719037) (lf 7453376411968333201450) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698111123) (lf 963849490866372624) (lf 14698111123) (lf 14698111123)) (node (lf 32439015923739) (lf 1008926169741606976) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876163) (lf 882782498953134092) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 12348784696) (lf 3490077) (lf 3490077))) (node (node (lf 319523) (lf 1008923970718318616) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 1044912086343999500) (lf 1663171) (lf 1663171)) (node (lf 15906726091) (lf 9002857866071852417044) (lf 15906726091) (lf 15906726091)) (node (lf 3440993) (lf 115454895603792) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90117) (lf 3162467) (lf 16375513168) (lf 90117)) (node (lf 1466531) (lf 136347495825432) (lf 1466531) (lf 1466531)) (node (lf 15369674949) (lf 828743701672427540) (lf 15369674949) (lf 15369674949)) (node (lf 16846250155) (lf 8560172037099036901396) (lf 16846250155) (lf 16846250155))) (node (node (lf 11342520455) (lf 954870334661230632) (lf 11342520455) (lf 11342520455)) (node (lf 33538124898341) (lf 819747498674798632) (lf 33538124898341) (lf 33538124898341)) (node (lf 113813078204559) (lf 13154115652) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147495) (lf 1062957271447273508) (lf 8121147495) (lf 8121147495))) (node (node (lf 87970662170760) (lf 1117009268907638868) (lf 87970662170760) (lf 87970662170760)) (node (lf 7852154917) (lf 100059853537326) (lf 7852154917) (lf 7852154917)) (node (lf 135804116066455) (lf 828737103596027912) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153060609606975676) (lf 1062942977796210730) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 33537050976269) (lf 1134986279256588304) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399648923) (lf 1135030259721961536) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892515) (lf 111060070252556) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 7305793462074738245692) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3506553) (lf 1099005860212703324) (lf 1335443)) (node (lf 2751782949) (lf 774704905331245084) (lf 2751782949) (lf 2751782949)) (node (lf 13356277897) (lf 115461539381284) (lf 13356277897) (lf 13356277897)) (node (lf 1957999) (lf 127553281785876) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 1008913530458210348) (lf 13624270987) (lf 13624270987)) (node (lf 129753983303820) (lf 954855487496159272) (lf 129753983303820) (lf 129753983303820)) (node (lf 62128917192721) (lf 1062960569982378058) (lf 62128917192721) (lf 62128917192721)) (node (lf 13872528070710259515496) (lf 16375513124) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1677893651) (lf 756683904919994384) (lf 1677893651) (lf 1677893651)) (node (lf 1499191) (lf 1117005965339246638) (lf 1499191) (lf 1499191)) (node (lf 6510321755) (lf 666609713080860684) (lf 6510321755) (lf 6510321755)) (node (lf 2056431) (lf 9002857882564526833714) (lf 2056431) (lf 2056431))) (node (node (lf 103914386137229) (lf 1134986279256981520) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738222026781) (lf 9298122900026426048596) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564517) (lf 9003056020057410568204) (lf 7852564517) (lf 7852564517)) (node (lf 3506487) (lf 9002956967253887303740) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221568645) (lf 837759150552727568) (lf 13221568645) (lf 13221568645)) (node (lf 7046897705) (lf 1134992876326354972) (lf 7046897705) (lf 7046897705)) (node (lf 129207314768011) (lf 860288695843356722) (lf 129207314768011) (lf 129207314768011)) (node (lf 7852679251) (lf 882798990016725028) (lf 7852679251) (lf 7852679251))) (node (node (lf 6346382602072256233604) (lf 107214598045750) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7583686673) (lf 1116987273641312300) (lf 7583686673) (lf 7583686673)) (node (lf 8043744303020015894674) (lf 16375513183) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1121531563521933496) (lf 7453367402570055188518) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1237015) (lf 6715371526736136437776) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 1116992771199598646) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 76971182948364) (lf 68725718556701) (lf 68725718556701)) (node (lf 8657969249) (lf 1098976173398655026) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319063) (lf 1116985074618007576) (lf 1319063) (lf 1319063)) (node (lf 8389107741) (lf 9150593986731289870426) (lf 8389107741) (lf 8389107741)) (node (lf 15638257831) (lf 91269397528596) (lf 15638257831) (lf 15638257831)) (node (lf 3162439) (lf 1098986069003206724) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355786375) (lf 10939662360) (lf 13355786375) (lf 13355786375)) (node (lf 90068884478223274941366282) (lf 774711497971826728) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6241787973) (lf 12348547128) (lf 6241787973) (lf 6241787973)) (node (lf 8389566549) (lf 12348489764) (lf 8389566549) (lf 8389566549))) (node (node (lf 927820697673220230) (lf 7516717091) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 133603213631667) (lf 94565516705836) (lf 133603213631667) (lf 133603213631667)) (node (lf 12544308438262509764628) (lf 8559955857719852957704) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2072701) (lf 8707908129171172032550) (lf 2072701) (lf 2072701))) (node (node (lf 10330428900450345598984) (lf 963849490866225168) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 66524816023577) (lf 1008919572671742016) (lf 66524816023577) (lf 66524816023577)) (node (lf 12987084341976450596896) (lf 7305739392490930634764) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3326217) (lf 9002893914660080746552) (lf 3326217) (lf 3326217))) (node (node (lf 2214797329) (lf 1116992771199516696) (lf 2214797329) (lf 2214797329)) (node (lf 516143) (lf 105012488011784) (lf 516143) (lf 516143)) (node (lf 16712016101) (lf 6936804515414115024916) (lf 16712016101) (lf 16712016101)) (node (lf 3359063) (lf 134153707094086) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 1099005860212703312) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 7600815248872875294748) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736550504854511682) (lf 945837291984273428) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8389533805) (lf 891794095449096212) (lf 8389533805) (lf 8389533805))) (node (node (lf 11342585993) (lf 1134999476013858856) (lf 11342585993) (lf 11342585993)) (node (lf 3020201997) (lf 837761897184313384) (lf 3020201997) (lf 3020201997)) (node (lf 999912930287337614) (lf 1062957277017636932) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712130803) (lf 13556596772) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570453523) (lf 117658683834454) (lf 5570453523) (lf 5570453523)) (node (lf 7852236857) (lf 113254932676654) (lf 7852236857) (lf 7852236857)) (node (lf 1108007568553853078) (lf 103363220307976) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1056891) (lf 8707908131370195288106) (lf 1056891) (lf 1056891))) (node (node (lf 85835946946058649289785356) (lf 9150512881256066826256) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 102816351084699) (lf 954876378217087054) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990851) (lf 9395896332) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 882808887232200764) (lf 3326245) (lf 3326245)))) (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (node (lf 3825541159) (lf 1116978477548290076) (lf 3825541159) (lf 3825541159)) (node (lf 13289160840) (lf 6376095780) (lf 13289160840) (lf 13289160840)) (node (lf 7584210991) (lf 1098959680724238356) (lf 7584210991) (lf 7584210991))) (node (node (lf 7453250302387237781643) (lf 107213927350316) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3154468879) (lf 9298140890235679752232) (lf 3154468879) (lf 3154468879)) (node (lf 102158438020456222141603906) (lf 14093639762) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13872528070710259417144) (lf 1062977062656868388) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1677893637) (lf 1008885487810838544) (lf 1677893637) (lf 1677893637)) (node (lf 101717107957927) (lf 116555749425198) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605909) (lf 7305577262904345001996) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958111) (lf 8707755013380910923826) (lf 1958111) (lf 1958111))) (node (node (lf 846764701413228684) (lf 819740897712504856) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8389107771) (lf 9298167936022699835476) (lf 8389107771) (lf 8389107771)) (node (lf 15638241477) (lf 846758097832935444) (lf 15638241477) (lf 15638241477)) (node (lf 3244349) (lf 134153036005436) (lf 3244349) (lf 3244349)))) (node (node (node (lf 882786900221427845) (lf 981891930814890000) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 128105521160359) (lf 8265096193911231774748) (lf 128105521160359) (lf 128105521160359)) (node (lf 1053962173196812426) (lf 909832140035276850) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846332147) (lf 828760191729549348) (lf 16846332147) (lf 16846332147))) (node (node (lf 774704907278172292) (lf 100066497790006) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362444817) (lf 8264961094718503436332) (lf 4362444817) (lf 4362444817)) (node (lf 1744981) (lf 5460866824533992112136) (lf 1744981) (lf 1744981)) (node (lf 8389615675) (lf 8707745999584586399782) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838675991) (lf 8264898028930557345808) (lf 5838675991) (lf 5838675991)) (node (lf 8120639543) (lf 8265123229802647207990) (lf 8120639543) (lf 8120639543)) (node (lf 778331) (lf 1098955282677268492) (lf 778331) (lf 778331)) (node (lf 17249050849) (lf 7305757431078695960632) (lf 17249050849) (lf 17249050849))) (node (node (lf 1269903) (lf 954857684640038936) (lf 1269903) (lf 1269903)) (node (lf 139100906021037) (lf 105013293342740) (lf 139100906021037) (lf 139100906021037)) (node (lf 16577781927) (lf 7231889370199221420052) (lf 16577781927) (lf 16577781927)) (node (lf 3342663) (lf 129755526299716) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355901063) (lf 774708756574732316) (lf 13355901063) (lf 13355901063)) (node (lf 129204227498123) (lf 819747494782418984) (lf 129204227498123) (lf 129204227498123)) (node (lf 6241787917) (lf 882810542942093372) (lf 6241787917) (lf 6241787917)) (node (lf 139104664576213) (lf 882808885621522468) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1140957193) (lf 136350381572160) (lf 1140957193) (lf 1140957193)) (node (lf 1089973376620322978) (lf 927836088755142700) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134704470204565) (lf 846751500763168776) (lf 134704470204565) (lf 134704470204565)) (node (lf 114852675792889672658288700) (lf 103365502009386) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107144219) (lf 1134986279256440848) (lf 6107144219) (lf 6107144219)) (node (lf 136351858475176) (lf 1008922871206674496) (lf 136351858475176) (lf 136351858475176)) (node (lf 843877) (lf 828739303424589836) (lf 843877) (lf 843877)) (node (lf 3408153) (lf 111063023042616) (lf 3408153) (lf 3408153))) (node (node (lf 6509830161) (lf 136347495432216) (lf 6509830161) (lf 6509830161)) (node (lf 96718788228421268288241696) (lf 860285394758287372) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1117020816129425576) (lf 828743701471100948) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3359067) (lf 1044946171204337738) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 134154512400466) (lf 1597573)) (node (lf 127005875314855) (lf 8264898035527627112476) (lf 127005875314855) (lf 127005875314855)) (node (lf 14430101703) (lf 1062930883168428052) (lf 14430101703) (lf 14430101703)) (node (lf 139104127639725) (lf 8707773011286746021908) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5033271307) (lf 94568939257900) (lf 5033271307) (lf 5033271307)) (node (lf 7315234829) (lf 981877083783823400) (lf 7315234829) (lf 7315234829)) (node (lf 6510223439) (lf 13288333382) (lf 6510223439) (lf 6510223439)) (node (lf 16577880279) (lf 655396) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161191059) (lf 1135026965952036954) (lf 14161191059) (lf 14161191059)) (node (lf 4093943829) (lf 123151745286190) (lf 4093943829) (lf 4093943829)) (node (lf 104576584825608357357895706) (lf 9127460872) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007711) (lf 8560118010396182773810) (lf 1007711) (lf 1007711))) (node (node (lf 85837127663780156267462668) (lf 8265105194513416765456) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7010609527555859234970) (lf 981897975981359182) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315726437) (lf 1098955282677628940) (lf 7315726437) (lf 7315726437)) (node (lf 3309863) (lf 111063291478076) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3539325) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 837755296893321244) (lf 57727112241161) (lf 57727112241161)) (node (lf 15570862216) (lf 828753597277077542) (lf 15570862216) (lf 15570862216)) (node (lf 131407344877774) (lf 882796790993436708) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 80999653353768227677749252) (lf 13086752814) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362461229) (lf 1134999473396514856) (lf 4362461229) (lf 4362461229)) (node (lf 118211795902611) (lf 778332) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905775456441) (lf 7305712385186817523750) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 117108525670547) (lf 702640709794234384) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669479) (lf 117655261069358) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321749) (lf 8707529812508821061644) (lf 6510321749) (lf 6510321749)) (node (lf 2105473) (lf 1044932977064804402) (lf 2105473) (lf 2105473))) (node (node (lf 270359) (lf 1116978477548142616) (lf 270359) (lf 270359)) (node (lf 4362575917) (lf 981902374027870294) (lf 4362575917) (lf 4362575917)) (node (lf 1099008067021611204) (lf 9932406804) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3440961) (lf 111063828348996) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617319431) (lf 107212048302096) (lf 2617319431) (lf 2617319431)) (node (lf 127555698237606) (lf 963856089681149980) (lf 127555698237606) (lf 127555698237606)) (node (lf 7315529803) (lf 105015306584114) (lf 7315529803) (lf 7315529803)) (node (lf 16577880243) (lf 11945787428) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723147) (lf 113262784528448) (lf 5301723147) (lf 5301723147)) (node (lf 7583834153) (lf 7822257251347178405932) (lf 7583834153) (lf 7583834153)) (node (lf 64327135158341) (lf 76974940848136) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599003) (lf 8707773021182350671910) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159239) (lf 774698305040252944) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136281) (lf 102262098100282) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827035) (lf 93467883945996) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 846777891189915704) (lf 3187075) (lf 3187075))) (node (node (lf 1564823) (lf 4295344152) (lf 1564823) (lf 1564823)) (node (lf 138551150198956) (lf 860264503768612872) (lf 138551150198956) (lf 138551150198956)) (node (lf 66528037642341) (lf 6936777493816350752788) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359055) (lf 9003056050843736145988) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13745036271621) (lf 107212853215260) (lf 13745036271621) (lf 13745036271621)) (node (lf 1053936882281627786) (lf 963862685005758504) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7315431437) (lf 103360469106748) (lf 7315431437) (lf 7315431437)) (node (lf 139104664461525) (lf 1044938474622779428) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5435957257) (lf 1008919577168183374) (lf 5435957257) (lf 5435957257)) (node (lf 4094107699) (lf 9298113870836938735660) (lf 4094107699) (lf 4094107699)) (node (lf 1098995421161226388) (lf 1044909887320260616) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139105067245757) (lf 882798990822244394) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12550643867) (lf 837748703044780048) (lf 12550643867) (lf 12550643867)) (node (lf 16644513960) (lf 981902372551442496) (lf 16644513960) (lf 16644513960)) (node (lf 1892581) (lf 7453367388276404027404) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 1044936275599687736) (lf 3375389) (lf 3375389))) (node (node (lf 15100813457) (lf 116555749425176) (lf 15100813457) (lf 15100813457)) (node (lf 680003) (lf 9396019212) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 846758099175309332) (lf 7181262891) (lf 7181262891)) (node (lf 3318163) (lf 134153975529546) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 129757942218856) (lf 1597575)) (node (lf 1035920284480454790) (lf 6862963500321660567580) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14430036103) (lf 107764957872164) (lf 14430036103) (lf 14430036103)) (node (lf 130307833233580) (lf 1062930883168305172) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10403029131) (lf 954870334929666092) (lf 10403029131) (lf 10403029131)) (node (lf 130303739125901) (lf 1134999473396121640) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843434513) (lf 14966931530) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577650871) (lf 134148203872292) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 1135030264486920288) (lf 14161240211) (lf 14161240211)) (node (lf 11363716799950966112292) (lf 954876376337989678) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 999919527894007962) (lf 134149546344456) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105591) (lf 103366038880306) (lf 2105591) (lf 2105591))) (node (node (lf 103914386186381) (lf 981863891120898064) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227823600260169882) (lf 1117005965339525198) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852630117) (lf 134149814779916) (lf 7852630117) (lf 7852630117)) (node (lf 3244337) (lf 103360267681852) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630683653) (lf 756694357259911184) (lf 4630683653) (lf 4630683653)) (node (lf 31338833158153) (lf 954848888547180572) (lf 31338833158153) (lf 31338833158153)) (node (lf 99740291233317385788735498) (lf 860290894329774122) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8657969257) (lf 1044926379994693668) (lf 8657969257) (lf 8657969257))) (node (node (lf 86321394720901) (lf 13087146030) (lf 86321394720901) (lf 86321394720901)) (node (lf 3154452497) (lf 954857684640055340) (lf 3154452497) (lf 3154452497)) (node (lf 133605361377491) (lf 15839256684) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303956185273) (lf 8560118003799113007142) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 116558702747794) (lf 702640714223419408) (lf 116558702747794) (lf 116558702747794)) (node (lf 9076653869361651925158) (lf 136347495825454) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321693) (lf 828739301008506892) (lf 6510321693) (lf 6510321693)) (node (lf 8658067521) (lf 127555295051826) (lf 8658067521) (lf 8658067521))) (node (node (lf 188431) (lf 927833887449874456) (lf 188431) (lf 188431)) (node (lf 68723839311917) (lf 9150593984532266614870) (lf 68723839311917) (lf 68723839311917)) (node (lf 6912794663) (lf 1098959680723779604) (lf 6912794663) (lf 6912794663)) (node (lf 3195205) (lf 13153992772) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4765048839) (lf 116561319460888) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 1008892085954936860) (lf 1400875) (lf 1400875)) (node (lf 5033730061) (lf 846777891391242296) (lf 5033730061) (lf 5033730061)) (node (lf 2007157) (lf 1098976173398310948) (lf 2007157) (lf 2007157))) (node (node (lf 9731956871) (lf 119857706909760) (lf 9731956871) (lf 9731956871)) (node (lf 11216124825265393434640) (lf 954857684640202796) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 51132995510293) (lf 7231790284410349322248) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250203) (lf 127554489745446) (lf 16846250203) (lf 16846250203))) (node (node (lf 84626873552489231146975240) (lf 819734300642885648) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3825541145) (lf 8265105217603160948794) (lf 3825541145) (lf 3825541145)) (node (lf 12987084341976450695248) (lf 8560090967907697573900) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3293443) (lf 882806687403638840) (lf 3293443) (lf 3293443))) (node (node (lf 2214830105) (lf 136347495284760) (lf 2214830105) (lf 2214830105)) (node (lf 1564735) (lf 882810539452432392) (lf 1564735) (lf 1564735)) (node (lf 13282196226605860028456) (lf 801722103706828820) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3162451) (lf 13288210502) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9740061028098951421958) (lf 92369915854888) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 3020251173) (lf 1134999473395974184) (lf 3020251173) (lf 3020251173)) (node (lf 44535523139655) (lf 107764957970500) (lf 44535523139655) (lf 44535523139655)) (node (lf 1117027414004498644) (lf 107757508788260) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 720655664502898824) (lf 981901280086278228) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4094058533) (lf 1008900882047959084) (lf 4094058533) (lf 4094058533)) (node (lf 12618104422856248672278) (lf 747672311108517896) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304224653501) (lf 909820588586516522) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12550627467) (lf 981863889644290064) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665770) (lf 119854284357696) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876131) (lf 8560172032700990390284) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 127555697705016) (lf 3522845) (lf 3522845))) (node (node (lf 352291) (lf 117655261069336) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 1062954524816015372) (lf 1728707) (lf 1728707)) (node (lf 15906726059) (lf 7305793440084505690132) (lf 15906726059) (lf 15906726059)) (node (lf 3473761) (lf 1098993765584617552) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 286725) (lf 3178857) (lf 129749620588624) (lf 286725)) (node (lf 88255274378863047984037892) (lf 138546787516440) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14295801989) (lf 882810540257738772) (lf 14295801989) (lf 14295801989)) (node (lf 15772246187) (lf 8707745989688981749780) (lf 15772246187) (lf 15772246187))) (node (node (lf 92918464454789) (lf 981877088682983464) (lf 92918464454789) (lf 92918464454789)) (node (lf 24741897609229) (lf 9150404808059149271080) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532717199) (lf 107758515617860) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121147479) (lf 1098986069003108388) (lf 8121147479) (lf 8121147479))) (node (node (lf 87970662154376) (lf 1135023667417153620) (lf 87970662154376) (lf 87970662154376)) (node (lf 7852154901) (lf 100063074762798) (lf 7852154901) (lf 7852154901)) (node (lf 1108007568553951430) (lf 101164197019656) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153060609606910140) (lf 129753781469226) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 51129237020685) (lf 7896134284241535614992) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001394393267) (lf 136347495825472) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990891) (lf 909804096717406220) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 7453367414664683094076) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3539321) (lf 1099008059235991644) (lf 1597587)) (node (lf 31338833174565) (lf 85766202310684) (lf 31338833174565) (lf 31338833174565)) (node (lf 15637995657) (lf 1564708) (lf 15637995657) (lf 15637995657)) (node (lf 7584211051) (lf 129752305074196) (lf 7584211051) (lf 7584211051))) (node (node (lf 11476885643) (lf 94565516541987) (lf 11476885643) (lf 11476885643)) (node (lf 1062952877763674252) (lf 963862686750916648) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12396716473473078771728) (lf 1564752) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 113643749955258445950943288) (lf 127550328897572) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 46730922074131) (lf 79167924404240) (lf 46730922074131) (lf 46730922074131)) (node (lf 93694038668630720082395158) (lf 1135020364117164078) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725987057755) (lf 6567707499954620760076) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056383) (lf 882803388868755506) (lf 2056383) (lf 2056383))) (node (node (lf 6936696433977169445004) (lf 756690501989793816) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723839311931) (lf 8265123246295321624660) (lf 68723839311931) (lf 68723839311931)) (node (lf 6778560549) (lf 9003074034455920082956) (lf 6778560549) (lf 6778560549)) (node (lf 3522871) (lf 12617220156) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000375941) (lf 89619861864464) (lf 10000375941) (lf 10000375941)) (node (lf 7046766601) (lf 8265069172313467502620) (lf 7046766601) (lf 7046766601)) (node (lf 1053962173398212802) (lf 860290894866645042) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255332435) (lf 93463857414180) (lf 8255332435) (lf 8255332435))) (node (node (lf 702640716170477700) (lf 954870335600754742) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4362444841) (lf 1135001672419229740) (lf 4362444841) (lf 4362444841)) (node (lf 8929188018558074372242) (lf 129749620613212) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153058410315186360) (lf 882796791798988838) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1677910035) (lf 756683906530738192) (lf 1677910035) (lf 1677910035)) (node (lf 4362543159) (lf 1135007169977516086) (lf 4362543159) (lf 4362543159)) (node (lf 8389369885) (lf 9395535884) (lf 8389369885) (lf 8389369885)) (node (lf 8657969217) (lf 8707908135768241799218) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319055) (lf 1134999473395925016) (lf 1319055) (lf 1319055)) (node (lf 68723570745373) (lf 9298167939321234718810) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040911047) (lf 8707610881700160389140) (lf 16040911047) (lf 16040911047)) (node (lf 3227975) (lf 115461874925636) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208351879) (lf 756690501989851164) (lf 11208351879) (lf 11208351879)) (node (lf 90068884532266470469812234) (lf 774711499179786280) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7315529797) (lf 12819300408) (lf 7315529797) (lf 7315529797)) (node (lf 112434676557187077582389332) (lf 1044936275599491108) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1187857) (lf 10939662400) (lf 1187857) (lf 1187857)) (node (lf 133602945163411) (lf 1116987273641459756) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704470319301) (lf 8707529810309797806088) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329366077) (lf 6936777505910978658346) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10330428900450345582600) (lf 1008885487811018768) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 66524279021593) (lf 113257214492736) (lf 66524279021593) (lf 66524279021593)) (node (lf 17181712606) (lf 7453313345080875483148) (lf 17181712606) (lf 17181712606)) (node (lf 3293453) (lf 891813886658396216) (lf 3293453) (lf 3293453))) (node (node (lf 4362346521) (lf 116553870213144) (lf 4362346521) (lf 4362346521)) (node (lf 1564859) (lf 860268902083624972) (lf 1564859) (lf 1564859)) (node (lf 136904835899561) (lf 7453313349478921994260) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424599) (lf 8707908146763358076998) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 1099008059235991632) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 7822176177757792567324) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027664488512300269574) (lf 12819005460) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584194605) (lf 891794096254402580) (lf 7584194605) (lf 7584194605))) (node (node (lf 756683911430455428) (lf 94568939110444) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7315234853) (lf 927833887450071080) (lf 7315234853) (lf 7315234853)) (node (lf 1071978770998050958) (lf 1062957271447494724) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712130791) (lf 111056849027108) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 1008926174237950042) (lf 10134659219) (lf 10134659219)) (node (lf 3825508373) (lf 116553870213166) (lf 3825508373) (lf 3825508373)) (node (lf 9076798001593970114710) (lf 8560136001704948105224) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056887) (lf 6936804531906789441586) (lf 1056887) (lf 1056887))) (node (node (lf 85837127537679366701088780) (lf 7896161305839299887120) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138001260109995) (lf 8265105228598277226574) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990819) (lf 76971988615180) (lf 1990819) (lf 1990819)) (node (lf 3162407) (lf 8707746011679214305340) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 2751782921) (lf 1134992876326207516) (lf 2751782921) (lf 2751782921)) (node (lf 127556637982856) (lf 127556167467044) (lf 127556637982856) (lf 127556637982856)) (node (lf 7449731119) (lf 8707908119275567382548) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155085) (lf 100066497314862) (lf 1155085) (lf 1155085)) (node (lf 3154436111) (lf 1008898683024703528) (lf 3154436111) (lf 3154436111)) (node (lf 102158438020455122562727954) (lf 1062964973599031378) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710125199416) (lf 1099005860212703268) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 46730922074117) (lf 79172353589264) (lf 46730922074117) (lf 46730922074117)) (node (lf 101717107957911) (lf 1117009263874179118) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369947) (lf 7453151215494289850380) (lf 8389369947) (lf 8389369947)) (node (lf 1958079) (lf 111062620389426) (lf 1958079) (lf 1958079))) (node (node (lf 846763051944411276) (lf 85766202163224) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 33539064438813) (lf 1117009263874408532) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443613413) (lf 882786895388770324) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 1062952873400959036) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 1008895936393117712) (lf 1105927) (lf 1105927)) (node (lf 128104447402121) (lf 954848890426392604) (lf 128104447402121) (lf 128104447402121)) (node (lf 8634058124478159274122) (lf 945860937054306354) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662547) (lf 846774590507466788) (lf 16443662547) (lf 16443662547))) (node (node (lf 774704907479523460) (lf 102265520652346) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7583834157) (lf 819749697698054188) (lf 7583834157) (lf 7583834157)) (node (lf 51132995625029) (lf 630578717038575624) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255135803) (lf 7453376409769309945894) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838921751) (lf 756683909751963664) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558553) (lf 9150593966940080570422) (lf 35737953558553) (lf 35737953558553)) (node (lf 778327) (lf 7231871351402665394188) (lf 778327) (lf 778327)) (node (lf 17249018081) (lf 7453331383668640809016) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564827) (lf 94565516541976) (lf 1564827) (lf 1564827)) (node (lf 139100906021021) (lf 105015709261880) (lf 139100906021021) (lf 139100906021021)) (node (lf 15503777959) (lf 7453250299084138692628) (lf 15503777959) (lf 15503777959)) (node (lf 3244363) (lf 134153572876356) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13356032135) (lf 89620667023388) (lf 13356032135) (lf 13356032135)) (node (lf 129205167022219) (lf 837761893560336424) (lf 129205167022219) (lf 129205167022219)) (node (lf 7315529741) (lf 12819333180) (lf 7315529741) (lf 7315529741)) (node (lf 139104933028069) (lf 103359462211620) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 44531361882121) (lf 136352529055808) (lf 44531361882121) (lf 44531361882121)) (node (lf 1089971177395601554) (lf 8043735273822407524396) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134154714497220) (lf 882780298319003656) (lf 134154714497220) (lf 134154714497220)) (node (lf 114852675792889672121417788) (lf 8707709972986590625834) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107389979) (lf 819734301314039824) (lf 6107389979) (lf 6107389979)) (node (lf 16644513974) (lf 116555749425216) (lf 16644513974) (lf 16644513974)) (node (lf 876645) (lf 8707691942095406694412) (lf 876645) (lf 876645)) (node (lf 3424537) (lf 8707773031077955321912) (lf 3424537) (lf 3424537))) (node (node (lf 6510092321) (lf 138546787123224) (lf 6510092321) (lf 6510092321)) (node (lf 565315) (lf 882810539720867852) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 8560117993903508357140) (lf 1925227) (lf 1925227)) (node (lf 3391835) (lf 13556744266) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138823) (lf 3277173) (lf 15570108508) (lf 1138823)) (node (lf 127004935774343) (lf 756690506821730332) (lf 127004935774343) (lf 127004935774343)) (node (lf 15503843527) (lf 105014769303588) (lf 15503843527) (lf 15503843527)) (node (lf 139104127590573) (lf 9932767252) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5033385995) (lf 94562496806956) (lf 5033385995) (lf 5033385995)) (node (lf 59926403915789) (lf 1008898681950699560) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965263) (lf 1098987173548294214) (lf 7583965263) (lf 7583965263)) (node (lf 16577880247) (lf 6174670884) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013723795) (lf 123156241973344) (lf 12013723795) (lf 12013723795)) (node (lf 7852236837) (lf 7516717102) (lf 7852236837) (lf 7852236837)) (node (lf 138003407855819) (lf 74772965359624) (lf 138003407855819) (lf 138003407855819)) (node (lf 974943) (lf 8707691962986127622194) (lf 974943) (lf 974943))) (node (node (lf 85837127663781805736230924) (lf 963849492611383312) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224227824150620029098) (lf 1008919573745631310) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852597349) (lf 9395994636) (lf 7852597349) (lf 7852597349)) (node (lf 3162411) (lf 909830484996472892) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 3825541157) (lf 8264979100320919928860) (lf 3825541157) (lf 3825541157)) (node (lf 6107553867) (lf 12819152934) (lf 6107553867) (lf 6107553867)) (node (lf 62129722695761) (lf 91264834125860) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86321394720907) (lf 119857706909742) (lf 86321394720907) (lf 86321394720907)) (node (lf 3154485265) (lf 819749693805674540) (lf 3154485265) (lf 3154485265)) (node (lf 133605361361107) (lf 1826908) (lf 133605361361107) (lf 133605361361107)) (node (lf 141303956283625) (lf 6936804525309719674918) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 117108525670533) (lf 702640711002193936) (lf 117108525670533) (lf 117108525670533)) (node (lf 100617327796375) (lf 1008926169741606958) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057749) (lf 9002677717688710758412) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067577) (lf 1062947375842721842) (lf 8658067577) (lf 8658067577))) (node (node (lf 778273) (lf 774711497837576216) (lf 778273) (lf 778273)) (node (lf 4362575901) (lf 9150566962934502342742) (lf 4362575901) (lf 4362575901)) (node (lf 1892455) (lf 81370034765844) (lf 1892455) (lf 1892455)) (node (lf 3506497) (lf 909834883042984004) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764803079) (lf 1135014318145765392) (lf 4764803079) (lf 4764803079)) (node (lf 127554691580040) (lf 8265123215508996046876) (lf 127554691580040) (lf 127554691580040)) (node (lf 5436432397) (lf 1044940128856637490) (lf 5436432397) (lf 5436432397)) (node (lf 16846315699) (lf 97862709297188) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301723143) (lf 116561319460928) (lf 5301723143) (lf 5301723143)) (node (lf 7583637521) (lf 837764096207568940) (lf 7583637521) (lf 7583637521)) (node (lf 46734814781461) (lf 9002641686692668473352) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980598971) (lf 11140726822) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642887) (lf 7822194185559232315408) (lf 14429642887) (lf 14429642887)) (node (lf 4362543145) (lf 1135009369000771642) (lf 4362543145) (lf 4362543145)) (node (lf 1827031) (lf 8707628891700623392780) (lf 1827031) (lf 1827031)) (node (lf 3195139) (lf 8560136028093227171896) (lf 3195139) (lf 3195139))) (node (node (lf 1564815) (lf 116553870065688) (lf 1564815) (lf 1564815)) (node (lf 138551150198940) (lf 860268901815189512) (lf 138551150198940) (lf 138551150198940)) (node (lf 13282160193960349040680) (lf 7231925398996240449556) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408207) (lf 9003074065242245660740) (lf 3408207) (lf 3408207)))) (node (node (node (lf 22541666230281) (lf 954870333855924252) (lf 22541666230281) (lf 22541666230281)) (node (lf 8633913990596238000266) (lf 1008898681950552104) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7315628045) (lf 891820491177246788) (lf 7315628045) (lf 7315628045)) (node (lf 9298276040563618513108) (lf 1062952873400696868) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 82209907356971112272592904) (lf 1008919579315667022) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3825623077) (lf 963864885774172204) (lf 3825623077) (lf 3825623077)) (node (lf 1098995421161226388) (lf 1062924286098178056) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139105067180221) (lf 107763548586026) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14698127515) (lf 927820693310537744) (lf 14698127515) (lf 14698127515)) (node (lf 1531963) (lf 1008923970718318656) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 882782498147827724) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 1062950674377605176) (lf 3391773) (lf 3391773))) (node (node (lf 123156108116112) (lf 1117009263874179096) (lf 123156108116112) (lf 123156108116112)) (node (lf 1614019) (lf 14966423564) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 103364025614356) (lf 16040960235) (lf 16040960235)) (node (lf 3375457) (lf 1062960569982353482) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204363) (lf 3408249) (lf 134155988795496) (lf 1204363)) (node (lf 8486322021408760414342) (lf 774704902110019612) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127008023109831) (lf 108864469516324) (lf 127008023109831) (lf 127008023109831)) (node (lf 138554371817644) (lf 1098959680724140052) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 11476770955) (lf 981879287706239020) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884109) (lf 8265069178910537269288) (lf 130304812884109) (lf 130304812884109)) (node (lf 7584096337) (lf 111057050501194) (lf 7584096337) (lf 7584096337)) (node (lf 9150697582724241866934) (lf 753700) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161436819) (lf 136350381572208) (lf 14161436819) (lf 14161436819)) (node (lf 11363716799950966112276) (lf 981897974504865838) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1126021967331868826) (lf 1044909887320719368) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105583) (lf 846774592655032370) (lf 2105583) (lf 2105583))) (node (node (lf 88521223348365) (lf 1008885488885170192) (lf 88521223348365) (lf 88521223348365)) (node (lf 1548349) (lf 1135020364117442638) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 1062926485121892364) (lf 7315693637) (lf 7315693637)) (node (lf 3424565) (lf 1044938474622943292) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630814725) (lf 774708755769425936) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999397) (lf 1008892084880932892) (lf 57728185999397) (lf 57728185999397)) (node (lf 129207314800843) (lf 882810541734133802) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584161873) (lf 1062940778772611108) (lf 7584161873) (lf 7584161873))) (node (node (lf 95117487743109) (lf 136350381572142) (lf 95117487743109) (lf 95117487743109)) (node (lf 7583686697) (lf 963864884029014060) (lf 7583686697) (lf 7583686697)) (node (lf 120410953375891) (lf 15838576735) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153058410315284712) (lf 103365233573926) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 116558232961156) (lf 9297861653864642740240) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651925142) (lf 138546787516462) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057693) (lf 846753699786424332) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034801) (lf 129754318340146) (lf 8658034801) (lf 8658034801))) (node (node (lf 778263) (lf 954855485616750616) (lf 778263) (lf 778263)) (node (lf 68723839311901) (lf 9298167937122211463254) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040927463) (lf 6936723450620822208532) (lf 16040927463) (lf 16040927463)) (node (lf 3260741) (lf 107758314192964) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9597689991) (lf 119859854393368) (lf 9597689991) (lf 9597689991)) (node (lf 32438747504683) (lf 9298167905236374257692) (lf 32438747504683) (lf 32438747504683)) (node (lf 7315628107) (lf 882810542673657912) (lf 7315628107) (lf 7315628107)) (node (lf 68727597867093) (lf 846777889042399268) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892722831) (lf 119859854393408) (lf 13892722831) (lf 13892722831)) (node (lf 1466419) (lf 963864884029161516) (lf 1466419) (lf 1466419)) (node (lf 64327672045589) (lf 666607517010395144) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846250171) (lf 129753513033766) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330320810210796666888) (lf 837748699420803088) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8120639529) (lf 9298167921729048674362) (lf 8120639529) (lf 8120639529)) (node (lf 12986944728738600452128) (lf 8707664920497642422284) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178761) (lf 107764488110136) (lf 3178761) (lf 3178761))) (node (node (lf 2214830097) (lf 100059853537304) (lf 2214830097) (lf 2214830097)) (node (lf 532543) (lf 891817738707189768) (lf 532543) (lf 532543)) (node (lf 16712016103) (lf 8560090972305744085012) (lf 16712016103) (lf 16712016103)) (node (lf 3277139) (lf 1044943972181082182) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9740061028098951421956) (lf 819747502097350696) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 4094009387) (lf 819747495453573160) (lf 4094009387) (lf 4094009387)) (node (lf 100949364644900102929465358) (lf 945863686705791044) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135041812513980628) (lf 13153894436) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 720655664502898824) (lf 1008922875703066708) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4094058517) (lf 9298167914032467279916) (lf 4094058517) (lf 4094058517)) (node (lf 12618104422856248573974) (lf 8560036922513145774088) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104664527037) (lf 8707773023381373927466) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14698111115) (lf 1008885487811166224) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550665754) (lf 1135026961187029056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925351) (lf 8707745985290935238668) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 129754720993336) (lf 3359007) (lf 3359007))) (node (node (lf 417827) (lf 119854284357656) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 1062926485121916940) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 7453367392674450538516) (lf 16040943819) (lf 16040943819)) (node (lf 3490145) (lf 753744) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90119) (lf 3211625) (lf 134148203970640) (lf 90119)) (node (lf 1368103) (lf 756690502392545308) (lf 1368103) (lf 1368103)) (node (lf 1026937276495052932) (lf 882786897200971796) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9224444023324234301610) (lf 9002893894868871446548) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731907717) (lf 1008898686447255592) (lf 9731907717) (lf 9731907717)) (node (lf 59926403964965) (lf 9297978760649094119464) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532684431) (lf 1044942878508122180) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121147447) (lf 1062958370958917668) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 1008923975214694486) (lf 1204243) (lf 1204243)) (node (lf 4094107685) (lf 102258876825646) (lf 4094107685) (lf 4094107685)) (node (lf 999917328870719638) (lf 8560117987306438590472) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1139548161054703804) (lf 134151828045866) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 51131384569877) (lf 8265069165716397735952) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916399583387) (lf 138546787516480) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925315) (lf 8707773006888699510796) (lf 1925315) (lf 1925315)) (node (lf 3227941) (lf 7748515319844572790844) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 9003074085033454960744) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 954848888547033116) (lf 22542605918217) (lf 22542605918217)) (node (lf 15637979273) (lf 778276) (lf 15637979273) (lf 15637979273)) (node (lf 7584211047) (lf 134150351650836) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624369291) (lf 94568939651116) (lf 13624369291) (lf 13624369291)) (node (lf 129754989961356) (lf 8265123222106065813544) (lf 129754989961356) (lf 129754989961356)) (node (lf 1728595) (lf 778320) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259515448) (lf 129749620588580) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1946361877) (lf 79169132363792) (lf 1946361877) (lf 1946361877)) (node (lf 93696104730989123407855638) (lf 981901273039798318) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 6789068428839538032652) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023663) (lf 107764085456946) (lf 2023663) (lf 2023663))) (node (node (lf 720662262378037388) (lf 774704900767711256) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4094124077) (lf 981901274516242516) (lf 4094124077) (lf 4094124077)) (node (lf 15906709733) (lf 801722100888141844) (lf 15906709733) (lf 15906709733)) (node (lf 3359035) (lf 127555966140476) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 107212047908880) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999369) (lf 927827292662120476) (lf 57728185999369) (lf 57728185999369)) (node (lf 981897982089117834) (lf 882810542271004722) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7718199347) (lf 11408850980) (lf 7718199347) (lf 7718199347))) (node (node (lf 774698310208405636) (lf 1008906383028650038) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3020234769) (lf 819749694476828716) (lf 3020234769) (lf 3020234769)) (node (lf 8929206032956583854226) (lf 1062977062656868447) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153058410180968632) (lf 107763280150566) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1677910023) (lf 7822176171160722800656) (lf 1677910023) (lf 1677910023)) (node (lf 3825655849) (lf 8265069186607118663734) (lf 3825655849) (lf 3825655849)) (node (lf 1826911) (lf 76971988254732) (lf 1826911) (lf 1826911)) (node (lf 8657838145) (lf 9003074055346641010738) (lf 8657838145) (lf 8657838145))) (node (node (lf 1564833) (lf 94561087356952) (lf 1564833) (lf 1564833)) (node (lf 95509714830349899919622172) (lf 1117015860944175200) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16040911015) (lf 6789167512429386874900) (lf 16040911015) (lf 16040911015)) (node (lf 3260743) (lf 13154091076) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355835527) (lf 756694358065217564) (lf 13355835527) (lf 13355835527)) (node (lf 102815948431499) (lf 774711502401011752) (lf 102815948431499) (lf 102815948431499)) (node (lf 5436383245) (lf 14966784056) (lf 5436383245) (lf 5436383245)) (node (lf 139104933028083) (lf 1062950674377408548) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1140973581) (lf 7516741696) (lf 1140973581) (lf 1140973581)) (node (lf 133603213598867) (lf 1135001672419377196) (lf 133603213598867) (lf 133603213598867)) (node (lf 117112149942421) (lf 747672307484622856) (lf 117112149942421) (lf 117112149942421)) (node (lf 114852675792889672658419804) (lf 6936804527508742930474) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269787) (lf 79172353769488) (lf 1269787) (lf 1269787)) (node (lf 136901614297257) (lf 1117005965339246656) (lf 136901614297257) (lf 136901614297257)) (node (lf 15101313184) (lf 828739302619283468) (lf 15101313184) (lf 15101313184)) (node (lf 3457297) (lf 108863999754296) (lf 3457297) (lf 3457297))) (node (node (lf 6509830169) (lf 123151745286168) (lf 6509830169) (lf 6509830169)) (node (lf 1564855) (lf 105012755988492) (lf 1564855) (lf 1564855)) (node (lf 15638241449) (lf 828743700665794580) (lf 15638241449) (lf 15638241449)) (node (lf 3490135) (lf 13556645962) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 14093615186) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 7895963154052764991516) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736546106338197510) (lf 9932890132) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8389500973) (lf 8707754996888236507156) (lf 8389500973) (lf 8389500973))) (node (node (lf 1138699) (lf 837764099630121004) (lf 1138699) (lf 1138699)) (node (lf 4094009357) (lf 954855485616947240) (lf 4094009357) (lf 4094009357)) (node (lf 1071978770998018190) (lf 1098986074036666436) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130775) (lf 1062960569982205988) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094675) (lf 1008926176385433690) (lf 10403094675) (lf 10403094675)) (node (lf 7852204069) (lf 117653516058670) (lf 7852204069) (lf 7852204069)) (node (lf 51133398278219) (lf 107761266884616) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056863) (lf 828760193340211250) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663781805736280084) (lf 954842293356625936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001260109979) (lf 963883577471844430) (lf 138001260109979) (lf 138001260109979)) (node (lf 8929278100447367282850) (lf 1044912086343876620) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211559) (lf 9002893916859104002108) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 7046766631) (lf 819740898383806492) (lf 7046766631) (lf 7046766631)) (node (lf 127556637982856) (lf 129755190755364) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040943823) (lf 9003074038853966594068) (lf 16040943823) (lf 16040943823))) (node (node (lf 1946296333) (lf 102265520603182) (lf 1946296333) (lf 1946296333)) (node (lf 91277957943849737030778894) (lf 9298167911833444024360) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 120410953392339) (lf 1062964968028889170) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775554793) (lf 1099008059235991588) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5704458261) (lf 1116971880478343184) (lf 5704458261) (lf 5704458261)) (node (lf 135802102669491) (lf 1135023662652096558) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241869853) (lf 666609716033650700) (lf 6241869853) (lf 6241869853)) (node (lf 1827007) (lf 11946033202) (lf 1827007) (lf 1827007))) (node (node (lf 846764701413179532) (lf 1008892084880637976) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 68723570860077) (lf 1135023662652325972) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906676933) (lf 909808493555646484) (lf 15906676933) (lf 15906676933)) (node (lf 3375425) (lf 1098981670956793916) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1006706695) (lf 1008913528579162128) (lf 1006706695) (lf 1006706695)) (node (lf 128105521160329) (lf 9298113862040845713436) (lf 128105521160329) (lf 128105521160329)) (node (lf 5436432453) (lf 12819251250) (lf 5436432453) (lf 5436432453)) (node (lf 16443662515) (lf 882803388063301668) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 107214866481210) (lf 1171471) (lf 1171471)) (node (lf 7583670289) (lf 9150404810258172526636) (lf 7583670289) (lf 7583670289)) (node (lf 64327672045651) (lf 6789032397843495747592) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980599027) (lf 8707755006783841157158) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159251) (lf 9297915697060171284496) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023607) (lf 1116992771199991862) (lf 66524816023607) (lf 66524816023607)) (node (lf 778319) (lf 6936741460621285212172) (lf 778319) (lf 778319)) (node (lf 141304157634784) (lf 846777890384609336) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 1826971) (lf 1116987273641295896) (lf 1826971) (lf 1826971)) (node (lf 139100905906333) (lf 107764958093380) (lf 139100905906333) (lf 139100905906333)) (node (lf 9076870068535266164902) (lf 8707628896098669903892) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375437) (lf 1062957271447470148) (lf 3375437) (lf 3375437)))) (node (node (node (lf 7305658333200028598407) (lf 837759151358033948) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 837764100167843978) (lf 92363272077352) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7315628101) (lf 12617244732) (lf 7315628101) (lf 7315628101)) (node (lf 139104933028053) (lf 12616957988) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5435957261) (lf 138549404860480) (lf 5435957261) (lf 5435957261)) (node (lf 1089973376418857106) (lf 954857686519414828) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 117112082825364) (lf 9127100424) (lf 117112082825364) (lf 117112082825364)) (node (lf 114852675792886373586534460) (lf 9002857878166480322602) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10537361555) (lf 819734304535265296) (lf 10537361555) (lf 10537361555)) (node (lf 136351858475176) (lf 1117009263874179136) (lf 136351858475176) (lf 136351858475176)) (node (lf 876647) (lf 7231970430594467725324) (lf 876647) (lf 876647)) (node (lf 3490073) (lf 12348686392) (lf 3490073) (lf 3490073))) (node (node (lf 10805813393) (lf 1008919572671741976) (lf 10805813393) (lf 10805813393)) (node (lf 581699) (lf 909832137485139980) (lf 581699) (lf 581699)) (node (lf 7315742795) (lf 8707691946493453205524) (lf 7315742795) (lf 7315742795)) (node (lf 3473755) (lf 127556905664586) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204359) (lf 3309941) (lf 15838576732) (lf 1204359)) (node (lf 819747502366670982) (lf 9297915703657241051164) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13893165191) (lf 105015306240036) (lf 13893165191) (lf 13893165191)) (node (lf 138554371817700) (lf 81370035126292) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5033517067) (lf 107213926957100) (lf 5033517067) (lf 5033517067)) (node (lf 103915460059277) (lf 92366493450280) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465169) (lf 13557555274) (lf 5436465169) (lf 5436465169)) (node (lf 16577781975) (lf 127550328799268) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 123158389456992) (lf 14161207443) (lf 14161207443)) (node (lf 7852236821) (lf 136347495432238) (lf 7852236821) (lf 7852236821)) (node (lf 120410684874907) (lf 127552476479496) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457138689183988937637950) (lf 9002839868166017318962) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86322065875085) (lf 9298122862643030704144) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227824150620029082) (lf 9150593980134220103758) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258181) (lf 127552744914956) (lf 7047258181) (lf 7047258181)) (node (lf 3195179) (lf 8707773033276978577468) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 2751766537) (lf 837755300114546716) (lf 2751766537) (lf 2751766537)) (node (lf 6107521035) (lf 11140849702) (lf 6107521035) (lf 6107521035)) (node (lf 7584194665) (lf 11140382756) (lf 7584194665) (lf 7584194665))) (node (node (lf 95117487743115) (lf 123156241842222) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583686701) (lf 837764092583591980) (lf 7583686701) (lf 7583686701)) (node (lf 120410819158163) (lf 15570821224) (lf 120410819158163) (lf 120410819158163)) (node (lf 141303956283577) (lf 828753596270444582) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85771907383428) (lf 7822122127965194256400) (lf 85771907383428) (lf 85771907383428)) (node (lf 135801968418983) (lf 119854284357678) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555767837) (lf 765688905285795852) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067569) (lf 1098976173398556722) (lf 8658067569) (lf 8658067569))) (node (node (lf 221207) (lf 92362064068632) (lf 221207) (lf 221207)) (node (lf 8389140541) (lf 9298140915524447191126) (lf 8389140541) (lf 8389140541)) (node (lf 7047274567) (lf 1044916484390027284) (lf 7047274567) (lf 7047274567)) (node (lf 3522881) (lf 8560199085085080240196) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617368583) (lf 10939121688) (lf 2617368583) (lf 2617368583)) (node (lf 1044936279962468488) (lf 981870488190664732) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6241738821) (lf 1062954527366152242) (lf 6241738821) (lf 6241738821)) (node (lf 16309182643) (lf 1044932977064558628) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 117658683621440) (lf 5301985295) (lf 5301985295)) (node (lf 7583834129) (lf 9297996777246626889772) (lf 7583834129) (lf 7583834129)) (node (lf 64327135158293) (lf 666607514057605128) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315739) (lf 1044926379995037734) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429905047) (lf 8264916043329066860560) (lf 14429905047) (lf 14429905047)) (node (lf 4362543129) (lf 8265069188806141919290) (lf 4362543129) (lf 4362543129)) (node (lf 1827023) (lf 97865930522636) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 9002857885863061717048) (lf 3219847) (lf 3219847))) (node (node (lf 8191210140627507527822) (lf 123151745138712) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1135011022429847708) (lf 105012487553032) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 13282196222757368004648) (lf 801722102901522452) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3457359) (lf 909835981749305414) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9740061023700435124228) (lf 89620667564060) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1053944578863022218) (lf 92366493302824) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12249124504285802430476) (lf 909834889686761540) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1135043461982863588) (lf 1098981670956531748) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 79724190736521) (lf 113262784806990) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825623061) (lf 8265123224305089069100) (lf 3825623061) (lf 3825623061)) (node (lf 134154714382484) (lf 1098953083654012936) (lf 134154714382484) (lf 134154714382484)) (node (lf 141304224719085) (lf 8560172049193664806954) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550627475) (lf 954842291477413904) (lf 12550627475) (lf 12550627475)) (node (lf 33539064487979) (lf 117655261069376) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990885) (lf 107761535320076) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 1098979471933440056) (lf 3440925) (lf 3440925))) (node (node (lf 303139) (lf 981902372551442456) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 76972190040076) (lf 1630403) (lf 1630403)) (node (lf 16846266603) (lf 8560136008302017871892) (lf 16846266603) (lf 16846266603)) (node (lf 3408225) (lf 8707908148962381332554) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335435) (lf 3424633) (lf 134156257230956) (lf 1335435)) (node (lf 1035927981061849222) (lf 7822194192156302082076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486466157489704943750) (lf 111063492804644) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1135037413930598572) (lf 115458653700116) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13624254603) (lf 981891932693938220) (lf 13624254603) (lf 13624254603)) (node (lf 103365704237196) (lf 927833889731887144) (lf 103365704237196) (lf 103365704237196)) (node (lf 6510223377) (lf 1044946171204460618) (lf 6510223377) (lf 6510223377)) (node (lf 2039929) (lf 15570108452) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 1135043458626453624) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716797751540088852) (lf 1008919572671741998) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 1126021967331803290) (lf 1098953083654471688) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105535) (lf 8560136024794692288562) (lf 2105535) (lf 2105535))) (node (node (lf 103914654638229) (lf 9150593946049359642640) (lf 103914654638229) (lf 103914654638229)) (node (lf 4362575931) (lf 8265105231896812109908) (lf 4362575931) (lf 4362575931)) (node (lf 7315693605) (lf 1098955282677727244) (lf 7315693605) (lf 7315693605)) (node (lf 3359031) (lf 1062952873400860732) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9463472261) (lf 89619861717008) (lf 9463472261) (lf 9463472261)) (node (lf 57727112224777) (lf 85769423683612) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410416439435) (lf 12819185706) (lf 120410416439435) (lf 120410416439435)) (node (lf 111225898279995991999184976) (lf 1098969576328445988) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 95118293082253) (lf 138549404860462) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362461201) (lf 1008900880973807660) (lf 4362461201) (lf 4362461201)) (node (lf 133605092909203) (lf 15839518828) (lf 133605092909203) (lf 133605092909203)) (node (lf 9445854497302812360888) (lf 8707709970787567370278) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 954848892909928580) (lf 6346436645261274316816) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 1008906378532094006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369941) (lf 882782497342259212) (lf 8389369941) (lf 8389369941)) (node (lf 8658034785) (lf 134152364916786) (lf 8658034785) (lf 8658034785))) (node (node (lf 86441664369572614215221262) (lf 1008898681950502936) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 4094009373) (lf 1117010363386036310) (lf 4094009373) (lf 4094009373)) (node (lf 16577798375) (lf 7231871355800711905300) (lf 16577798375) (lf 16577798375)) (node (lf 3293509) (lf 1044942872669454404) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134560903) (lf 123156241842200) (lf 10134560903) (lf 10134560903)) (node (lf 90067113590792198824411146) (lf 1116978477548830748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6241738765) (lf 891817741928415288) (lf 6241738765) (lf 6241738765)) (node (lf 8389599349) (lf 882806686598234148) (lf 8389599349) (lf 8389599349))) (node (node (lf 13892706443) (lf 123156241842240) (lf 13892706443) (lf 13892706443)) (node (lf 3959873587) (lf 981879282807078956) (lf 3959873587) (lf 3959873587)) (node (lf 64327135043605) (lf 81372987424776) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846119099) (lf 134151559610406) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330428900450345598996) (lf 79169132544016) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8120639513) (lf 954876376337989696) (lf 8120639513) (lf 8120639513)) (node (lf 12987084341976450695200) (lf 6936804511016068513804) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3211529) (lf 882806688208945208) (lf 3211529) (lf 3211529))) (node (node (lf 4362346525) (lf 1008906378532012056) (lf 4362346525) (lf 4362346525)) (node (lf 516155) (lf 12818907144) (lf 516155) (lf 516155)) (node (lf 136904835915945) (lf 8707664924895688933396) (lf 136904835915945) (lf 136904835915945)) (node (lf 3391829) (lf 1062958370958999622) (lf 3391829) (lf 3391829)))) (node (node (node (lf 92918464454791) (lf 837761900606865448) (lf 92918464454791) (lf 92918464454791)) (node (lf 3020251149) (lf 7600878305864728363048) (lf 3020251149) (lf 3020251149)) (node (lf 100949364644900102929432590) (lf 945863680263340100) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135043461982748884) (lf 107758314094628) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 79724123619464) (lf 116559172206676) (lf 79724123619464) (lf 79724123619464)) (node (lf 7852236851) (lf 1116987273641852972) (lf 7852236851) (lf 7852236851)) (node (lf 135804116164807) (lf 97865662087176) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153060609606975724) (lf 9002920928561263624234) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698373275) (lf 79172353916944) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550600218) (lf 123152819290176) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990887) (lf 9002893890470824935436) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 134152767569976) (lf 3408159) (lf 3408159))) (node (node (lf 1368227) (lf 123152819290136) (lf 1368227) (lf 1368227)) (node (lf 5704818693) (lf 105013292859412) (lf 5704818693) (lf 5704818693)) (node (lf 16040943787) (lf 882786896194338836) (lf 16040943787) (lf 16040943787)) (node (lf 3514795) (lf 15570108496) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p29432 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13547c744c5823a1312868c3f90c0a163a1cbc3e5072d433e030808c8037004c00d808ca19b431486350cb802e0232864c71d0bea1c12863c061043943162e585c70e61430e1618b16a1831b541cb4d8987f61312404c8090ec31fcc3b04d819b02362423d8d92a17f07fc2e1821887330f941cc50bd87ca1b541cc4d9d8c0a02a413a4d878e6a197c3754d8583de02fc0804d7d8b2e175a12fc1fb0122097a6bccd851afa35e422c8d9c9afb36146c384571af942ee2cb84009b0f11746c2cd871b0a11bc6b950b981de03cc66750b78e421c6436250b58e6e1baa7e7c45f08b63f3a3dfc7f30f7d42ce2d686fd0ced411e2e69046a163169c2e186ce891b154406e848ca15f1cec1f54709817e02e43848065004d42b63ee8782a1571b3c3a4873095fb1acc35d8730820b18343058afc81ff04140e280fe9fab0af4169895e8b37166c2d1859f1fa9166e741859b1d093f068558fc10b424032855c59b0b3a3f0a854c58f0cce185a853c11d09910c9e1f08326a14b1d7c3dd50a39f7611bc7fe50a1804e412c172833ca13f3eec2398d8aa13b027c2234799906e1e6284dc5490ac2063484cc7f70eeb20bc3ba46cf8da21b3c2c740cd8bfa18ca064c0c9001a033210dc1ff0435425e04f8448a08f07fc82350958b521ae42f5509382d6144a848c09f0895423e36b84b50a3940168028fc108e23642802c46f08ea35d27decd8d200a11cc7de508d8b4e422e2fc861aa1131ed43fec7ff0ff9421e2ee86bca10b195c08e82ec835f19242c7868d0cf506b60d681c1035d420e2dd805b0821420605285830b0215f413b8177004d41ee11390799e2e41d603b88298f0a1d7e414875e9e23011409b4205840a3dec2d58f5d0b52169c7be84731ad2398c7bf8319062a0c0c6f48f511e2241c6088906f808a41460d181368d8f3dac22b8f788d871b1c38d86c2840b08147ae85af1efa319e7b784691ef120363f188370ed1081610283fd0ba210ca3cac23f1e2d1d4e7be84751ef1081610287531efa16bc7ae8f7908e2115c83d4757847209ec78b47539cc61d4c2298f6e8ea7174430490790b6608148378f6b013e35a401a87570f2a1d4c3c190748eaf08147b580a91dd217c42e8860920f216cc83781f7011e09941ba9070840b41e47bf82050eae398a3c6c2391cc51d5e2bd857906320c0c6f48f11008204440134205840a1d5c7a8857b0aea31946338e63006a35a44068ee9052e1e3413a480d840a398c0308eb9045220347be81f900c63d9c2db804d05524144001480d8b5e398c01e8f5c8eaf41e47bf83151cc508163ab82051cc51e3602f805d00161e341c381d6900f2064406478d834203e4061420580c23ae40fc801720f23dfc2c8857b0aee08a4102831506063d4478882ef070209ec77447579cc601340318f670f061d4c3c680611d7207e42db8229041a1d5c3e1c2a91dd11d5e0318f670b6e1e0c3a9804d0f860fbc2bd857504e61d5c7be85af05363d746b4840f08f2116c82f8f6a8eaf018475c82290b221e143ab880700c63d9c2db907f8c6e175283cc5ad20f23df283ec2391e2d41ee7b5809f1ad141e62d88f5d20ef11bc7bc50758b563dec2c8857b0ae63c5c110823f0452341475c8061043541ce34d8157067941c62bb801f003a16c47bf8e6306060bbc788506f850e0a54774809d1ad141b634d81570a1141ae35786b50e6141a60a5868520cf058c35590658ede1ffc41141418da6147209dc141001e04ea2b4c5510ad1418e04f85f90892155c247871d0e461c0c30b505f87f2417a830d031026d417e30280a90891417636e8394a0b715bc2ea5031821e04340eb40038502000a384c197033a02e40eb810d20611c1e38387190e1140c60ff80c5004e065c0ce9030a083080c82050598c42075a82bc55709191f263f987c8a0ab1d4c3e14005800a00042dc820ca09f0fd482747dd904e1e52001c005000617c413147598eb21f72829c757100d41463cb820c8f1f20a43c7504f8b6213ac20347978f1e20a43cb504d904e1e323b3c8130ecd18860a88155004d187631085750c39412e0a9814f004d412636981750a39411e036821c96870444176467f80fe021401346798cfe15dc33c4a8596860d641a2835515092d0e8238b43068e2a62823c34b06ba29f24f1c9e3208e0d7c1a589dca08f278c5a1834913d5278e1ac834506ae278a6aac28d051609ec6aa50459d420a4c6a250438c7a18e47c050418222193c176503f838607240d54f619ec23db42398f589ec3118422d8f6085f30be481f8f0f05fe3dda81fc30b05e63cda17ccf191e9e0be47d0503d838a072c0d5503b86560db278bc1f70409392e0ff857f05c6087a429ce4b10a63c5a81ad03520760bcc1838e50a0773c6417a8e6c90a7214c73b82f51e4540e638f871904ce0e62725ce4b06160bcc1838e5a90a70be41878e4c908321044748847058622ca420c84111760afc4294f17a072392e78b82ff062a392a78bce6905f63c5a4aec2c105ae257281cce5d1e1a0c0c7ab4fb18c7218f47d850378c7218f47a250359e1e398417d8f4e90830b0416b8840a0670194818c06903ad25a616082d712d140be0238406806700cc817802b005e348a817c03319ae00d46654033805a00cc01c8ccca05b16342c580830112009a815cd9908e2405a814c1ed07d5) (ReplayFast.packedGroup 6 0xdf28d6c53503ce469a8d5c11105d146a60ab850aa34f441484386eaa1271ce484951a587f60fe428d51a38d120c9a8d0c017026d467e38c871d233b147c8cdc1cb20ad466688e8190a23f05a4365911f0321465e3b681bea32b447437551938396147a8c8c4af20d9463603882070ba2095a07ec1ad207a06ac8c680fca31f0204013518d808202048b1518b808e43c28c4c6dd04d20e628c3c04120c6009a8c2cfab1bea137c7c45183a0c602328c0c1cb020545fe3029056a2fb105c245517b822204f28bcc1f322ef1d2c2b451758aea45ce2c2867aa2e309cc1378605224145a61339168a2df1f943fc516d8ef21ed28b5c7db0fea158a8b4c2e1004d459e3a5910286ff096c0b4837ea2cb01c40b1516382de05c4013437f87620dfa3f5c7eb0fa945860b990bca2bf05bc09981a8a2bb158c87d8164a2b71c6c3908704a2b310d48abc62d08f945563298730a2a7414c3c251518c0609da8a7c6dd073145363698704a297192433d514982d20e8c0c851478ece1fec2ae51458a7a1ce4208437f8d960dfa8a1c5fb04e145063f687b0a27f158c87d8162a27b1e2c3e046cd8d9a10d4289513b810a02f407f513987d642a40b15137a0960cfa89ac08b01fd44ce06b847ea2631b7c290512f853a03fa896c0bd016e009a895c14d09f944a602280c4a24b1b64892512781b6040a892c17705ce0e6a3d6c60b0e6e15140b586c9086a1bb43d68512a2471ddc3b6815ea24305fc28f477f8eea1dfa88fc6ed223b1dec419511b81ba040a88cc4150b1d445e030821aa127424c20851158b86086a889c14b02c544460ba851ea21f072c07e47ad8f5a20c2886c17f0dbe147a885c41309154426094818ea20f104c24787270a15439e3da87fd0ac515562aa84af2091426684c8190a19b422420850bb813e032a858c6d30a3d42be0f98568a1531dbc3da50a18b86431a84dc45b1cf5424e37690878fda1fda83dc75b0fe9418e02e805f03ad40a62d385ea9fab00540464fcf8b4e43627dec4130a1515863648560906f047432b82ee906b1fb4377482f815a03fa416c5a720c51c260228708904f0f9c85048218b5a42a240cc1ff219920560f0909a902700bc83d455f8e7e157a408d0051f79203e16290e68fff11847e747f3806242ea3f8c2d51fa91ee60ff90b08eaf0f7485745618a96424a21dc68d210d09862cc875683f707ec130426583f60992131c1fb04c50fc61f8843a882315242b0440b87de102a194c3ef0821083e1f0832883f307e4107420d83f20832105c1f904150c961f0832486f70f7c1bd42af87c60aba255c3dd20510fae1ee83ea881b0fbc206440f87de103a1f9c3f30955144e2a5851288fb153c23e47b78f721eda3d2c7b90f491dc63dc87708ef31ffc3bc47ad8ffe1fc23b7c7ff0edd1e2e3d6878a8ec71eb43b140098fe600223b2c7f30ec9200e40988108faf204c3eb47e190421f823cec8210f391f9641087e48fdb20bc41647eb905e1fb23efc82f0fbd1c5e41b87168eb720dc3ad47e3906e1faa3edc8370fc51f4e41b87d28f4f20dc3d3479f906e1e7a3ecc80f10291f3640c87d88f5720643e6479b90321eaa3c0c8190f3515c641385708ea3209c3a8477d904e1f6a38bc8350e2d15c64018570837f1e040df475b8efa06fa004c75b00111d563aa80088ea31d44004437d87be0df21bfc3df06fd13ee2a684fa89fb153427e447f8a9e11fa256c3f3095944162a4855e8ab715242ad455d8a921572878c3f521e143be2a990eea1d307b487450df87ca437a0a0c5530281432639190c8a18f07fc863502f87ea40ba868c20121a143061f290c0a13b0fe484e50a78cae429a848c3f92121440e0f88568a12f0fe484b508387de420a847c553211d41761f2905c8923155c248426f840209ba139c20104e509c6100827096870fe481745198aa61462203c3f5080d11361fc844c888f0fe4223444587f211122b3c2031685122e2ab848a8913155c244448f8aae123a19dc3e706750cfe1f3833e86830f9c1a0439b87ca0e6a1cac3e507290e4e1f28392843b07fc10e421983fe086210fc1ff043d09d6100827485d3080c17442ed84060bb2264c3fb0991130e1fd84c2842f07fc10b450d8aaa1432285c5550a1514262aa850886730f9c19c433d87ce0cf2178c20305e10bae10182ea85df080c1774277840209da20fc3f7083d11261fc844888970fe422544c787f6131a282c5550a09141e2aa85068a43154c290451d8aa6147228dc5530a35147e2a9851e8aa315442b345658aa21592875c3f721d536761008d9ca0db1554836508584064212839c3e720e5413e024904ea20316a433b50f3a1e6040a87fc03f011943f60af90fb8ff21db6410876ca1f3044c09f477f8efe06fa87bc5a90bd643d62bf86768fcf1ffc3f347a190421e8240bc7bf102d43ce032821aa1e316bc20350ef82fa0502876c06100da10ba875c06d0b9a107a200c3ed080143a62a487470abd40e60bd9038a1cf0b1c164897ea1cb439426b84d31c01439670f84df1f8913161fd84c49b873b1c26f8dc2a1c7077c1d18169031d4386400818f0ef71ee43bd50df8daa0e522b1c5490ac543763fc881f9042207a86dc54903c214dc2af50d98b8617aa86bc71b0e421bfa262c657098943560b880b90349434e2aa86970832142a7d1cdf91f46)) (q (ReplayFast.packedGroup 6 0x301462e85ad0dfa0ca43dd83d507a62f6c27481a304f20a64017805518fa2fb40048c3c84c3098461242838c9a044c2748d8884c348ec1f283e7007a098414182fb06020bd41438cc10b5a0dac63683d304f20a6414e8f170f121e143b287bf20a62f8c5ea80610652087c6348c5f0afe35f434f90b297ab2f745ea4be387ca0f4c13c83d503022f745f28c0101d602440594bdd8f76132c20047bb87ce19f42bf821f0c8f002c00b813c86d71bf4636432984924822143c22107ce08e4604428397f648ec62c8bdd18aa0a0c110823f24122f62141c283007a0a1c78b428387ca09e48a18c390506483c62242878b5a1e243c287bf20a610046be84cb0d3e19ec3268c4d099a314a130c03d17f648ec32d8303061e310c6248c55050e088413087890f0a1efc82984010cc235f2130cf1704c209e48a18c38850f0f9c1b5410b82162fec10c8287185a0c0c62a4287984a2fec91d83e7060600f46248c57185e085c11083290f75086660d81fd8606311a085c1fd0c8e48ec1f283e717ba2f8c5fd8c1718ae00f410c857d185e085c11083291e2e09e4143810a865308841944c2f843215f401e83e5002a018413b8bd9187208fc19482871e2d086601e83e507ce086410f8221002a0ca478b8279050e312a5fdc3e507ce2fbe17582e90afe2fa600b821e97bb0f941f38bdc97c70f941f38c8f244a311a5eecc49244a3252323c3e507ce33249128c5483fb07f465b45b5813a09da0fec1fd0c8e320465d85b5044248242378be28b6b00f42da828d24891eee1468f168b6b48ec1f385b50b6e087c0308bdc83fb07f411f8647983613e627c8c2e83fb48cc0fe8c2489f311bc61441fd990200bc2db805507de07f43f987c10f761d8c3c5905300ee3c5c16785d483fb00bc02a83e5099607f465d847306523c5c18082fb04f20a1c6008c3b244e2fa2194c5b7248507f62db83ef03fa0f941f38bef2492328422d8bfb2452027413c82771e2e17b42be85850f06087c82a8571002e0ca432384f91b1232b2924c3e5248f1814054827697df11cc22c9247013a02a45f7524787ca09bc13c92459e2e490e3c2905320fd262e61a898b0b620f9c2b9821f07ca15dc00b82f1184a33041818c4ea483002c203498b931630d291fc3e507ce489291bc7590f8d48ce91d8c909317262c6524c9781d60a2c83c482990523c5a625c26f187130261b48c68821709c461c40098122042c0048f16931748ec1f2872d03aa0f9c247898b080e002c006800f0092011c10f857d0afe11241788c9708aa302460f83011895325e5f28beb06022f9a004c0090f11262e91d83e72466325c91b898b0e4a073491ec4e50a39325e6588451192d48ee1f392398b9a01b410f498b931642fc1258cc118ca0c3c612498b8e3e071c2b492330e521af42189209011609244c58c6519821a8465b523787ce111422392358afa005410f52338e5a07541f3848f082a105c10f52318bf24242917c0150189102e2db840aa45b0f941f3811d0cae0bc2915c5f90c2d201e2d5902e8c23201c308522987ca486a567cae5069a2b3a8a1c3e52285489e0d183d0a44b193c1755223803a04f2910c5e906d9487e326921d8b5219ea90dc09d04dd48662db8055065135f62db8d7ca42f13a490ac1130279484e38f87290d810dae905836aa423010c203520f8dfa0f4a906c3e706d1482e38f87290d7948261f3920780c2085a902c3b70ead0f7e1ef86cb0e2d05361d2814d0d120b7c1a283270eae480e3cf87aea27b44f478b4dcb807a00e46e55201897e14328aac65522a91bb636586eca3ff379c7bb83191cc147f62fd8616a2af035c8ab51fba0ae123c21e911896ab0f0c5aa51f98d0a052c27e51f782fe1b7c28e51f58e9219bc36051a78e72469a8f9c0d901b6009a8f8c74d220547be0b486cb06f947b634c83409fd3148c21a84931fd113ee0a5868509f5447e2d28400a10f421c3774d078762447a674cce9048a08dc7324ce99a0e08e467447a58ac6083c3d28800a3d7188428541898d0e0d4c35241058312041457d509983c205ac2938ff5a13244125e4c3531fe9083e1a981490d0e083a0c4c1050c1e2f220c3c187031234c28f4c15703ad4116822828d051636628f3c1570a1947960f38162a3c71a143534ff5829247727dacd790ffe3ed42398ff48237046c08b81d6a3c3052c8ee4a598a7214ec2918a5893a3274430589cc940b183c3068a04a3bf12bc2824a4f8a7214ec2998a4ea3bb1cfc89fc1e7227d476e00580150195475e0f291d6a3b307c42a851d7876e1cec4cfc35707d5262e8eb899f0926262a8ebc49f092e2e5a8eac3e502e6075a8e9c173073145fe139862f22fd47268e48bc6a3a3108c2108254a34705348d151cf8846108412c51cda356214a8e5c5fb04e545861e69160a393124c5cd51c5a38a267c24e89a0a38f05cc86051c5893e12845e351c3a18241ee327867a837f12bc28440e98a92052c83d856281cf05a41ef81dd01d2062c07380eb037e1db40ad40e98eee1dcc3b6875b01d2056a8dbd1b702f20ba28e0c5ad0ced07e602981f8a37f1c8c28e51bda15a3c5a8dbd085236e0baa13ac60304e946ee09381db031d45160f0849d228946e636486ec8f471dbc3d15123a24606528dbc6550a3946d60a78338a3671f5c3fd51b182de04cc0d351af85be) (ReplayFast.packedGroup 6 0x15d42b98e6f103216c471f84651c66445c6764e3f99ee2b549518e3499ef0e7c57148198e461cac38e870116024a643728e3f19ee206493e52a78e461c749538a670e020a442d88e6b9cd611947364e3d8aea39d474c863d1c7a34f413e87cb1c9148d6029923524a201da0d2c1ef03494a9e533860f15654a860a5913e9c7b299c1178245254238f2952c66d0e014a8e2bb85750e464a3493e839906560464176529ba5362c0269ecd3d05220a3c6a44d3d9a7a0a4c73a528d8aea15cc94652a18ae6445c67a529f83de03ea94ec2d115c54a6e1db8ae2a5332c0456a83a515c54a5e3918c3504e60e52946c21b002a09ca93ec723072a0e5c052827290330cac40c470983fe1c228aec1e722b903a60f380e8a4f717f422548278b16209a935c69325190a5601a829498d3164c63451ad8e7246b240cd209103148062de927ca2b3078493546cd81ae45620b6c16d0d99157e2a4855ea3df054c93d4795805e1e52614c03d1851412634992008fe70ec48f743ed87da1fca255c7470955154e2a99048a52b07040e58100a5274a4c15982b910f14a4e44082b111254a46101820107a64a3e1ec8173073542ee02390ba99d333a411a824319e54a362c6858b0c42009c20d850aa51740c409f40fd83de03f2944c0df091546a634d91a8a50f16f42df8730a50b1a1c19351b3882246cc23f5145895e4a0a843c7430c16421c8a2528382ea1472940c1c90386069a93fc5fd089949f62fa85a70b1d019e03381d6a4f7084419f5279848233a2669d27901e603bc66952799a2603ac6c55277a4ee376417d8db2a4ef0c4c17e8e52a4eb07bc06d81d6a4e716e41064dd79bae0c0418c8f369baf38741818dd6a4e34554177526f8aae03740eb526d83ca057a935c527220949a60ef81e903ca2482933d26708de11647ca52679f1611747c24bbb8a9215345dd52658a6e388251dca3b0262049c4f24a3b935a04bc51d52639c2e3a5418c9006a4c318bc2c751cd8e46415a8b5c71d0e461bfa8a4c7490d7933260f0818e997f077c8a44cb5869e0d345004ca98e7e478a64dc73f03ce45ac27d4bf599522fd465a845f1936332423a8cbe995332d48e68c9b08a232a2063c29b018d497e32684c8a4bb193c61c4bd98c9e19da14ac29517b1496e8f192598fb6206a84cc73f2131495e24a8a9ca4ab044409f52538b6240ba928d04d0eb9493e2fd829b0f97027413947638ec61f2a5e9c59904722f4a926c15f215342a41f5524b803a04fa924c01d026d204e0298812a48b044409b507d806a1664145907ca4872d4c1618b06a46b16e4029823304191e562cc8794a467166478b522d809243c2907c64f23cf04441774c458c9e31128e6c5530aae42725ffcbff07d5450686e86aaa21f052c0f38739217f43f488250a785822cba4f8c64f05dd035624e89f081a7034c06a8750a14b0d041b6507f879e1c12725d1410dd535f6414807c99a30fec8534cc98aa6155c65bc5f9088932b639c86ee99431b7c0bf8398992f0a740644c958a721a9c86e9104990307fc1294c7da1ba1a9a634c24520fd31960e0910e98bf0cac72582ec98b3016c1064c578da6146262ac5fb0c35314e2fc8448989b18142254bd98b262f64625d1531e2d31261e782a6988b0e041774c438b6e01542074c3b865608722ebc5b70bad1e3e3c7875498730cac1764c35814e02a41cc4c318d36479a3cdc79b0f0d30a601a802f19a11e4610682db0f021e42611c01d0195307e57686a698330f949074c15803a031a5f3cc2509f22f9a5ffc75b0f5d2f9e627830118192d6614b9228964f0bec6274aed8f6e2092397c609054113e66008be7245a306c1f283e705d246ac175801d0b0a193c13b8c1518321cbc27c83d28e5f308c60d8bff09aa1c941f2872f0e3e13e41e89049185213d437f9231183e143c5ac8b2704ba2bb227cc29d09f130666188bff062e3062616d04d0419307600a80c6982f003c00e80c498033004606923f06323302602c01d05d130061f283e723552fee2c282ea97d70c646024bd98b6e18d42ea4bd78b6e2f4e31e85d480572f4c018802b17d92f4e5ed803717a50ad615a82cb1629262e2db85d485e70b0c16b89d2850f13ac09e4009986a0f9c4c58009217e09346008287183a3204179803d00622f5a179c3e70b86087c00b800b17b230c48208c1717d60bcc60c4beb826e068c5f3847118512f661f385c3043e005c026800b217e088412685a5060e0bd45fd8c4517b204dc0d18c9717d530766008c25061a3032143cc0107ce42fc110824d247630b461c85a1061e30745eb8bff0062056426f8287214a100261cc30f183530b66008c2d1901024e0488093187a492463b4c2d87ce170c10f8017002a013400590bf0442092c1268c2d0b4230e461780e518760c3c0758be69877196c1f283e7018a068c8e64c39861e2f5a617c0310802429403b4c2d899604f2604c2a7053e17ec13b4c0187ce42fc1258c6497cb0d4c1b18ac697c70f941f38271246a09ba004c98b00122f8c2cc859718352f8e64385a5185900264c5800918692f762be861697ab161430b47bb8296478c1b5d06502bd0ca616b82c31619042e2fc909680130024085428780aa01e2130c5ad0c2d08662c28676801348ec1f28bfb04c231d460d8c4704320fbc0fb82fb06020bd46478c6b050e))) (q (q (ReplayFast.packedGroup 6 0xb64026804f00a20f8c319821f01ba0cac07f810315c21f2c0ec81c103de15241cd8a1d15a2049c0b4919702bd42a60f28127076a42a40b050658232075a41ac8350f613d8683281629adb3d846b68d6108b2359297dc39d24fa33da97cc2c1157d4bde55f82c115c14bd64098edca5e707b4873839d07460e6455b52f18e7e4bbe0b190650d4d4bb624b8aeaa5d72b0415f8ae2a5d3055c19f4c2d985a1e0a973c3cd0e0918463088786a5c7179c21952bd856a4af262cc5bb18b14af64a892a8a373388c1808f3aa333077c49fc3bd0ead200e0b59199237106c615881b088ff07cc38e8568836311fc95e88028327064c0d881949063197c39b87770ef2207c4188d870dde1c4449f4a6780723c5a23fd2bd14cd06ce971847e82cb1db40a4815a82c305940d98160a5cb06dc0c74d5d86063572971c4090a154a7608e84ee927f18dc35242c7858e24fc533929d12b14b8616682cf12ed4b7e28490eaa5bb05dc33f52db813e122a821c243045638ea7bac74122712d3e5a7835f069627825a7cb4f0692280a734ce69059a0adc7ba4e699cd20acc1ac8b3a9eeb38cc1af89d29ee7410c7ba86371ee52a7e54f8493155939264e08a97069a2a0a69bcd371c9144e60f291389c87390c7414e8f9d06352422d8e8ea5a33a641498d429c870a0472142b185620b3415b82c914dd0c6e968831aa5b32dfc2498b64a5a315d496852d782fe0e6a73fce7f1d1e3a0c22b8ea685630ac454b82b314ed33ce036821a99cf339c1178cf2a5ab011c06552d1a08a1f2c9695083a10633ba15ad2d105690b1e96882c6a5a73a841408e469c93392413f8d48a5a30adc16782cd12bd34de14982811a6d083e3a081e5041d4b3e4c484931339391674c82811c894b360f292cb87d62bb435552b98cc204bc71352b587060bba407cb7f05662ce2162c1e70d0e052439f92b4856b0ad44bf82b312cd0ac616282b116290b1e163880f12994ad62b187f9246b1db43d0881f256940360169234a017402c31b900ca56b4a140af83050d4d0fa63ae807686cb0fa41b252b385be4a12901cfff0c6e40021f4c63d0c7238b21b2ce1b0c6e386218dc36506360fa49018aff256a398a901c5e710310fa653383e915fe4acc10243e98e3a1c9c1f488198e3a1c9c36243e98b521b0218dc36507d2480c18d881886431cd432f86a686370e74571832115fe092403889cd0e820d0c391871d0e4e07941f587b30eda1e740b1814302922b341a082dd0636196c95c4321849e0c82964ce9f045e38da401c80315c54b1e39f81e70ac5480e1a1836507d20e745718819240617442d485e515fe27343a087230e3a07941f587b3103e4ae4356520387d20d9440c825524064b1657185750ae61c8c81d863315820afc4ac80dd01fe040c3e581c103de0e6c1e85203873a2b8c190c3430e3a1c9c4e686bd0cb619b43388b0115de475c09787b30f3a0c8240cc36510322b8a4dac49314c90d969018a6906ca17949628e6286cb26d42d4871d0e4e1b041b252c5a5820d7c5615083845a38da3e4c149227d08363cb820c8f271e4c3e49082a40729a42f385e306e529a675086371d3d083e107920307d50d96534836504094aae0f985750ae64aaa676c02d19d929960f290e6936b26d416989c886cb0d8c1b28a64a587407471183051e754b064e482c1138d4afe87e8562a57b4af416082d314c54af653282bd15714aee0db818aa573197c37f8b00a56f07b487352b586be2732959c36513994ac60d1813aa55f1cb439581a320c14ab60e880faa557040c06e8632a11343a484484aaa1cf1d1c87384aa9013202403b52a995c64a9e4ac82bf15812b0e57282c1158529a657282d314d1448e093895383b6448a4a8c95105860b044a9495195720b5c4a846e58e3a1c9c35e43e987d21b947505299a282158a61ac35f1391287e0978a1e8dcb1b942d48e9e8dcb1c8c38e87011cde0a4461a8b010dca3a8a61ac7230e3a1c047378291186a3a8a573cae705822b12746c6870d5539fe7468e7f08ba39e2746c45908de3a32163c2cb058e2a5a49fd29912a60b4c49f529985aa0b5c5324c358dca30d269ed0dd0ac530d661a8ae69033299c401c2b9158118fe3fd88030c7d0fa62ba88191d4234f41f44f579cd20d641ab8a029cd32e141af89e89cbf2e1c32f8b849c7b2a5c558836313810fa631b857515c60fa42d88e691cba397c67b8e3d04e602a404e92989d230edc5804e6986ae27321f4c6370e3a2b8c2e887230e4e1c0435f8b0115fe3a441f486e51cd13a4632f83591ead39ae7198b8505662cea719c2cd056e2c5a61ac2c1076e2b1256bcc35076e0e7c56b4c3595a20eac57349cf95ca0d5c4e748198aea20647508c351a7b0a441408d3d0f96390261ac6370ba215d47358c350b6249f412a8e33251a3a42951d2991cf2118469f529988e611646a0528d88ca11b469f4e919cf611cc6a14e3d8e46474c51183b515c538ce391803f1c7930d673585d10aea1c8c38e87010b662c0473786e50e463a6c229846d1d22352c61a8047212e4a347194e6ba53216c467b8e6aa5331c8c38e8701253239ba946c48522fd49f62bb85750ae649f41958be997d20bb267bccf715a938fe50c82c1143938f63e58e338732474c0bd80ca903338f431b92a7045e091440c8291050238c49468e409033) (ReplayFast.packedGroup 6 0x17d430c4add8e3a2b7488192f703ce2b0c39e849d0ac61fe440f804f0e461c7461a9347267e2af4654865b2697438437f533f83ce1cf42b187f50fa6188c99f839d235229942048413157244cc56c534795861cf4027867715ce197c8f186a9157a18dc9a3901e95bb1c7497e90af15862b7499a92f6a69307fc101833aa68f17d43b053458bfe1f2a99ace3f03b61cf43938c35024e4cd432d87bb157a055c3b085090bfa17d427284e92687389470884591c014d0686e86a8a67f43243b053358e7a38fc0ed8c3520ea2b9c093804f266a0e7499ec53b25c91d860ab8760a66b1c8c38e9334a0eb0f0c83a52e583b644143fc87f70eda1dd48d3d2e502bd41d629e865f234d1d86869876095bb1c8c83a8ac315762af4254c73d186a04bc33091e30f76208c0f281db0fce38fc27d84a709524a0c56f4abd957a0b0456e533b8b7a17aa99ccad105822ada83ad075266f4bdc23f92fca0eb4bf407281b104422b0c55d849d266e41cc16e90748d4f1d0c32e85350d4e1aa438886370dcd41d60f387430ac61fe440f879d186a04bc330915d257e1aa418f814720e94cde0d88abb1586013c33d812f0cc24cda50cc2c114314cde97e83430442079c3a180e5009e158c8ae92bf0ff2051c40f86a90c6e41d48708eaea0eb00bc83a879495772aec1608adaa66b1c04870c5f50c35436e0f3812721fa14dc86d81b721c14cce2099278a4c318c493053318e3a1c9c2f486bc8d4f1cd432e86a6a5171cb4395928aa65f0d5c806532d896a4a0a995c6371f9534d609880af1a694ca67be8f5d08e635a2806c1e520194c9e09786610c1d4a9e0578d68a49b4c8c618500d824e0ed49264e8da1d610c25f2c3fb07ee1412567cbe5159d1e960a492a70f4a4034746532582ae0d04836932384060fec32b858ea31b1c7439385e90d892f263d28bc9231a3a32451c8a11146163a990c3171d454b261828e52a1fb079c09490fd21b51e363c68f7a9db7052c64d91e309ae4afa50fc7db10361aaa4e5cedb2591269e50f89cb0262269a76dc2391db536be6d68daf08b236e276dc2231db51ab6326867a8d531ab438686a8a6131a14355527989621412674d27919d139169848e44a63f002c10f531d8782156e29c865f0e7e156a63ec73f0cc214cc63e50cd83da0ed4866531b8b5e10ca2adc55b0ff21fdc40f87ed0d4e4c663888d86a5f7142c97d8504a62f028413953139daa0aa478047eb82da1fac3665309851a4c4a969d30925a54c5632f866316594c4e781827b1d314c4613d8e92a61f124c8d9530d87760d8c3ab4a6586c62992985c7a1064d4c2613d828d1e093b5e1db908899fb08e41118cfc906b1cd48eb83b70cbe20d261ac359186931f663e855a9c7738ec76b52c58e6a14e40f391a7a34e1c4464a4ed79d2e088c76b50f3a22e43ca71dc239045e38d2122c245045a08dc71d4d55a58a058269bcd551a6d1bbe39f865f0a721a9c38886e68c1f0dac35340b18162049c307854503264474377437b8e7e158a192c7f90fea1e843d3832505520dea8a3d14701e9157687e855ca55f049c1af873f255e4afa983c157068133260db8cc8a60b049c0978a4c943f049c50f500da01a4afa979c1e70ac61fdc3ba8127257e45740db80eb0315375e6eb8e9b1b620c14728476380aa48643b18076a56725bc4b9814925654b1639a876b0ede1fb441186e90e221a9a656c7ed19591e4e3c98c58a54f052439e8bc923ca18f43b788231d19013e0d892c5009d20363b380f4851f0a241478d44809f4bcc0278ae301164a9a0b1c80d02c54c0e29e83bd21114bce97981b0a603126497fc1e70b214bf615a8950a5f7054426352f3a5e64b1696282b4a5e72544962c08b009d4abe0db8814a55707241a052a582924a123aac0770ebe1d5293ec51f0a3205e46c450cd8a7643328cbc747219b433425547a583ce1e926bec7430ac534863a1855a809f013c565c5af0b4e10ca4e4c9c9138e0b044e6431b86360adc16689d2863727a415989d8809f0c6c027828b04f60a346cc85750f963c1255fc045255d16463a1863f0ac5013e02789cd257a06c404592ab009e2bec18d85e704b20d0c12a820703ce16441b38ae325f62b343a383eb02921ecc3b687a11af9164695e81b10116013c2f3825504b2164404592ab15f60d0c2ba85730e461c7497d92c50c66422406e81030e0a07bc580853d14451646571804f809e0b044e3804f06364af40d8808b0bce09641a18255040e4aac2c88367157e07943a283eb0f661e843b68d21159605246bec325060249b2690c49d256d2afe391871d073a49f49528ad68b23013c16092bd0362022c9558abf0116179c12a825906da0d0c2f3808b0aea15cc391832b0c66037407f81030f9607040f7839b14320f4497983b51f61013e0d892bd01160c6c2f3804f0b2208840728d211a2f345c31b8d189a4300bc6be4761a35201462098632809f4af40d8808b0bce013c69080510ec1348631c863d1a411d860d892bd01164aac570405183624af404585e704aa096402883430e8644fc0a48ac680a30d0c04592ab0bce15d42b9872306562b84319874301ba03fc08187cb038207bc1cd8a1d15a20f4409383a91f624572027c31b257a06c404585e704b20d0c12a92ab01ca08842ba85910ae61c8c0178f170f121e1c3b0878100ee)) (q (ReplayFast.packedGroup 6 0x1cb4391872b0e3a11fa8c0c39b07a9156e5bf855b170d39a6396872b16cb026c04c81d6870704641c182e88f4b0b7c8d14525814a075a23fd0c5043d0f062928b10859f065c06540b1812a02c418d41b383824602058c1b10162025416782b303661e9402783c1170a39a423f923516fe079c0f787230e3a15745b290e125b21bfc1bd865b0ff21fd440f87d319521b345bb914516f548d604a82cf056606cc05883c1170a11fc5bf81e70e7e39a402787230e3a2db4330812f15ba33dc5bb8b41246a4384380867b0c9a41b291ac1b301620f0404a82cf05662e145b686611cd211fc5bf873f03ce04bc67b8b4115ba2ddc1e6923516a609748368f0725a61934859447fa2ce02c21e0c095059e0acc0d983c1170a39a451f8b7f024e0efc39f933c878311fc3d240b1812a0b3c15981b30e3a2e1c5c28e691cbe0f040589103258a2dfa058cb8707822e1439a8e5f016228fa95bc4ef09ee193433b529b87f60fd42765165a3b6087a87dd32309e126d699184f28ddf238424988d2859f06cc3d28095009e1c7459d90fb1452438494d9165162a0d8c45d88b90e461c741678b2b0dde49843828b21073a26d2167cb1506c607940f785330abe42243fc83a10eda2c248b081730bfe0b3a94dc1b321f628a459d80950e3a2cf458a81e5261a1ed43fe914122cb440c40751418e6a14e488250fb83662cec3d280950e3a2c541dc90db215e203a86dc36321b53b6e25384af09f62cca719c65b0d512b1e0e18ac6962f0d8c3ab47a5856a02523b1c12703b61cd432f8cf68c1b19ac32c455d81ba022c08143ff8d9214c40b590fa859f1cb43958273013a03640eb80fb02864592164c1490d0e079c32f82c501e64bc20d9d2fd08fe02547348095056e0b345898b17059e0b240d98b0d07fe1e920d9d2fd012a0adc1669141144a07bc58b8b1303ce22cc45882b11c66013c391871d21c21bbc382916b093a498432d808b1afa2c2c3fc87f5103e1f4c65481b3161d0ffe04a82b7059a2c5c58981e70e7a0b3c16486230c1a12746be85910ff21f8440f8edb161e14cc0f38661025e15748ae84e309c206ec1ff84a70ec630c48d9841316151e963d28b02a283025416682b7162e2c4c39e83bf024e4cf23d2c49d0f4938ce04a8e330e3a4bf48579140a46b17fc1385141812a0adc1668b13163239a424e931c979312645854add82961a141af9326959f081c1b6825695831a140a5836b86d61aaa455c65d19ed22a60ed8adc902b14ec40a47a583ce0dec3fc881f0e861e92452c4ad0efa1d723aac12119ed14de0a48687246904b629b92e4824b0dec342914082471ce45674095812a048c45588a71792013c3aa81b1231a4cc41a186690cde4a6c930871d215e2bec5758ae309264ada04ac123139a2bbc3aa812315c607940d8822115821c7431190af01162bec3a38125159a05241a690fd012a288c57581ef223504965e481b106ce06c48c68bc8812b039445488a5092615242b192bf227e1fd4092812d01294bde0ef83b507d54bae0ff8250a58308dc67c4ed78a6a3b5a94bc57f0b0a18ca8d3c1e50e82481429f83b711221ec46c3c7110fda361a5e4d1a71791447609383b52239469e091871d25d642bc4ac511d83b644741f54757825207941de85430eae44763d987b50eda1de48d350fb831e44746c34cf782921a1c3074bc9824627340918aff02462bec87d8bc9186a33dc94b51c3a31610ca67bc123009e1c8c38e88a71156438467b86ef0e0a0e744da926115d533de577853321120e7467b870102e6470a94bc12315c544ce25d8552a1f730d409190fb15c5286e1da839f143543ee51183b521b714ec8444bc982462bec61a81231791307e19e833b02a6086a5e4cae3160222561db889495cf07440814add824e0daa563c1d102012af6391872705c62af41a048958cbe4b12448c36323ae197c60f44b183ce0dec86e84b08eab048c4ac812325d512c639f8bc882e312c4284412382464b02095c1c90281048e38e92fd215e05c402787230e3a2b74091866f2695048e0d8817102460d0c8c64123809e4cfc57392f703ce12743a1856310021edc8eb88951122225c4498ab915ba4bdc0f381b1093a1d0c2b187f50a9208840b892fd01ca013c311808b0bd2463499883671a2e19a45638149257e048c095809524c22b6204ac3e30fa6035c89991570eb6015404a8754a0b3161c3194adda0b22b7285fc5e904b12b7655d812f25ee079c0d8849d0e86158c3fc876d02e22b740af5059868606c48c681709c7f04ec6fa4add82922b1c1b3918c8367188c3938be515ba033c0e881b295bb1cb439580fb0176066c05a9058959f079c0978535217d2b0e87d9104957b07241cd4171a5fa1c748578ac3186a2b0c97b81e7093a0dec3fb87ed0ff2207c0278acf21c205c437784a915cd1bbe391871d0cd61bfa254c60b0ddd05c656192f7268e2b1c0f381b1095212741bd87f9103e4bf40f7873d159e15fc2c2863301ba16342c5872d15763b6c55e815724de05c40b7867f020512a65618c3515864d1c5638e3f0e7a4bf4567857f0b0a18cc06e8723266a2aec86d84a9073a0ea455e933908260b8c94b848a8f47049c16f815f0f464a12567cac315ba2b3c99b8ac6a69f196c3075337a68e4cda9a6c1290c1d4d1e24e82c4958f2ad41608ac6a67f) (ReplayFast.packedGroup 6 0x1cfc0f390690d0a03cc94c44fb83ce16f42fa86330536169c2e887230c461c9c58783e307de25a4209850b235214140e49323073613ec4bf896f127625cc34383a30c1913ee304899c87df1cfc0f3854920d21a140a584fb0d56208c40d87fd0fce1dbc38b910509fa057c288864509a201540908109114a0fba587c60912ce267624e8590924b249416b8d1892f32c3c16b8b3292cb25944ce496992f20b044ca492596fe0afc59c4829905224945c282bf167524964b490c2905331644d044ab8956041c1794079905201e2179cd0f05e6249c1608924a62725fc97b893a9a330b0c5894d0f93d224b415f89d892fb0ed4306496592ca0b044be4c5992d2260255fc727266649824edc50b23be0744848848a895712ac4ed8107245e07d4255824b049e16f4058842b082618cc94b85ff05420db40ab93351cd2038a4edc42113b52af67dd900108b23f9a4edd1a906d912ae12784aa8f2f044c27644ab8496179c1a18107016221049aa82a1157a12ac1ea45ed906e483c27744ab81620a841ce810703ea1c74396872b0e464a1c2e8822104f2276c2108047018a023c7348099013e050c24586330bda1e5c8e28e3324d218342558f750d0a03cc4c947979e024c4c76a8fdb04c61e5c62c49db820e4d6491780b1054221040fa85e70e3a1cb43958723250e09e4215841f24c212042438d0f157e4d0c4ed936b1a3203cc31c916b12fe24ec234911ca6d7204c9b5866b260a0b5c51d4abd8162179c083884126aa0db40fa824b0e3a1cb43958723250e2af49b8922f26b20314930804726dd4dc63918e6902f60cb41cd53598022007c062535586da1c74396872b0e464a1c39382010bfe02749aa858f05c64bd40e49358a6df107c215536d882e01ba9a9cd1326a63dba9b5ce931c2a0c64801522f801648ba782cc1705dd346668c80f31e0926ae4d6834f1355041e0458106a66b1cb4395872706824ad60eb92dd25691e4602d8790855f0abc12d829ea5bb1cb4395811520c941fe391871d20fd48f60bd92dca38707cc06e81009e770cf4124834094c302949aa491d8c72408245ec91d11d60b0445e45838b061624319482d8e820faa083c1070bea48d4319810701fe02c414e80b7227617d441683f7082e298412c825503fe40ec013931b0c2e498425c91c29e6f3cdc17d8e9a9e3339b478c83031f41298607f80b715ce44ec3938a6104a207fc23f8827240129862f3872704960db479d9358905b03740d980ff0e46298424584310bce10ac9188407247a20b2594c2c116513e7e2e2841e9f3b3e7c31b8f9c9e7718c431780dd1e7601bc5309334a6c74bd419582549457116c70249db93b6049c51553579b720c1472c534ba2d24d2c9aa53398c9e0bb296fca2d26ad29861fc8a61259703742455059a0b22d4c1d48a3ea2d71cfc3a08b7e9fc30c0c6ef4a1f892a291227dc685143e13ea306c74125950cc606d806e820f02c40838fe125be01b423f81ff07ee1c8c393825906620cac07f913b086606cc05f80b7225a4bd4150839b07aa45ac20384b924c24d9487544b98e461c9c25c860ca2d716c48b54dd99b66389c1818dd8a5eb1c8c14b839726a94b7e12a8fe1820e0fdc05887270bce03fc5738fe103fe092c036847f225a0cf479d811d25bd3f86058827901ca041c2108f0504a20d0c40980ff017e2b9c89d85e70b8a0fdc393935906da080c79d92970c6603342ff82a11fc24d8c20f4fe1802e04dc177934307962f642328e7d06323f3279dc5c507ee18bc20b93349e0b3a847e585a525e929a62db8c68820f041c218478f94d20d941808f3a87df01dc017802d1b65041e21583f5016203fc05b8ae72276179c38e90af0e4e041c1a1825113c607fc8f79337067a44b49308111259a38cc1ac9338820f039411080b104f2041c1258e631efa3d9c682859f00aa07de0179078820f02c413c80e5102610ac1fa872715ce142c07f80bf0bce1c74396872b0e464a1c2e890af044209449ac836d04064cf48969335020e0b842ff862f0bfa0a84719839d07aa07dc8e484ab0e82275c5dc931d14b507de31c82c11a323a847f08edd1e0a3fc401781f707de015462c80970f1d4b36749830d1c2934463a092cc9027344c8008e931ede167c409824b1da9343e6888d1908b2343a9b4cf6b1efa11647ae536780d211fa9b2c4b30a114d8e896811d0a11480e901863d0c72406a97acd1925ea3a8252bc53b0a46295a9b0c1ed03c2079c4d6535f87aa0a829aecedd05523c128dcd1b91d3d4d6e7e683031e4d4d6612590a4a6af2e1c1e18a3e9e773cec31b8f3ca6ab17fc13b535382b238529a8c1ef017e03ea9a5c01d05dd4b963a192e4a55b070c956533d81b6054c037533986ae276e4ed8a028033006400a800b0422412c0374a2b945629024edc9eb0582276a4ebc9ff13ce0b044eb5337a3de209a8f5cbe523d54cd6101858f05ca44b251cc39f076a0edc51c4ae783862b9a4d7c1e503be07b44d7533193ce076c51e531d829640324dac64f13694c3610082a2a5fb1c8c38e8704a5b33f9c7dd84571ff906561da92f722da065291ac5bd0b8e0952719d2d9093a12545b14a2b94560b0452f44ab89561ecc8b5881f1c65468e0ef83b525ee45b40c55059876a0e7c51b4a618b024162516ca6105820ed41db8a2c94c30ed41db8a6088ff)))) (q (q (q (ReplayFast.packedGroup 6 0xa84416c5f5102718542c74767a1ce0e7c4ae89728ec30d3c07a44ab820e0bcc0f385910e7e02b4497896481eb0964129806108fd034605884ab069e164408382f303ce1d8424f837b0ff2207c3fb87ed0ff61d9c1b688410686204c06883cf0e7e1c8c38e80f50bea1c0c32d91e316ed03d683f80b081a3127c05c83430ab202b43918b1909522c542ad80d1073a0eac07a8b5300e205cc9b191d2902702e406083430e460b5c15f90e711720e741cf8b0902e6474c1cb9363010645a23b0c0b109560d0c08382f303ce164439f87230e3a0db444a83cf10262afc1bd87f9103e4bf42fa87030cb6478c3b087e690271c8c1a18895079e079c420873f0e3a25b41cf882d14ca42243d98813103e25ac16087050e06185432d84930a46478c4c4899b0fce44cc930496d879e1c8c38e8c9512da25ca64ac3cf0e461c744ae896da3a60a6c382489583ce1cfc44a897f1306197c8a0860b0a7232543fb87110fda1b9a44ac8950b0512ae1a18591020e0bcc39f80ad095625b41b6899d18c6343e24f8cd9824e079c39f92f3257e0e740a590c916ef1d84322499d85ae0afc4b18a2892b72ddc16b895a92db041c056859106860bcc0f3873f12cb25944b6899d157f12744bf499d85824c4c49d87b5024e40341da8779257525b60f3873f06f620043db931309f624d429d92ae89570d0c17981e70e7e12ac49282d7057e28a483a8b3c924b1cfc6319075163112ae1a182f303ce1cfc4b284ab126a41d44c148a98e8e43322c8c107105114460888f10869f041c414834f07bb0d7c17941258e7e04921a7c34f020e20a442085e707ba02c417985110b220a742fa861722ce1e4c9ac92010d56318c0938de31b520bec18a8dd10c9e37c2355c2d7057e28a41da81271bc51646058810707ba20a41a785111082179c11087270b224d248f786ab018202e40f893372096009c930833d01c64b72355c2f303c620a42e880b10f2622a463181270d5619148d4842519b122a60f180ad04f20b5c15f874114520ed497b81272346378c3d98def036e05a414b876d1b8e36a40ad85f103f6167c01791bc8b231c7488182f3105202b4391859118c6049c6f48793982e3c42355c7230e3a1a140a5815f0ede208c35586a90e7a196c37f8e5e8b23078c16b82bf0e822c14514868702924bdc09391a3264e1ecc0b3816b16561f9459b8edb0a39144617988410bce16f42e887170a2219143c985f50c66249431181e30c12164428886450e7e22a40f18b3316822afc3438149264e2db23c9c5d105e61c5c28886450bce16f4393896d23de055c83987930c664a5c2ff82a1133a06840fa499d8e5a1cac73480e3256925b6454849f058a2dda454c2d7057e2c1424f82c4869f041c497834e89f74bdc1f7c2c112650d3e08388290bce16f42e882f3069e0fbc45485f50c66185c8b384fb12d3104c8d448a987de0d3c08382f307ba16f42e888a90fce46a42108413019a4da2454c82913b61a140a5896912fe22a44af49698d0a3444448839d25fa160a1f7c3dd069e041c17988290442188c1f78716924b41cc3c9c62f082649321a7c10705e620a442085e707ba16f4058834f0e2e1e4c2fa86330c2e459c60b922f26b2087c9008251084a40b406f92da8f27041c05883dd10520bcc1a787170ba21e4c4bf896d12be1a1c0a488a991521ff638e91028f27041c05888290ba21ff40a4868713b622442c1907f124a25a21a7c9db0b7a17441108623133a0d3c14d8792933b079c4bf896d058a18e44ce434f83ce1c8c38e87fd0d0e0d3c448839d0e0a160a4c0c11d098d24be497898106be249a497c35706b224ba5bbcb77168133666f380f319b1318e51f8c598586289258ccb8705862c621a7c687069e18321f7c5d118c60fbc3f391a908263dbc24e849313111e4e2fa863306be188c3938c6307de1f9c7748fbd08264d9c7b38eb905521e4a4b7c96d0ffb1ff44b74b7785862c0a59dc739236524f61db83b51279276e3a0873d12fd25ae42882c11089256e15f8b048ffb0b044ad44ab8b060b04981893a87bb12ac38e910307ba041c05884ab105202e406083430ba21c5c39f81eb12d6191434286ab10461ff424f856292d716f439389db166647ac21084130c660334719896a9667239416188b093b716f439382d7057e22e48f5849f0842104c31980cd12d717d455e43dd820e0f741794813893a259a2c1c96b0582268a1eec1070e3a02c4255827907ba25fc587824f06861744311849d25fe182440943dd820e1c7405884ab1052210405c80c1049e0d0c2de85d104421cb439586230e4e0f7488187170bce0fbc3f389db0c66160c2ff85f523d61884150841b0a12068401380e30235276e393862f0826276c203842a961f440c38b44ab895625f638e856492f3182c58c496992be24cc4ad81df0d0e25f24b2c95f12ce24cc3a28963824e40340db91a289f713ec4b4868502962496454897f12761d0480648a985821cf449a88a90d5513ee4af89671266258c3a2931c895712ac08380b1105213ec38b48a58c8a1f9e4b4896289f70d0c11084fb05e51c5e492896489f721042de85f50c66169c30485d10c461c9c0f3873f09f6144432284130a16050c2c88717057e28fc47290fd157e2db238bc8b914522afc87e8b2a8b23128c2c8464592f20b0c15f8b768a23) (ReplayFast.packedGroup 6 0x340a083c201053d03461e1898280e7034408380b1031e20a417981bb041e0abc1e781e310820884393873f093e0dec3fc87f50fc2207c3f1835f058a256c1ff831d0ec2050c47388e316da19840978c7d0a661aa495f915d0e221a0c27184e1036e05140a380730b2e129c2ea8553100a2dec3a884370a25050e1af81e3093e1d841bd87f50fc61fe43f0873f05860ca45838661025e2b7429992bf0c8a13840a184a70aa61434588841302da2c2a18ec3cf0e7e078c24f837b0ff2207c1af83ff0dc6060413c872306ea05cc8e9839704020b74171831d0b060d7c39f812f22ba01c44bd82a6863b0d7c0f1837b0ff2207c3ce873f05ae0ca4330812f0d520c7418f915d078e1e6c3ca43ff8e461c743938703035a40fc32d84e923c61424322420f831e1ff410742c982963d848f1420f820e063c17981bb10521c5c10785911eae197c16492c507830edc49242c9820e02c40c782f303761c5c41480d1041e16447ab82c912b6197c39f81e30e460f248e985ff035a04843dd8b76841f1cfc0f1872305ae0b0c2518b1906f61fe43fb881f0fda0d7c32f83210d4e478c35487110652191431b86e7228a0f020ddc18f020e083c0dd82afa2ce1c5a0ddc0b1031e083c1e781070e3a24bc17980d10e46079c0dd897f055e25cc3b3839f211211ac23181ad0e06413c6b742af816221440f383cf0e3a20a44ed88410e4605cc1cb82af05c606b438187050242196c4b042af83ce276c4ad90850a6e154c3fc899b0a4644120ddc1070e3a02c40c780d1105224bc10783ff05e6276c9a3895b03ce0f3c39186230e4e12741bd87670fea257c3cc81ad0e0640fc090920f06824afc10381bb055d0ffe38e82f313b64d1c4ad83cf10821c8c0b991d3072e0804171849d035a1c14090882d22ba01c491a420f8e3a041c0c78829125e2c3c44a82f2831f034408382f3031e1aac107813b18c6049c3aa420f831e02c408383ff05e61aac107882912fa318c0938b3306be210438b916b0a4e2dec307849f25e5183e1ce860f20b1149e0f1852702d645643fc87f70eda1dd40b080eb03191aae107810705e620a40c7835f0e820afc51490a901d625d2107c10705e6063c10783ff05ae318c4be86aa8eab02bc69846ab90520d7c38b84a319b10ffe08382f3031e078c414820f01a20d7c355859125be1cd432f875518c6049c1ff87bb16f619148c8813b0cf234d45b647558e6a0d7c0f182bf1452049c98e8b1707fe19145959191166d1aae179882906be078c16b873d05862c64631865f0786049c3dd83ff0c8a2c448c8813b0cf234d419444a98a8644220c7c107031e24ec083882905e6343c4bf83b521b5063e083820f05e6063c49783ef024e12a44be87170a764b92254c3ef05e6049c49787fb1052276c0588727073a0ed41d4884512e225944bb866115ba1f9c0ab86ab0eaa1f5440e86a90c7a3ef4254475592ee15043ef84e1094e41b2355c7230e3a05fc3828703072e185483d460f8e464bf4650817f0c2a4484847926120bd063e08382f30ff620a44ed820f069e24bc32f818f12fe24ec96f8b17024e263c1ff87bb133646443f3418f8cbe1fec4ed83ef024e0f0c3558da91062063c0db815f0c1e361c3b543ef87de24d21bfc7a706fd13ee30586ec841f083c1ce8107016220a4179895b09f61d541e581e302920d4c4b78c63024e057c3b4879f254a0b7c921475589f6041c179882912b6083c1ce81e30eb625bc58c44fb820e0bcc4ad8829041e0e7405884fb07961fec0a4835312de24d43d1897089f7256c4ed84fb069d1aae30582c1106a151449944fb8d0e0d4c44887631269083e068810710520bcc4ad836d041e13ec17983530e461c74381865b0d564a9c63146ab83c60d4c35587410ea913ee068810710520bcc4ad836d041e13ec2c8875b8e6a1a1c1a988910ec6318a27dc1e302921a1c1a987230e3a0b5c39e8c63024e13ec58c934f0e0513ee1a983c3015e357a107c10712b60524414835307c21c8c4ed87fb09f64c4c4bf893b12ce1ecc3d783b50f42083c62d92a525660ab43ad82dd02ce0e5a27dc1071052256c3fd835313b61c8c38e85370f6613ec49a81270ec633dc1a7865b0e0525be34383530c1a17440a483531eea083c0388ace92b7256c4b74a4387520eac5214dd1807e03126e3c3c307fd065609381949b53151449a4d198296448a24bc4971729034608380d11a1f25f438b4c958c7a18e48134b3d8cbe1cd40f48359240a2bb48f14a65a6320c824cec3131c3925ee91a882c92eb0d7c3a0899c92db0db46f4496593b62104391871d0e0a1c0c32d866b12c31eec41687e70b8a46a2406c3290b07160c5b647fb83ca076c49a459196320afc59e4583857e2caa2adc977131e0b044b044b18bea185a255cde31e1a0c0472e44a992be25d4366897a869f160c4c140f58e7e158c8ee87fb03762032068c591069e041c058872705e621040f380d1190212ac1af80f5018202e424f837b09621fe43fb895b103e1fb48f793372096009c19f833d04264d2c170876109520f3c4b244a9893e156458c84a90ab624961d58b528ec30b5c15f90e7073e2c2207ac35f03ce1cfc056899d18c6249468780f489570d3c0688c81020e2104179859101621c9c25580c1017224bc44a83cf0ec247bc99b904b067e0cf4109934b12cb)) (q (ReplayFast.packedGroup 6 0x1b6c5cc85dd18fd1986661854d0a92153c5c6807b0cc22e5a687c54f0a9223d4479854d171a108c02189b7080d31fe32e8b96936f12bc4db91df0a0e1c8434b81c90c42163c2218520986f4984244848f087a074462d858e981707240e891cd0a412e4e6878c8296c3072c24185209697141c28281d10e4e123a4c8c54d0a96264258ec1c30aa126662a68b1d0a9626644c8cbb316e615440f982d713212c764cc8b4b0a9e104c2a58b6117260b0458e4b4b8aa2070c285871b0ac92cd61f88cb8933315242a5854f172235bc59a854d176246a45a58bc10942266406e848f0e4e1b9c28592ad26ce022c5538209186d301e6038c7f09be302a603c4d3180d38e6244848b0e4e37c60e8850c980f135c6034de38912122c39191929b53146428d8723233536460bf9130993b31e42318c9c990b113c2288c84993f327c2278c888db71b5c36d858e9b0f137c26e8c8486d71c540da81bd0e1e0daa6bcc0dd091d0fce02a83f3246e10326a3c0a70895309e38a81b5037a1c3c8334bf78e4e120428647cd81ba36123e3c00d24951d662df86930b1d1296234846d080e011c5fb440b808e027c06243f19a8e0fc465e8d790816462c5f9440b8996330c613804308462fcc649840b0f8e1f143ac87cd0f560fcc655924f1882025c64c9231013e12bc31e84a498df03840134c518e9a1592613c3f50ba2330c2a6854919662fcc0238431184e114464c9231013e314c25b84af082e009c48391d90aa207cc0624c2789e2309c1818c51062a04448378c6e9af311ac6594c0f89ba303a615c5f90b1d2ff62358bfc87e3320c65e8cc307e2119c2318bf3053a30ac18a8c7287e33504227861b0bf2326204bc54f0a96025c2f983f09adf153c2a5854d0a922ec42098b909abf15f430d4d598e9615926a0cd391a82351e2348cb29a8316bc65e4d399906118c6594d3589b232ca1f9c54b0a9a190c1f94d23813e009a68ec09d004d343e2328cbc894b153c2a68549094a039406291d9177133f604c809f20ad102e2a7854d081533ee089802699ef415490c4cf3805e032c062827901ca41e2678cd7d22de13f2673c743082133660f6919697ab16b45ea90b2996b199c336926099530f9c3488730989b02a46264c15801e305263ed033043d308e611831906063752631cd470606356262dc6970a1509d61c48274984736b41828e4e979345541754b87852e03225bbc64b0c921cc25a6c6d50735155e2ab87490d821b14333866d0b8649848554b398d1a1a2c2c748138c26204a59bc68f1667104c7de81d1091d2c662098430962317745884b178cde4522588c5e30d9d2c3e3a486fe9617348c1828d3880fb199c8a4407b8d1e142a000c07d000201ea4a0c357215120364a08a77129a0afc54b455b901a156a4a2c5c90e6125064a282d7058225024a2ca6f0586251256dc223046a3aea4aac4f724be13ba295c6630a563eba165c95515b60b5c1658aee92ab25dc4c782cd12a92b6e56d92e116d92bb61db873b1c96475a567c5f70c310b163d987af0f421e9c1628326953f19bc3834a898e321c8435e4a798e9a15a253ac5a70afa17dc57e85ea940f281c50a82c1141129862d7861692df0fdc4b74a3794122a6c1d88a8894631d0c39c8b868eb70af45e447518eb61d42516ca7905822a622cec5a50b391a0e30486828ff7078c3fd41718d2605c24efc73d22d5274e1a992a4936f1a4c93c49b38e9a42ba4d7c6d7265926ae369911093371a6c97449818b9a33ca4bdc151209125d61e691c692df17142c749659f8e365422d8fec92c311c42318d6692bf3eec49dc4711b1524ce6c58fe708b63eea492c5bd0c6520d67198835105908a67d38ebd045239ba48bc5a70c3523de020928a8ecf01843b348e78e461c9c28688e38392147244ac52f0a762e92428cd43089e350241ac2d311ee124c48b482d953e127492b481d85720b4c595479d85722c82119c79d046608fc1138ee08fff3dec1178eb88eb71d6c15c82d316711d463a88a948ffb27044dc82c1136d1f9e53e8a6b05822a0a31fc7430c7e10423aac755152d1f8623684531b051f7e24a8b968fab14dc57147a39ae239bc1428eea8f3b33ec67882291a3908ce75282331c7109161228cfd19cd1e6e5388a8f05822a8a3ccd0e51d4516762ce85971d551e462cc859f0b4a3f423b5c44f1da51d9e2e3821a8ec7003c6114761857a274a3adcb7f057a2c4a3aaca8b074628523a8caad058229d2395cd051cc6089c75c46e78c5e424496540cd89020332355c05500a63b3a353c65713011a8601c8cda8d0716742cd4645a5a20a346c8828b25a1183e4d78644852b3e447cc8fa71f5235c414a8e6e89c3183c2704645a6c24cc229bc53714460e8451b460f86c626aa2c8c011003e032a251ccb509460d8c4ef45838252499229bc3b907462b52293cfab0d423e9a289c51308c611447c245139f2a113c7c544e387ee0fd421544e194620d344d944a787f6004c1fa8025026e13ba251ccb5169910de2dd879087ff12748e443efa0da3a321e3c45b1ed101462e2805086f71cfc69e8ca886530abc51683c318c50c7e396872b0bfe09dc53080a103ad0c7694282c5836e0df2157c59105ae2c62107c3ef127506ee6cd84611fe5063e6bc8fb50ffe11d42388fb8828f0ed46fa414595da0c820a1cd6701d6) (ReplayFast.packedGroup 6 0x217c5dc860b109a1b8c48389090a962ec403a8547087a12041308b9317a216c45bb858e90bf15242a68bb90942264c06e860b0dc6152c5d880752596123c21e872304c22e4c66284e50a8a4a0c528484d8a92153431884a1132610546bc46d78db6163c21e851e8303152c2a68b7306c627da04bc565012e060434f84cb050719e403a4097812e01d40c0869f099621342a585490a9a2ec436989071212132c2a387050dae16b421e828314a21504639885f23ee0ea45ad485f89961ab2141c6d30e0a16b40ba85530c9a0a0c2c79261035207140e38945091d21362a585490a9a2ec436980750dfa1b5c5c985b1168612962528bfd19891b5e93e864d1b510fc60bf86df072d06062b280970a9a15244fc80970aca2eec2a585490a9a2ec403a818114a204bc1f88bbd0aa60a0c5e586d687e31b8c2a685650a92025c03a8bbb025e0604528854b1762132c1f887c50cf90fc603a854d0a9216c42d685a917720fc46468c13050632bc2668cc48f8b192c3269282830315342a4818116e91b5e2a68549120e24242a58bb10a8e1b4c65a8ca90e622d2435883491805060609481810a9a152448389090a962ec426587130a8e06e40da870f0dae2ef43698cb502760d5c5e58c030d621cc20cac35703291b5e32d8487878612a204bc097038a074424386d70ad2152c2a48bc30d1e3ef236bc09703a2132c03a869f08261eac8a58fbc8a2b10a49088430890f025c243850d0a2a122434b868f03aa151c03a8b770dad1eae2d885a908511b5e26580750cc215ec33d466187f201d42a18c368cbb01d4659846308d6320c5f985b11685145639084ff16c114360ea81d10a8e1cc4209850d0a2a1222243c09703a21c9c243850a8a8712d42d88b92887f252c2508aac87e7415c21f840d09620fca254c543232a12a220ec631083a123a04bc075012e123432e864d08262d2a32ec7270996104c97d44b587f216b46154097812e1236209848e87e318d465c409780ea025c2d885a9081a1204214409780ea0fc4326872717ca18bc31880970b1d103603a85ad0b6210fc1f9cca3089e32321f8c727169614242408c0a812f18bc3188727099600440ff9325080e15940ff863100ea152448a88b7118e12842098429109a10ac42f808b212a221c1a88209186501d603a8565133201d404b871b07e60fc42a7840d16be2e2c1608b1a881b153c66180750e9a1d2c1f8840d173a19745cd440d87e201d43a5874d1986153c2068b6905822c9221fc45308ca31e2206c54f0cba2d9c1608b2287e72c740df43f1812e03b638e871b1665025e66180ed1a82025c63f40ed80ea153c2a680ed0aa207cc5c784a1130903b60768075133235041f88d59253615948ec8551233e07040e281f3087a48ac847848f0a9a0fcc250890b22310fce2a68997132a24e4305854519890fc603a80ed1a8215342b2874b17422e8c250860b131a12349158cbc81db25f403accc301da31fc07680750a9a15241f983f1082613b45cf43f187e601d44cc854d0a922d2c5cf83f1087e4a221f8c9991a8201d40768429085615242a68b4b1212241c279840d0dae010459883f1091e1c9c5dc8659094204448c7899287e315342a480dd07e2264a206c04124c21224247843d01ba03842c785e101190fce0768075133235042a3854d0a920fec206842b07e6241c5cf84b7096a4984244848f087e145c0e281d5230e13da206c3fb00ea26646a0854d0a92104c20a8907173e12d4930858f087a415c59880dd081a0fc61618bb881db01d44cc8d410a9a15241fa80ed07e219842098417120e2e7c25b84b5080a009c930843f01be415a330c3f50a9a15241f98907173e12dc25a840524c2378c247843f18dd0fce25d84af11fa30da1f8c0ed07e2330c2a7854d0cc232e42108be119560fcc6494661884e32e2206c54d0a9221344c98413097630da076ccc31a82025e2658c0f080d01d64cc83f11a82153c2a68549171a23cc47a866117f2331c59a8097205e01d204bcbf9166a10842a785491a820fc44cc854d171a23cc47a866101da1b6c64f84bb0b1e324c5f08c9900aa10343e287ab012e114c62085fb1979327e29081c9193e141a076cbf90a9e152447a88f30a9a2e344cc83f11a8203b45c48cc7880a26dc64fc421197132260bc802681db0fc465c8d4117f2132c5a186610a9e152447a88f30a9a2e344cc8cc301da01d49208c8880eb15342a4854f171a434c2f092ad13de2a744c3807517c103b66a08bf90842132c5a186610a9e15242a68b8d0a0e4ab44c38be101da2fca644c4bd0976163c2218027181f01246074bf98a92153c4cc8cc317f22e2463fcd351905303e6078cb2980f2a742f48b9697f315242a7854d171a12bc2764b1f801a4922330c54f0a9223d4479854d171a26641f88d411a1e198425784f3008226dc2128c89193e11942338cc702162fe2330ccc31a820fc44cc8d0f0a9e152447a88f30a9a2e342a38b891972109463f86610a0e141460381c90386074c0a887590a42110c8c346618a9a15242a78b8d13322e246618d411a1e46a42148b470cc202240208a9d2142370c1048b1e8cc3330c6a089990a9e15245c483f11a1e10a463f854d171a46a45a384bb11ea23cc33081c90c4227bc6c3851f0886163c2ee8b971adf0d4c1b54c7f8a9e152447a88f30da6))) (q (q (ReplayFast.packedGroup 6 0x6f402d842518e906f661e8009090a088c0de448580120aa461e44819c4a3f2c26a901083d307940f4892a887b0d244ad441d893a2ba2206c2a901210c7624e8ce685bb16bc915420d808e0312048c091037b06f42b6856b03a7083413141bd9e2e06d43c1856f0fba098a0dcc599047e1e548a985d6836b30b478b41899382049c50a418186960b7c34386cb0302206c19041818f3e1e9c18e41798d1e14120b8c6710cd2163a094c1ef017e06aa04bc1e11fe901d604b80751a7226646ac85b10aa215940e0874d0252193427286748253147438c8564812f025c03a854f0a9a15245c68d410302074c20c817902e227bc2a785491712291409481bd0d7217a454e813b06b6300a0b8c54f0a9615245c8854d171a27bc0c481710392423a0c4c5490a9e23cc47a858f0a9a2e342a58b91095e41b45a385d10db6196c38782dd036a2e5c0c4881b0f3e274c0dc817f05be2d5a0dcc8f511e610320dac4af0a8e1a3c35c81bf179a072483585fd0a4105e66a080970a9e152c2a48b9111ea23cc2a68b8d03a6106436d81790d1e06d425788e3037d06d62a685490a9e025c5c681790d1e060452280750cb61c4c0dc81b50e1e2e2420e807d1732121c4f7441d8a9e152404b8b890a9a2e340bc868f03a610640c08a451a8223d4479854b172201d432d87130a8e06e40da870f0b1e27bc094813b1796304420e8b99215617d45ca863518251076254839d078a0ec45748b5704d232820bcc54d0a92153c04b8b8d1a8201d40bc841d039210f433d41bd8a9e15245c48b970a9a2e3432d8715036a06f4387934d06860b745a3907b20e510f632686490a1110766a080970a9e152c2a48b9111ea23cc2a68b8d03a6106436d843d0a421074006817900ea45cc224443d80ea05e46a086ac883b153c2a480971a82152c5c888f511e615345c681d308321b6c20d8075083a193425e858f004e110c28f441d812e153c2a585491722153420e8b8c82f3350404b854f0a9615245c888f511e615345c681d308321b6c20d84af02f2101428e817d82fa32220bcc54d0a92153c04b8b8d0a962e4425781d3083623d44798433087a05f40bc8027008213ba21ec54d0a92153c04b8b8d0a962e44257841d9a8223d447981d30832103636d851c86d700fc69141d3812e06046a0807503a6153c2a4854b172215345c688f311ea10345c491a9168e291432d8715036a06f438789ef06d60b749a68b96881b10144db436b8a92153c2a68b8d23522d1c4f782dd148a152c5c8868f00f6477c0a88b8902520dac60186b90a290dae024813885bb0d345b141d39a82025c2a7854b0a922e4447a88f30302291421482dd0db610ac038854d171a46a45a385d100ea27bc20681d30d1e309c5cb41d38a9e15244f785d1148a15345c6854b1722151c28591df038607440e98b8902520dac5cb86b920d623dc601440d86a60d4460342dd8a9e15242a68b8d23522d1c2e8854b17221a5c2ee91df13de2e5c5c481291add0a0e2c2867c830306046a0854f0a92025c47a88f30a9a2e342a58b910506011c2039145136e106436d428380ea0604827854f0a92025c2a58b911a8223d4479854d171a1c4c0dc81b50e1e4a0414190d30db6451425242838f8a05d447a88f301da15f434b8282830301d404b854f0a9615245c887c502ea350447a88f30a9a2e340c08b9301da15f416e903f21a50b7637e8260850706b414186fd16ae0f2430f42838c12196c0d69281073a1bf44f78b6317321ba441588330f4e1edc1be83eb05ba0d0c1a6833d168d060603a80970a9e152c2a48b910f8a05d46a0854f0a92025c47a88f30a962e4403a8b93190a03b42be9097193903b636d84b50a3d025e04b80ed1a8215341418549120e24242068181012e1c745dc84a1132603748fd4283881a025c3a5871900ea0a0c8cf8551087a0704130851d09ca2e4a141c0970e961d34141440d812e152c2a68549081a03b45d8440d932203b404b43f383e615420c0c09707e61d2c3a6841d081a15342a58bb3176a2dcc5db80750cb61c5438789f7030212042e886a5104a1edc8eb44818c7a32e21f9c549083a152c04b871b0e3a01d4326854d07e62ec220ec0750c9a025c38e8719083a47dc28e92830382072432e855100ea19ac2a6854902e22ef4528854507860f54639441d89122d8482b440d812e01d4326871d0e360fce2098df1091d025e1f9841307e601d404b864d1695025e2a585650a921074487890d07e6025c5d2848124c2123c0e8840d00ea2d2c62d84e5096a2e4a240c7ab00e910362b285490a961074486890f07e601d420684811c72122432692608903104c1f9441d87e610742098de2883b0fcc2b2809700ea151c2a4841d03960754242848316ee143439086970a3a12bc47e8660883b0fcc20e8723091910761f9841d07f2159404b80750a8e15242408413091e239c257851711fa150c36b44818c9a14740e481cd17ee2dda1f9c565012e01d42a5854d0a922ec44848907173e0fcc5de866b0da619cc930919d087a163c2408415091d12062a4854d0aca24244838097173e01d41f98bbd0ce619ac2a58bb10da649848ce843d0b1e151c0e581d50906147494384e508510fce2b2854d0a922ee43718097173e152c5d880750942264c06e84811b5213941f944818aca025c2a4854d173e) (ReplayFast.packedGroup 6 0x480c01490011d26200c146803d189500a6212920311ee000c2cb88f508ca3a8476e803d0b721754002880b1b321e2c01492d31e2d001e1408006800b2f4c8a9907c8007000c2118fca8007108c00180050526390c2118d770053080403183f7007e3472002c003084600a41008e7b000a114c73c402991ea23dc31b88e30b2616e42ea88050fba413400384231de9001e15485f124e6001c1314005884639ec03183f706d64a32001c8f70c6e164c47a8423051a000c78b878520a617542dc8ec6800700e41fb8063084623d447b8029007e0a3431b8593000a3b146ff85b911e617540138805013a1f7477982a90005001601c83f700c6108c47a88f700520a3431b80051b7e23cc1b584531d8523ce01f8201114e41441504005851a18dc21185b917a62014826800508a60aa44798201114e372c83782a091e700fc03183f706d6009c04e8ef080530a342c9890720fa3c5c6a68d75005216e45e98805209a001422982a91ae623cc6a849078c6e164c3c290530baa16e4762846d1a9923de21184250952108c212806307ee00fc47b8027120e406c2328ffe920f08047df8ec91fa23bdc31c82a9117123de04f88e791ee3efc4738fd091ef23dc473844f1fed23de80484591fd512a62548da1095223dc6c748e788ca239a21ec43d05e523f6496835712fd23de25484651af523d621289ca91e70804054802691cf114c7db48e388463b1a463c691068112ee56392950975207640e8b0d057a2db20fdc1110082080c03183f7248a02340cf81a303f5221e14c91ca8fe336dc17e8e5685771fc444382bb057225fa443c96705a22c5242fc4651ef9213606e80d9089112ee1fb84190826163c34984bf0a1247cc01384bb196e02aa3e1c7c31d7112fe1fb841902a212fa04cc09920ad12fe28484bf0b1d20ce11c8ada8f573e642278f9288b7116c3d5482588c624ea401cfff01263b523f0c2a7013a0a8222dc44f08b6362a3d5cfe708ce360a3c3c44120ad1e067b7863d1ef5090e12182351d3d1dce0a5816323f11d964d9808c8e4b1a3c28446298c524c0238ac69b260d0dde1bb8e848e27104c6bc470f8dba0e6a36bc4751e711a5e18183150632374a33ac67506020c4c79146759bf20bec6f0437f8a8a341c30f86090ee60dfc150461f82d20ec40c8456f8a62200a141c57505051296252894f05ae2a6a252c2d305aa260a206ccb1081a32ec2348ca4881b309430f802b094a31b400483e50ade1bf41e9829d04462fc401a840d00b6014c648842317bd15be2b78cc08c7713ac09d44a58c76129460682fd247e313a330ca39148628ca31dc4a5181a0c5c66044a5984a0f941f391ab164d103613c8009094a103461f461f8c3e32ec1fe86610cea2fc431d8be68ceb11c46584661984a300462782fb18d919762d386168c770f9414e92268c3f11bc65845d7839a069a2b7c3e507ce0c641818c0d2356313a2b6c5770c2d15362d6861a8a9316c420345038a06107a116c1ef035107e602a822d0b7601dc92881f88a8f010467d40d581aa27fc24a89ee81ab124c06a45439d3a1374751452586e60cfa1bec71106f913ee39b84fa8a2f15cc2bf867c83030eac0c0450d84de028429245018d221b1227cc4f921363a2227cc45508ce39e2254c4a908ce11cc80444a99fa211b47df448d8e4e1d9c19f44878bf2112a242c5890af6187a1e3c3c71ac2359c2278d64878f0f1c7ad84551eb10f1e23383c687b7119481543a5837a4c321bbcc231e520c0470342db8a02075a16cc5a703fa185a12fc0bf0361096e84f846d08ca35da105c20b0fc23f9c2308d8a841740046cc84551fe107f62be85750bd507ee8f98100837b16242bd86168167161c2bc861680b30f9c0a7906500af1a4419e402b801207f40598bdb045a014c0de84f9188e00ac6458057187a17c4242805904f2306c2cf802f1e2e1e0c3ee904d03f60b7c10541fd837a13e46238057090a00ac64583e507ce321c31b8b0905be2c12059c0b300ae12141f2825b049e07f4536425b983606f427c8c4705ea31720fec057037a13e4623848507ce0b7c53541bd80ae016401580ad054502ce00482231835015e02b8bed07ca491c63b802b08c2322a02bc0ad16b213e46358057183501660158c8b07ca01646ce922918ee11845f640598056322c61e84850502016463583e7156a0f9455b80b305be311a059c72507ca1c7c91f86ff07a501661f28ab715721c9438f839d074a0ddc5628c47247e1c02015c3e5005601648a18c3d090a09f455c839f156d024e2dc85d480b3306c01583e500b230f42fd8277003a015c1f283e705d1016660d839d04b60a7c05684f900af0bec623402b801231ac2528c3d090a015c5ed8053045a07f413c829d17da00ac0488c1a80af31ac2528485187a00241f3805700b2306c111827b14c62ae455a824f18ba0d344e34059894a002413c829d17da306c0498035090d015e63584a5090a30f40048207179e0f6c643822f091a07f413c829d17da306c1298093006a41f41a181bd0f061e243c3805900ae1f743b2878104be12a416c82db016618ec0ef816917fd12a60778c7a83fb31ac60d8c19191e2fac1f283e7235607f2246c009190e08bc63584a5090a30f42468bed053a306c13d8a62894b0a648a1448d815a0024643822f03aa071c080880c890f)) (q (ReplayFast.packedGroup 6 0x1f3450a41658ffa10241fb86910d1e2ce43f384450ba9045e2528ab281af0d5c1a48a7c80a300a44c088f500061094031880d036212d406b87270e3a17d40288f9f0f9a12ea06bc98111ea12d406b898111ea2034043802913661d443fe81e7036202fc3e68d8509322b1c94a81ef00e206ac0d3812103f6045c1a091d706ae1f9c0b287b28933033c0f7840907ee2a5c5378881151a18ac8f98499167614d48d88a8e81af260447a84b5140e00a44c088f5101a26cc3a8853d0ffa079c212807101ae0ef48eb8357024e1ecc3da876d0ef233240ad40d7901a26cc3a8853d0ffa2a5c53783c3024e035c361865b210d035e39c81e708120d0c8878a910826035c54644bb901a26cc3a88a070a7a1ff40f386090d8a1af41a1865b09762a5c1e19086897714f449f83bd195a1ec225aca7b15660b0454d41178052260447a880d13661d443fe81e700061094031807108121724348868f0d16107c3f383690baa045c36184b5088b058c1ab888082af17d42fb87308053260447a8781152e0dcc3c0898111ea01c42048ab102ae270422283630ee62a94014899b07e6242a014c98111ea055c3c089c1088a2ac444480870052000c211806300e2102454b83630ee62a9420981b10c2a184c20c84bb06e2417c1e3462d904a257c2358d7681af035c316930e82af26040ab4099910220ec15f887a805302644c0878111ea2ac44c0878111ea00a40018981249e1e0447a8a77152e0d8c1b987c2925b15cc5ee4781930223d45168373130223d43fe842506be1e02495c5a5121912a60f381db0ea24764503441988321a6c99242d589520b54169892691fb193433e48f7861e0c1c7d548f385a625da408d305026226c2168c2d11381160e5568aa31382160c50a47c7a2c607bc0eb8101016a412a3c8c6910ecb1d2436245438a8636ca1edd14906e50f06737828b1ae10b6e9768958843315d410c409980c643fa001c4252406026400183c106d1000e04582f301161d941e0809905b6000c21188a507b60db23c3c2bf14510f6e0a882cb07b6044c408855a8ecb022c1e080990686102403882f312b61d940b1c6890296058c89543c181320b6c0018343081201c42ab83c101160d9c452882905e61dcc3b2c1e503c625fa1e0c09905b6000c2ab88f50686018c204807113822a9422283c10ee62ac22abc715023a41b21e0c14f0d220f041a0814b023a41b4552444583ca2a5a1e0c14f001e0d0c03886910eca2a5c3a883410e8e0b8489c839f15150b6e124898082af23d44064117a0ae037440640998132109421181172406217c1218e3c822f022c04c842310520bcc1af885e81331114212881905b61e4404483c102ae43ac04c8557023a045c3e345578f2223cc3c38423011613bc2ad409980c60fdc013836b0131055e16d892b0f22109434786c50e9a104c47983c10116480c2ab8157096612f45c58ba9213a3fa45d348f38f22108c045878705e620460978e251c2a1194700415787821e44044842505b62fd440c90b7088a018c1fb8027017248e40ab874d19510f06211885f084a480c408874d078120465fa8819216e32a414943c1884a1e4404584230112480c1e083f700c6111401387170aae0a8c05488fd093e2af22abc2b525510f063c3842508461e44045920305b611141e0811d022e015c42f829385260d2447b43c18d86480c5fa923b1032196c85b83f7059643ac91c82f30d2232a40a785570e9a015c38b82e110be23f41ab82af16a60f0436591ad09de2db23c3c8110f22022421286c3242e1e44045808905b6109440c86c3088a018c3c388f318a2055a3c3c5cd07ee007409e81710f0e107c495d06d247123ce1fb80270266156a408c79101120b6c265813d022204343e3c05724711e464c082da85a324b416889e88953248c4dc82d713810b6e1fb84450006007400788f3084a094c47a842305b5120e25982ca888b07fc011800285b7480c724885e859705443924157884a206485b86c307ee022c640825303ea48ec2e68bf5059605c416d878721d611140ab86072472029c8f44157a47602940ab81d6888b0284051860685b710941298c8107ee0b2c04580890846018c0138bf503ea031425481d105b643ac1edc68f26c90b6e241818e859710941298c8101160224211806307ee0b2c0e882db004e0314222848307b62af2222d0eb0d1e142425e8447031d0b6e12982db01be43aa165c25317ea07d4640844505960fdc01384a980b248e2222c2531032415c87582db018a063a16dc1f504a612a416d42cb8f8e027c05482a31a6e0b2c4a882f30e2e160c51142db84a62fd491d90b7082624ac0c78445014e028c16d851c89532fd40fa87910d8a1c743c390eb125612a40c788110c7a02a41518d3712b2127c57d478781be1e1a3c8c691247116763c8859d1d06164c74049398cce19b42c7492ba4762d940abc15724710f6e09d80c5265212a41ed863d11fa03bc694830d1a7d243601e913d0801217e7b7885f1eb9242e045807100522ac45568ab31506079c343814906a6197c978490783e6040247bc34513d123ce348913691c7263c55182d116d9201616a82d7151d200e7d88f9c8bab2a9453982c11521165e347869b06dd0a4e4f0835716810a0671284df203d098e30183968053022c4e0400391ee000c2cb88f5084a) (ReplayFast.packedGroup 6 0x77c0b5472f83fe15ec2c4872f0c2e3afa397c2010e5e4a4c0944737840607fc100839507261c8495546ef818615ba118c2311c6d1bb66dc82f71cb119d65a683d08773211442183a310710e861d0886b0746223a1d0c3a1077221ba1d7c89311de0ebc4664579914e23941d088d0825304a444688b9059a22c22b7c2010f450a2e13d828b1a9d0e962bd85890c3505ae10082a1053e1824056856e82530e9443686ef02d60fdc45783cf025222c41cf82030a633ebc73883031e3904a60b583a510da1bb40b583a510da0f3c45c88b10a4622d40ba81290edd0e9633a816b07ee0e9445743f7840608041e590de874b22c41da81df11721d1439b83eb0f6a1de4871853b116e22c445c87450e6e05a48d1816b0e9602bc857883e82d71bbc45888bf074a21b41de87810f6a1ebc3bc87a702d622d40bf88af07aa1fcc3d48121060a15e20b5c8b102d614c41fb88568f5322c41de81df02d2062c05681068e6f22c41ab8856874b22c445c83a5017e1dba377c8b90dde22fc32d88b10b1a080c2bd81ff0cee0edc39b88b70e9a47c443687810f5e1ec43d387ed0f5222d40bf88af0ad21fcc16f81c3118e22b23d4c531039d1cde45888bf076e196c39b886d0ee622bc36587810f621fb429c90b48f0322c48eb88568ee7080c10083c900351cde45888bf076e14f484346ef91721cdc436878107961bf4457816911621bbc3a288570ee602b498647818e6e21b4101820121be22bc0b488b90dde22c43a2829f015a215c3b9c8b103be049c0c587750f62267a39bc8b911621cdc3b7c2d7107d1cde1e786ea8ddf22c41018201073a437c1cf88ae8ddb459c45b46eb817e041a1bec1bd05410c9e1be83268ceb049c42b4579840619d473b417f82fe15e2364c69106d11aa6170839a8d1b004c63280bb22c517562e1824d218d162e1cb83930c061f2a2c3d30924b247e22c0c68d0b9d15e610182010dbe0e6a227d359020d0aee15d880c85ab238c40288f3128d0b4616a82d084eb168420040b3852e09d2009c0b3089e004a2b0c7230e05143e348833e89f71c8438144e3a4ce3e5c7c684571f5913560f392be894f052c936444f85660b3445d43fba6161ea21fcc0dd09210fde1de91bb22da475a1fac6910d81073e364873b0dd5057613d828b1aa504fe0e7873081eb08d41158e36804b1a4419d401b82e60e4a009c3f507f2158400984a700363f1c7f6844f1ff9006e3e1858b0af2161c2c0801b017e227c8ec85231145006e3e180ad09c601c41fa83fb003614e429185331226212c47d849f03d613b433784fb10ba0d7c07a401b8f86006c427884b22ce14b442a401b8f86006c3c0802522061bbc059871b0e9a4a6c5f28903120a2cf447c4025923614b4487401b8f86138c03883f507f20fec8b3890f0a521dcc27684ef0cb619bc090891900362184110884903c605741af876f10461aa42cc890d1f66143c7e24021893e07ac8a34013804a0fd400983fb07ee1cdc1fb856109c600940108013027e135443a87ad094e02b4062808b0f56216c44186ed0baa049c1ad89050a8a254a3d6c3150626389a253c3f507f21a1a1fbc3f507f2129c34385790b1619ec271802107ea004c1fb83f9018a4b2c4d992d9011620d23d5c3f507f21dfe3d58f888d0f25943438fb308be35da39bc13709e51bbe2c5857923e219da376c013004a04fc2c584d5113621d442d83cb024e0bbc6ec46cd9eba0bd4793456187f23a2c1fa85611cf9024601a80908d0f115c2388d828c57420c11192c08c3f169478b456188ae3a722a7cea30b4230ba27dc5390a46247c412891089ab0fd41fd8435a1ca3f3471384d520250f7e35f83b18e421c02059c84101660fdc1fc92ca816702cc47883b1104a23721d8c3b10dde234c47088b30a461b343e987f51a4223a21d8c841016645e447840b391d20ec443986e311662104059877f017e0adc44b43b1876210d41ef88e8886b23840f087390a8a22cc1fc83fb11a61bbc20887f50fee1f4c3ba87ed0d9a455c46e8d91119e187c23086ec87bf22cc1fb83f909f50ec645983f707f20fec1ef83b1119e364421a88d311d213ee16192cb108d10d646e8545116610d42b087ef0fae1b3424a88e887bf23a445983f707f20b0c42383df2596234a1efc8b30586211c31587370a8a0fe41fd854f0f5a23746c888cf09f620ac1ef8687136623b23bfc3f507f2063a34bc6970ce90876199821c87c305241f0877f237521261fb83fb0292052c4648c31121120ee75483011e8520ce6318d9e904b0fe41fd8c568fff367c0758d1e8d0f0fdc1fd86870d0a230c61888d88ddb0ec437647e78392070c0d444d3a01e3f1c26990188f9b135471047c382ea46923c0c53f0a52244a3b9c773017e240444d82cd11a91dce42488d505ae24022eac3f707f605240a588c5186223e229ac3151ca512ee4f8883702320502254d2a31d1d12967bb8e9b060e3e8217ec2fd062a19d217ec2fd1b760bfc6d342fd85fa0c5c72d44999f76400c26f8e14888b28b455843778a4614ec2998a4883f7180c1c4827682cb20cc82187fe80a3308c1bb4029911221ec1608880800700a44c088f500061094038840900a21d2440681b11366185430987fd0ea212a40b286c506d20d0c20c85d5029647943b4876d0fb61fe427e870d227e4414416849d0a76))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1665fa805890972fd4938484997ea2d92423cbf516ed21165fa8c7c90872fd453a484197ea32a241fcbf524e920f65fa928690732fd48aa483597ea475208dcbf5023520ae5fa9062904f2fd4862457997ea15e2412cbf515f9152e5fa854a90472fd4835482197ea41823efcbf520611cc65fa873083af2fd40eb46518afe19441a08f3b222d0936030824d22290ffe1ff87de90271e14406d053131520262bb85ea900b1ae41b947f385e604bc2ad47ef801646823f5c04124891a262e0841e868b010409b42c58d120d1416f82c507d513560a584d486f7079c1af837a8faf16142bb861a8f8f002c60e47c3a6ae0c647f047b9801a3f523dac03f23050ffe2ac83fe815f1cec2a280af03291ebe29c8cd88f57139c91646938d26054428347a98b521ae45ec47a78b4e18623d1c4b7026613ba033c06b00cd1e862f185dd07891e06054860504e51de6918844b0c021c121fac74907e90c1673b83051c991dce0708026837f1274454412b895e04ac0df40c7813a031a3b7c2390b3200bc02a80f310122f5a3acc4e9243d1a4e28291a90d260bb23a1c5af211512b608484ac859f026c1674741879e06b22edc0490226139c09e45d98bb615ac2ec47378b8a25120a2c359028a4812009c0130f8d1cbe00989388e13004c40945478026151a0b8c01302e103b600980ec86d7004c1b546db80261b6a377c0130eb105f6009817c8dd7004c8b146e780262c42367c01316711aa600991368d17004c65a467f802645a2310c0132479006600980188c3f004c93040fd802603f22e4c0132401163e00991f28b1b004c896457980261c222b7c0130f71152e00990aa8a07004c41041af802606ba242c0130d9d113e009904a87c7004c31043e1802619fa013c013004d0f16009858e864f1ecc3d787a10f4e0c9a1ddcb0b1a950ee61e48136875f05041ea43a381d2107a09fc1cd027d0c7610181ff118d02662bb831c8053026401442fd873a0bf2155c74105550a2e04e828a8413163410443a1a522006a0b5c58d02d50dfe0bb86a886fb00f430f41ed8b92140a0f4c1ed03d101f6345807c86f31d1c51840b3813a02ca03ac075194d0c762bf89b4855b1b9c6bc42ab86c64c720cac1e503290a2e97a934484bb0d8c68842098d2a4cda0c8c73b112105fe1af91a682e70d5c88e416b8d2a209a0b3c5411129041e1cf8a42818703849b6401f8b1a15ec35c86768037006c04b801f0dd605fa00dc01b040204a4156825d1c82025c00f86eb0af6162430d837c812f04a406182bf012d030e4b581288037030c10182010036437c0838167056e04a20b3c0c30406080400d90df0af1041e447839f1125030e06186eb003d03a606e90568187030c1cf80c30406080400d90df02520afc42140c38252211404bc2c311c9007e00f831d10e1007e00f844f003645e404b409982520ae4104401f8186080c100801b21be007c0088099107a0ee43774099812e164404c91c31132080c100801b21be223c094857b0b12186c45380e9092a227429787ea8133006c2c882030402437c04c88cd074215ba061c0c3057e04a2074c74b2299030e072844f0406080400d90df119a007c00880c30132224a04bc0970406080400d90df01d221c41d488cc81d3025c10182010036437c074839f10dd03a61da8097812e03a446081290582232a074c2030402006c86f872f0515025e0948173012e059c156837906fd025e0b381290556080c0ff871502520f8c0c8809711ae23943a1849d01d2216204bc16b063a1d1c08380ad012d0c761d78128832304a40c8853b075d064629d887082d7059c0bf827d04f605aa0bfc12902fe224a0b3c12902ce05ce46f82c11229059e1568167020e02b40b9887111ca05a40f0853b063a1fdc3ba83a9032105ce056812902e60e8c1d7c2c110ed05ce3a38129058221dc0b4853b012d059e0b982030402006c86f889307423b94720802300220c0409b8166855b080c100801b21be0a2e46682030402006c86f8129058223420b9c2030402006c86f83af040205cc1d68e4104f21644145417382520acc4384099875a15ba00dc129013205cc12e801b04f2080424282ad1dd905ce0b98099075f04a415988cc8727118c7c642ad8402026400d812904ba0a34720417382e60ab21bec28d1dd905ce1018201072605cc04c82790b210ab600d856f0131006e156809904f2080c10083bb078a0ebc00d8870855b026409482b311dd026604c837d025205fe16088a682d704a40ff82011c820aa47184167825207fc1008dc9055236f204cc09904060804477889302d61dbc466817f07261cdc3b988db02ce23042a5852d10e204a401181ff0022216409b81db024e0f841568dbc8edf080c0ff872f11821dbc1b380248edf23bc094858d0af607fc10088eb0cee197c76082a91ddd1cbe16f837f8252080c0ff82011dca0aa4758416b9126041c477816b108a02fc1e1887082d723bc0b583ab119905ae07281070ee64d6204cc09911020824094409982520ae40b5888b10f221fc04c8107015a1cec05f886703be0dfa1bec20106f905ae0b5888b02520ae4477416b840608041c9817302d61cbc1db88708e5f0f0c0b54209857a23920b5c1290ede1cbc104816b10f11dbe39b812911820ae443e416b840608041c9817302fe220444288670e76) (ReplayFast.packedGroup 6 0x343211ec23d048e33aa48acf551cba08fc68044df89be135c7c346ef8e421bba33ac67507b1089611d822519f1209e004882692270b8c1b44217842e0b84013491182fa146a055c1c90156113a487c5230a762842346c01b0d1a06a2482c539120921ee2628434872b0e640bb887b072921461f3844f004e075c08c83408d9305f46a344f989f2214469f435195360d445a246bd8d921af2486c9bf152a0d34540490b8a7614cc5064909954e14bc50949058a8a284a1aec35b06aa0d744f544b382a212ca428c4f910a1240e4b08f7108ce35aa260c4c1028124061f281d691db19bc20348c18fbe046c279476b9db21dac76548b58036009a44bc9b906b2270a34ec5bf0d3922362c7929e856703e4159483d916a22341878e1c8dbb237419e42b591ba0d02027c04f05691a0e30383c482bb057412844b38966141a25fd26b097e25ea1f0c6dd0db21e8218dc83d21290ac60409126809f013c15842cd881a1cc2159c0f70fbe0f82098c12f026226a213ec5a10b4a1a0c757427b87361b64476415d8b862112058c1570c35013e15982790162013c2d38c5502b902c602780b10566493c2d3827d04f2187487086f51202103441282cd04f502c6027827904fa0acc73580b10636493c2d385d1073a423430e861b0df642bc20681570d02097444b42cf808a0b3a44bc0e91c664c44780485982263c42159c2b320891f2e22b8ff08567013c2f482b2856f1f2c72242b384f2216413c80b104f24b4c3c082b7112e03a47198493093a0aca424c7270e3a1b02377c6070ddd204636c839a8dbf1c8436f480f8d9e1af2166c8c106350ace1598b20856f203c16682b716251b7e30388dc8c331b7c96b4349881a240a147c5ad04321862027c28f009d032e42480ca851b250c1a4892284e3049c6e3426fa1da087a07dc1c703aa03ea059d305102227ca027c2b1009e09c414680b304fa09e412a82591a6e1bd437d826e910f1c841c28340851b0ad4158827118ca013c146929f03de075444348cb904e2112460c29306920d5c465488784fa09e412a8d37108a187437a86fb104d0a3613c82b1009e09c415a827d07b20f441f286d518ca0a345a6438790ae063a146c27d04f2095469b86fb0fae209c5f44271809e0ad4158825504b202cc9698207001207fc13e82790dea1bec413826f043e4594005801501b607bc0cd88c084df081c004833306ce02c439840b3809e09e4034c61d25a5013e034804f208901a6034804f04f21e0410082b5056209f4056809d016648a49a2826f079a095412c82711202084419987310e961be48b880e9086210cc875804720da009c2ed828c84e348e42184069856a09e413e82b100d203fc9a280b307ce095412c833306ce1cc41f9874e80d30ac412a82b500d209e413e83d917c6319494f81ef262e15f442240698562095413c87cb0afa09f41c39229056a087c034883e809f0ac413e82790bf6221c8a18271002a0e2462a861d0ae6013c37d825504b21cc4199821e92072374398469787a60b8c34b48d58e320e6a2a1ce6711aa37ba146c27d073a43ac2599203051a150a480c749108123f63b18f1091f714f488748f9869a2a1a349d0850d2523d608f802691e717dc36c83c490e7376443992c91d4523c626f8d9a919b2cfc4668b8091df079c49348ed8dba0f12475c12f11d3198c71348e582363622471ca2b1c250f5e6948d3308b234b21c3c38703360f5a470c4df09ba3f1a46ec6990d2a0f1246bc49d11ad236e0b886e491b3180439848d7893e4b3a46ac3011e290a061408fca91a71ac435b87308a872eb45268ba921322e9a146c543051a405c80f84dd1c4909fe2fd83c482bb05746a2827f1c8d2346097816084f73ba413d8e62919f1bd437d8730919b0d4c4f348cb856e2c0a464c1c703aa040a1d6ca3f075a2d4a310c01b0c420e6235fc6cf0d7d149e2938f50918f02742c5826e814f029c62948c5a0be063a10ec5cb0439230e103800910720cdc0ab83c49183081c00481d7089e211245fc7490e0122ee3a381949173072c0e281a8916f092c86c48b5911a36c2459c691229122b62d386bb21b10b9e17383c490ff21fc7d0454b8d9e152a148c7490d810a2637b884684fb22b4148827d05123a82147c2b501160ac213ec8ad04fa0a24147924f1c8d22b67378289851e22b4927828d05123ea2456c289115922c6195923886230c4473b48af90720f12456c27b1dd50f06413821e851f0a3c1e048a78222009a451c5b109ca23f244fc89f025e04c4490489f9252049c49b489b8e921bfe24286fe912f40041468e92912b05f428e4893838e075408048918db61462447c30d06223a8a446c30d06223a6a445d1f7248d0f8e1f18506910b398c1118eb891073a4c80183031e5d220673082231d6d08ae11582351c6921fe18c8df290fb0c647d5487b90720bb2226c601089921e636d851e87230e4413b4875854606c2439cdd910e30c641808f3e90df05ec0bb8026907f20fc8ed486d829e047a34bd28f07290c1634b83051b5504b609783570e8e0ed4096486b870220da430c06900ca075a42ec11d0cae30e220ec4950839216e05281d690b347641f980c890af112422386010a39019e5fa806690ab2fd48c147b597ea1ed239bcbf50e6d213e5fa8bc882af2fd40ab401397ea004a286cbf50a19)) (q (ReplayFast.packedGroup 6 0xa4c1a8860b0c7d017601b8217012217e450d8343005217742d382910cb900de01b9329006e286c048837306d21aec35983e711b20aec56381b1054602a449940379436004c02e8f6f01220aec84685f9109a361432e86e300521a7c00986b90f42021c320828d03da39ec6a18e9b0b4200dc332881704e907b600981ed1f860c0c18c8f25248a37fa0f6c6e30d3e16940f687bd0fb219946c98471200d0a36265813b093101761b989031eb5004e02e801308d6108c213800480bb004c235805d051a108c21383611af2206410b428d9366085a02ec46b0026108c2138043011a01840b2805d00be085c4e388190a1e123c4dd849b051911ae009800308d617f415d8ac703620a8c46291c30cf917f60488013143611ac00185f90b4e197410b88ed0d82224c6bc85fd10911b063a480970d9e1e8433386c091db0d8462991790f71236e424933a8cfb35e43a8848d093a0a4a328c64f0cf917f62d686fd0cce006c3d0861f12351106302887485231b3c281829080270dcc048836905762b1c043831d0026108c213894d01ba123c46d85490dc9004e1b4837305762b1c18e808701021a441f3809113a6037400985fd003a02a42208345000606c421486b90bc61e8412682a3053e185c328834112be273a2fec2bb13a603741b48373158e0c7404380810d2202440138003091e10a412685fd11da1e824e9c373057625364d9875a91b317f446c48db8bfa18c446d4933849a2842476c2e506811136226927f108122be4998658912f0864130443f887e127c24e894c86bb0bfc18a8e5082c305840f38ac28507166462542238506098210bc35d112e0d5c1af8a9881230aec4499295158e02440f98907215e47644d9882b01b21c6c3a58223042e109c0c74217800606c41b9842900860a9c1ea8217067e2a14002422385760244857874b13660b6415d8091215e1c6c563800313660dcc3a5842914c2274c19f8a8508a9085e0ff9207042e0cf2048c20b115e16bc0218427044600a40d880910e92184c476880e81230aec4578423084e16bc0d88a25012247f414f409183624b2c14c89cb105a3b547498d8b1fb63c0402d82a9012128a63798a88944b22bc2d789d30c2d22be0c78a2914360aec00192cb0446177451280290c1217445638893115e1d44287846701ea0a4c4dd86290ff922be35988af06d128a61268a1a915f169c28783410d76210c4574a258bea18ca499c1130689088e1118003084e0aec9658373000a0d846c58fe708be3ff2111c2bb00064b2c51282231265289650d90d90b4e063a50dc0030851116e16a84c308690c7e2458489038a074418f4223905a116c1114a1192f60d02503c96b05dd27e630185ff11a527de4b589f093df07f448b49ed87ce1a440ab48ab8d6e22aa4f5d295237e123a4f0c53b1ff9274e2be9116939f10d43cd49b982ae185a47cc7490e051e7603e8708830736540c18e20857b26e415e82d3140d1d6e3a8882d1c661d6c249879c86a323e41a849c780be018428781651c91207605482a486c30354719836110591e6e40e879a87e331341f89246937326e451f49c58e4e1c8c32c861e901315fc40444cd899a404a4ddc9bb14fe0d34546491b8e92246a3c6c843122d090e121878c9387187c24749459e963d547a78eb51dce251431e84369373281c15c8a28857b281c15e8a24816316b437b80b0936f15cc6af40059ef63d9c2db80048adb16142b649b5801e432a43dc4cb10f526a64d4831305f637724d4cf1f060237da455c6b102ae05c2142c73511550246142809087670ecc50d48d186be2342328c6570ca102662c2809891031954440499f8bf22132456c24b115907b601e911e80d701ac0f649998112020c0458097004d209e103882691570d4c455475b85a61d6a20cc4192351210e2fa88428cff080c33f40fd803603f204ac04f01291b1e3638f5c927f293c49f8a4a88ab3dbc6b484551ed5096e12d902b1f95265e01382e782ee0b9a4c9cfc71f9a137470049679f963eec2348fc686e30dc4542885e844739f41118ec6928f251c547483d907a47fa4a3c947057e29c248fc64f123d09c60ed82708787259c1db83c293230c5417f8e54931b26344f3835b152926361ab8355137d261611b8d1292fb0cf49a4844e8dbb1b740ff833892f70a8c4b5827692ef13c4203496b85460e0415340059ede3dec6b480051cc50f0e1e18a3c92cf29741da8b8292cb0c5417d8f3e92c3302406c9350837706ec80f46a9a6921aa24afc3cb12a720dc277490d86be2dba466c35906ae27d2235c903121a11ac6b044a389462332233cd691eba119c7b74951879609da173c01b05ce0e624a7c11903ad211e2068846929716dc00249459d6a08bc7aa490d92063d7a1a8c35113d923e647c89c48eaf24343ab494392860ed41d48b50928728f41cf8a34927f15042a28baa8eaf2abc4df8aa1152a1d5c509493ba4ee37d473783011e3518b63168d951ffa119c7e342e784d20b9c1cb4107820e2d5249cca39146d24de61a89ce886f0aa421b4929840e002403081b310c1248e206891a92431b3c58b491f8c9a047a48dc6cf101e1bc43984881870a0baa115c22b1101246605a80bb004d22160f3812481eb03d444249159a0a08dc7314823908e4872123c40d104508f620491f88477245411e8e730476) (ReplayFast.packedGroup 6 0x28e408347b58e2a1ed403d47dfa082421427747d98cae13b23eacdff125636c20bbc177130e1254967477381be1dca3dec065091d1ed63f7841e8ecf24ac7dd4761893a41623adc1d923ce0d722b0c71d0ac11d5e487890889f71c6c27d4737904e1c221aec35d1e311cae0069222836b16e40da4701803618542428702871f075c1c7835a8dc3113c1a0467d8da643bc0a08519089e05f40618c5289a7005c61d44cd89a6133426c867c899b13347e6429185220edc1cf8b5c82370ddc08d45298a52150452a46df96d62ca45d445358d4e328441b45318a6a14c21cacdb7062e3ab21b7c36f05d64a5c427436f87320e540e5929706dd1b1633586f10e6e1c22360c8430cb91a8e279868fa10a01ea1aec35d1e6d14d64c88ea905f63d0a17fc68f0d460bfc29a46a39e7e0bec751468f9f563c6c1818e6e83db07b4176467d899e3f12126c7370789076612681d88ccb01ec320d085086909361268e9b062e36c2300c601212d148636d85208c7f1cfc69e873f0d45188e24287008c23019c0eb80a1004d17f649c8f9a8bd7028442d45d58222212a1acc9f506b2279212bc25703611696206882281c7005c07183d68b4323c469844e1862a3d8a068c93d01a224d21a9c4e1145e26b41a98a408b07259c2318465202d02ae0e880aa86bf0d7c2c189e686bf0d7c1ab8b808b070d6450045378266065c03380268a2b19ac33983c48a1f030405c86a88a0309ac062434590220a5c1cb426b813e09ac3034087810e0d1225bd0011b1611d47fe43898c223c5a1b8c3890c061b821b7c3d705d908c61188f0e84830dc41b74235922a08d41208914828742e40a14225844a1caa254ca8511ba0cfa22cc4591fd9126e2d485ea892f0c547a7448d834623f2240c3071be911c617a830f1e7d08c67bb83031cc10896112823088b7187c074442590c2445211ac23519dd08c61188cee86e323dc737830b1d450dbe7318f51062a3dfa1adc3d705dd0d56176908505950c1630f848885fb3ce471083011d3904068fb810085ab3ccc1808e9685232d441d58b82851b3a8471283011e7902060408850849b0c544ce41d990fe39b20bbc4a1092d05d60ab865c82cf4d6c73e41659b4a35746a4411b82ce292a07ac4951711035e2368ea68103007412681d680f70bf4182405f935239ca02cc6f70de20d22009c40d005206c4009805900be03e407b87df0519017e02c8013007e0d6c046405982ca017c2d48013036210942138071057603e407b80bf051a046c03d85dd0d7226cc02c85d50102161433486670a0603d41aa87570b06120424e90a28103270c15e82b901ae049c3ad8de680f70594009803f0362126c15d80f901ee020402f85a9084e20242f590d90cf607642df885106e1017e009836f0362004c0bb805f051a1f7c16a405f802600fc046835b02ca10941488013007e023402f807b10aa26d42138471245e05d422d42918522004c1b7c0f905750a4600981b1093600fc0bb82910fbe0a341ad80268523004c0bb81b105220a3416ac3d710e50a46009848d02ee05944048425084e0a44472843505a90a468d4836f0521126e05b87b8891b004c01f848d01f202341ad8470891b059400981b1084e00fc0bb88c1051a023442a8471032e48ba238c165084e13da146c0810b1905de0e580f70f6905960b282bb1366004c07b80f9010205dc01f8003005206c405f80b714360a341b486c3103235e415e82b90eb6049c06b904f1bcd0a363488850843b1b0c34781790eca228a0cdc1a10336075a0bbc013007e018404680f901ee07fc0d8858d02ca05dc02c920682ef0da4030821d002600fc04681ff036216340b2920901f203dc08d83d70fbe02fc43681771302018488b85732102145458b892d26bd059600982bb01ee03e40408a1b084600a423881b1017e16341b9848d150a126c3ef83d7051a05946f48f730311126e38f872d18c242bc247875a851b02fc14d829d051912361f383d7236911c615d808103620dcc903801301f203dc90480290b1a0f5c05b803f12fa1a6488b446b8e4e1b7a224c57321e90a360b28003009e03944a282bd206a0a341da863d152d0b4e177929710950ae63fe82d313b20ae44f4444189262baa1ebc115129d0eb629b83ad0fa90d86058861c86b748bc01f8197033a21521aaca8f137a2a8c506874512810d463a6874b0cf10d1e3a6850085a70b4c3b0434581ae1ff2168d08510e509d66b684a9061a09d2149c9f902e10a46168821705aa04bc6f4428d9bda39941808f1281af0d6c06b427587ae238c23084731bf908e60278239125509361a0817b13e108ae99c864f03db046408a890105d507662d684ef256e046c37e88b482034a0c1ea409190f22552043c35b06aa0d1c4ee40378b8e246a009c091010e004c05488748027024401b80870576110456392951126108c21380130892470c9378d790ea207bc393871d012a1d9c15e897b0a760a9c71d8341073a0da436282171ee6336454b4087806e010c2118427002602442fc82dd0b5e101c30d82bb133e02046c28029010e00740548345053e1bec37e880f06e6085c8ff4087890e314c01384b713d5017698289f2806f000c0098091006e0d0c02e8a1b0ba2401415d81b1158e110415182a7109a231448381011af209343a89247091a0764311822b0796))) (q (q (ReplayFast.packedGroup 6 0x7240e181d1083206ac410454786da40ec109852189f6196200ac56109f6173c32c4003802a000c1c2c24f00250de6467892c860b025c2b6922b060a05da1b5c71706f222321a7c32f070a1cc20bec773091d000e001842882c70d0c2a7882905e6355415740f1927e498a015c17d0a41000e01580030bea0984372836a805700540458015002603c4110800304f2058c2d680970a52088c91581c703aa00ac2658a7920ae24ac0bb8c2082c7005400980f106ce058c27b834e82c703c400a840904f2151c628801306ce0884038834309960bcc4ad871703ce0ddc0b18177166e22922a3c0150026022490a88e281e3000c44b80f086ef1d9c74940f1881203c4265801500260884001827906ed106604b87930172130a1bbc54f1f9a24ac75140f1802a004c0448249000614941b680970686205c34d80f086d7005403980128537184c30a86f50535028e04180890116025c1bb86130c2a1224247836b0d9207140518773182e48c42a9854703510dae124829f05ca1b54133899905ce173c34c836c8007000c21440a9812e305c1b5407d8e2e20a417980a90e7e1f2420c895a8007005400187490c261854045807d012e25bc491408b8116004a1bbc6130c2a1bd437d829a8143092400940039ab2000a031c6f70d89000e00a80030c261854045809700c61bd437d837680c70054001806300e60054001808b0492184c30a8071068602843fe8177015320a4179871723c22292050c0150116025c04482490c26185420a8cfd0e1212144cc80c505ce0282031c0150006022c044806300e60a7c04b86150152417c34340a9853e105424280a920ae037c3b982e71811153e414865f055d13262068156882f13b414484c8869f156c3208872855f0abc1a743f791ca06b216cc0bf01fd005616c91d900290b661fb912f07ee005400d81f3082e10cc2d390af136624b491584b1115a0b6489d80e902060ac4215858f083e155c1b643f78866105c1fb86b9043219721fbc41707ee0a743c9854f09ee156a2a7c0d123090fde219841707ed1496292855a8a6f0bcc41485871149149617992b91051144e40b836c8983071c2b444179ab200520bac40d1049005600a843307c210cc2d38015082e05d4915856d053a006c22d865d125a02fc12585e90e9e0db410c83e702ae0cbc3da842a82eb10cc00a865d02ea1aec2f489ed06d105d62608417053a10cc00a865d018202e41a1874f06da08641f381750d360cbc00d842b081203c403d84c3833a14da260c417002a10cc26086bb0d6617a41b483e702e913061b683e70e9e0a7400d81750f2614a4197807a897f14bc5e2431fa48e0c7a243c0970b4e17442b6922b060a05dc3b843e186d20f9c360439787c20e5a21fc6b917a9105e219801507ef169c91586868153006c92380a9132d0c8681e9350802b0c8414e801b002a10cc1fb86b90dce23e21fbd0290b8210aa061c5a319e5005600a843307960fdc1258416802b005406183cf017e2582144c79709ed030e21985e106420a7400d8709049600542f486130b4e2b9c061851509da13ec32b90a4818710ac46481b3053a006c3848485017a02dc11080e50c2609e4061810b0c66147c144811b09f612fc20f804d002e130c266843f1f8d030e57381b3053a006c05b80c30b1a1304243807301d110fe495854f19dd0c8607f801485370d241b640158c2610cc04b8321079e005436a91d312ea0a6c21f851312261e82289c9751f9e40a440485bf035a40fc2928566887f005419080970866092c1e784178c26169c2f48512802b005415d42e5853e3024923843e802b0c8400a80c1017210cc2d38613012e178438485e9049610ac050c09706da23742278341106e0b942a98027090e105c0bb92d8802b10cc2d38613064217842f4824b079e0a7c923842b1812005405087e9083e1ff620c836c8fd301cc82b47718e2e20a4452888505e50c8615d84330bd210cc2d38613012e0c841e5824b0a271784384836d05c7237417192ab21810c8615d8433012e184c2d385e90bc2121419086fb0ffa1dc2194c073081a233a190c09708661784384861306421e4c1948515013201ea194c77106421e4c04b84330bd2184c2d3805910ea01ea190c771012e10cc2f083210c2614541944321853e025c2f08709049604ec02583210ec2491c28943218276025c19081d90236193433e4771a44210ca21fc0a10921091621f898104890c8670b8321113d0ca6276883705fd0c866c680eb1a2903c6179855b105222943f98685029613f43f487db0ee2206c468815f24da0c84078898281a30ca4068480f8e9a203a476cdb312563802472c13d021e06aa02cc07300b1238e266855a91af00c401d8cd690931fbc10f41a598ca21240d248c1853603fa45ac25506ce48e2455c0b911270304013479d86562fba330c255057514a62b6892d0cc2088a1bbc7fd06d900de10380090c26185401b879c82370ddc294811a82ef235c0bb46598e12121432c47618ec2250a446c71705e61354452487f84320ad41b64875906e10d42ad4861840e0022422c25506ce211242dc3671031215612a8372909b03fc15d4849826604d44464823866626e240cd239085d205e395813d089e04441a04811906e483c27647fd80e60d221c7c32d065e0e3c09f81d68cc322ac8e041078cc2) (ReplayFast.packedGroup 6 0x366c6ab83031a890b96172826e8613175c29442918d7243da048c6fd002901664a48aa905ae2a4a01bc3ab0122184c2d68097006e016439786cf0bba1d9202cc0370122184c1d585ad012e0aec14880590dee1bc42d6827f09821784213866b04a20b9698f84068523025c1d580910576184c2d68059012e0eac048803705761bdc378861313c609fc260864d05ca020c044889508ce4244363427f84b2094c041821d904e087a01bc3ab012216b404b8003043a1ae43378037080e010c330421d81220eac30985ad012e0dcc02c836c82f72664128409181220aec0bd83ab0d7617a4129821d042616b42b6822304fe106210ec5e904b2020c19140918756088c0bd82bb0122025c1d585ad080a15b44968617112e314413f85e904b2094c03880830846087c182821d13da1ccc184829105c64172184cdf31cda0c347a7429185220bcc45292a106123852048c3ab0122088a172c251247210aa048c2bb02f60eac2d680970ada24b444b827f0bd20a7c12c8253011209bc3488091017210b44a9897c8123225c2d6861713da15b4496827f053e48ac04b8dd1182e0b9404d9073012102ae34880aa85cf007417382768d77225c1d546b3a3160a7a0bdc3ab012e000c0bd82228d131ae412481cd916a10c20bdc8a305ba16b4275892d0c2e225c29488910d621adc0e681c707ca05ec0d486888d1f1734217468d8dd623d2344c107032231c233ec52d16f119662918b7c8caf241432b8a168323064452c8a5d0a5a295232bc53b155d1906099830a81d703ac69746338d1210aa313cf311f360bec74a454b8c26152a312c415138517d603891128b9f295c52d42e385c20b8a2c3c5e90d8515e633586f10dee1cda270c30709c108be41f87c6800f08bc00340a9a45e02a20c8c53b03210d1636c83448aaf03848be454f8406229a13fc20104fd151e39386ee8a6f07bc346439f8406230a162c39f058913f604f877881db16b407644d78c4a189c2b844c18b4e12fe2f083c4862307e418844b9841e4914429442d91e6474a1dfc5e1085a173412a41ab8dd606aa1d3c3bf07660e9c51944b3826a04cc01340ab81560cf2252c52f1441128624f8abe892f0bb417581192179121e243849d093e2562243c95709422bea1d5c3ab25790ca638d91028623153c7bf42c3858625c2185c207001215e2107c20f06520c2c1888daa86170c2c1848dba886f0d7c24f892e87bb0f74252830b061e39b2112cce921b208921eec4a5092e39821d5c01504810dae479839886530c34183830f1bf10c8e496821f04a5091617682e705d5083e7bf8f51062e37a20fcc3dd105100ce01987ad264236ca0c8c545097d05ee260815682f30f9c1978156806737d443e8e6e802b00cc628801481e33334665831919a901f641d8e2a802b000c019817900fa00540fc82dd01e213c40bd83c9106e375a0bdc3d5221a1c5c52c926281e315b416e85af080e003c0bd83d501e2443408d84c7032107e62d783050846108445a824482f70f241778dd682f3000c2d781790c2e17ec00a829f231613c4019801505760d9c34741798066184c3a487030e0215fc04b87a1151101f600185af0066025c30986cf229217a415d406f841e01bc3c38a3e80df0b5c62c403386e601f41258097000616bc0bd86170bf615b42108427002a0d0c179882906521014019829d02f20db403d832d00de0bba0bccc17096605e2019c003002a01f4213817b04960bcc15788290e6a10842e8834300660db42a783232352121c452853723b21a140a587fb19a64bbc0fc8ede86534ae42ad417b80fa178404b8613000600542d7817b06da237419490fb00f505ee00a852480fb01f41b9406fa29e41740e081cb02f60cbc037885085c740e401340a38d0a052c92d84fc80fb0db41718221000616bc13c834304aa01c421191a900fa185c2fd80a285cb0a7c0628c1720720bba051c2af10520bcc2a788a50e6a400c1648f071dbe3f8c80e863d03c610da03ec2e304aa35643098003084601c42d7834300e601f40518176832306447fc84d71c2d0b8e00a903b10e5064670e8ffb09a2401a0b1ce212032135c80740158576000c02485af080e005421085e90bc21eac125824f012e0d0c1b6906d02c60a640c8865d02f20a6e922854683231bec1e78709053604dc92284b882c71eac836842102c619742fd829f0f2605e68ec848682c701242d787ab20da048404b86130ac23564384870105c619f43998179246212240b1417985ca058e0bb888c802b005414c829d073a000c3d580490b5e101c09080970c120d0c0c882dd0c2e24b42b683ab04aa01c4211816318a205e4182836a8757081c124800907560d9c2ab85670a8d155e0cc819f1089151e09b83d5021e1c3a1d5c54f1fe6406422f8d9a8323184c37d892100e60a6a00ac0030b5e005430b85fb0bee15b40248191248a474c8f34191800616bc00a86170092101c2fd84190f56048482e8191075615b42d78c51060a1d6a1d5c42304a9064615782f306860db4414854f20da1cd445286850f7606447d581e3075625c220cc20700120a7c3c981330af1005604b8003009216bc2038613124215843d5812106860db48368547002a491408891670e2e0bcc41488a50e7e079c0a584d502be05dc3b487730fb608f4247401587ce13ec04b8341002a)) (q (ReplayFast.packedGroup 6 0x42401685b720aa1df426b8571188612b421c80d308f9115e22b81070d7a0dca22bc3e724160db21c7c08b07c907b61c781ec87df15dc2b984d318710f9612c81b0878306b40c183b2874742148fb91b687433d347a984571e910e6e41a86c886ff17e42a6435d80fe004a1a7d135002603fa1a2c6330865008e001861c80230044011813c8623210c3d342b785461f8413383d485330adc32241d38b76074a145c08b2235098e851900083d304d40d3804709dd0736398832f109d00d601a8f1680f300bc03c41c7a4721ef410f418783960c42089c29d0919041e01585e9039a00ae01580fe8123180c139405d8e620ccc1e0402b80ba01140c3801b038e092c0d98ae70056024447e822f0c3a02d425984fb0a2502462d3801b008a02fc00192450f5617841f98521053214c2015c1c715ce06cc125805d030e006c022802b11fa08bc0f780b50a9e2464259926f0e0e231c2c5811310ae4b4c2f38407020e1334048410788d60d02015c1c7049601740c385e70bc2011405f8f110226006c3f7924505420fc40158ae703660db41a083450e36456c08390af0d81071e0c3805d038e07a447e82cf0c3a07bc8bc8ae704aa49bc81d83d306b907a60e381870036017402280bf08ee000c12a87ef248a1eac0f484310b9a087c290874f1045071e0c3801b00ba011414588fd059e07bc05a8ae7020608bc937858f0a9e12cc08982630b16071c38392d315ae1c1c4018aef15f214ac580428b830e017402280bf1e221fbc9228113086206cc12a82a10b9a0db4836828b07e20e8a0f4c6ef07de0db20c3c05d034623f414e8f11021a043c3f7907106da061c125837f21ae0d020c3c1a320e23c4408788fd052e061c14e8113075e0f9490181e8830f07cc85791770e3246020c2c3b3024e1afa0c1c185030e060a0c2cdf51ae206147d2405d80ba00ca1a2c2a100360c2433f8345078909860278ae125f22bea02ec05d01fd08c646282a280bb172c2f085e70bd201741258221069e45e411881ef01760f342ae86bb106e25dc27a423195ce06cc8bc836d0b220f441cd826104620f441c083a112d221ec27b866087430e841e9c04f06950e8672285c484c316440d9804721761084130840710f23344278439b87a2164413d83410e4e1e0407486ba869f172c2f4836d00ba092c1e983d903de15741cd8ae70562221c1d0834f0d750e6e1ec81ef07a62b9c85782b1110e1c6c1d08341069f0f4c1ec82e1123101761cd86f5017e09e4110834f07961c044398837086a171447686df093a0172380c95f10e50d3e2e585e906da0e6c1258297017e0f543a781b315ce221c1a7439b8b9607cc1588ae7036617a4125917906fd0d3e1a7839a8deb172c05e85ab080e1bd41e58873106e13c237ac5cb04962b9c21083310bd206cc1bfc297017e0db41ea888707360dfc101858c8ddf07cc88d46eb88ba3eca367c61b0bf2116a27ac43509ea1982349c09d22fd173e2b9857717d1172e4398255116210c22e2c49906ed11de2d78002819b1714066437988fe087c2e5837883d3173c52b81e882db013c1a5804f076610b423b87cf0fa21f8c3bd816d197e2adc1608ad4885b14ec21645298c7a24721d9c04f0d2628721d3c3b3074e14a2364c35b06811b1e21a86608d8b0d9457146c183223e9235fc04f1391074e154805b03a50d3e039834e8cc3013c33042318df626dc11846bb809e0d2c6eb46a58e221a9220fcb8b09262ea2131d31704c614321ffc71523da107a1c8c3ff239104fe36a88be814b029409f8603072105760ae82588d272864511466195762bba32cc0511bae11942cdc7c31e8e3abc1808e2e84fb09f42cd45d783fe01b4013439388d20e4a1b5c01b06d5175600d848511f1168e50f8a5a8b2b4cac7e4456388de1f2a02fc9a90fe2017a294cad10752287227cc00305450ebe8fb83ae894b168c0fb42bd857a14ec3a844678b3216542c98eae853324b416e82988883409c1818f44885b129457b441d9d4a408c1818f4087cb3ce480c83031d390f1e4b58bfb12f50d2e20e844115f50d1e7cd8e1706263a52040c3e7010107a62978bc083ab07a40ea431183a2047c3b9430984d20a82182c1a30f250a6e39c856282db2b4456c816d15bd0a66448819084df48542664261a3521a4a0abc40d02ad09362f484328463315430d817904f5088e00292bc83d714e432c41d583d623ba0e3c8570a350666906878c83030014163415782ae0932055c199026d02465648af115e6060456940158c3a001604b80370576001437e86130c2a1bec04880150bd21afa00ac037000a024437a86fb0c2a0f2c30986fd057600540558097105201cc1a5834912b502ae2b28097015605dc03991cf0692123c13f81cb038a075421388cb04a102ae630883d046201cc2ea4015806e0a74002809103f2119a002c037057602ac00a91cf062217a43618c510b5e0a748278305259a001200ac097006e02ac00a829d0446413c0e383e506120f52111c0970a520052055c42d062209842d682bb006e17a4001825304b20224915892d04420a7414c8279012e09bc1a382230156132c1e384f905e61c5c186835709421f52055c0ab05360f249074587a4d226b2216c2bb0622000c2c34311885a225c188442d8006298410c801488331fac45743ab9a3633fc1818cee8647) (ReplayFast.packedGroup 6 0x20bc8d1450582961d1c997450187b610c227bc00f05c225f227ad23920da43aa003c7dd209a001a173c01b078a09dc36c82e689b3136471344ef80924912139c40d04e50d461a8856888af115c37444df96e2182c5b644dd8fc2374415344d18a9210ca0edc1db0ff6161a262c4e5023d130e20688d289831dcc24544bf89ca1ab2256c0f312b112a626f8fa28947058c26e84d12025124e4c988e109b6406222bc70b0d490f5e7f7845d20290ba60e481c303a20f5c19690bd05d10f8e282906d07c6141c38d87210136070c4654451940a2742159c40d05650f7e00d83de850f0124143443b83fe15e2216c3670025031e1bc80c6883f2f6443f441b908a096220bc50101910896110822487cf011426140118022205a1edc8b504b10e7e10086108357006c0d5439780360e5a1c7c66f161d0a7e1538379053d09ce2f5827281eb107c24e80f486f7168c24e8493148d0b3e2f384be83bb1f5c30e82cf22f20d2a0edc1db03ba077c4934107820e0da21bcc08b0bf6230448b931b18a90d4e23b8616867b08048fb924712210b3e2d7874308b50af658f854e851319c42f186c2847f38541bd8e9283c70c647e941d5854e254415141c786560fc20dcc00512b101e611f8055005e01e478b81f7037205bc0f187830e7a1eec67b41a78442004a089c40d020d043e21683b281f7072c0e281a68187075438b40ab8a4614b4557404d821e02aa01bc0e9068900260d8808b001200ac07d803680570024045802b0df6115c0158009053a0e3a01bc10704b100ae01b84fb0012022c8a4804d04aa2184015404d89f60f6a01bc03700120e3a01bc0090486022c12c8615003635640d980370e1208bc25640378ac2423c91880e9095900262d38009069e0a7401b87490876175201bc009069e02dc05e829d0512158400d80370c26022c6ac81b3022608842f084c104a2423c104821f038e013415e84a3169e0d4c24e853b200e34540618e94857b32dc7b78f6b08a23de2089c08b15ce169c2628113044a35e441682bd1ee10a2600d86130b4e022c464810705121e841b942898afe1754404422f81ba1892089c5a71f9e12a2004c0090df6006c38c87d7211a0d3c0898421051213dc167851f082e106c48c88fc8227002438d87190e3e1d2437d874b0fae169c0d8801b0d9e0d3c045802b211a26dc00d81b315ce147c285822f04a2087c19e8cd109e2044448c804f04c20ecc1a589e08013044c39480090bd248348fa400982260f9c1b689ef0012134a089c0090362022c2f4802b04a100263eb856f0e06022c0898207001203fc0d98ae7045e0de2089c5a703fe170c1e285f908b615bc2e48703215e022c1cf80ff02261aea26bc43104b22602269c08b04a113162d385c111b640a40d892130a9512b641683dc891f022c22b41ed907207b21dcc111077246aa1efc86f21790dee1898f9886b3013c11b81f685c7039413c858d009a07da147c5ad159e4cfc469828e8507013c1418bd2835f013c07981f682df166411f88130f2904762cc881314cd03f62f885ef1dfd008601b802105e2217a067c3cf006e1c1a010c03700ca0f3c01089e30e920f7c1e7802113c6033c3688749006e1c12067c0370042278c33683cf153e019400d81af0ec9008601b82f1079e006c01087070ce6456c337821723de033c10984850e0a03f406080b90c8225f494e802681fb0f3c01b915b05e2006c3a0903f026a0cf41718810819f143c81f833e804301943c8835922ce0d7c10b83e705e201941e7801b06f6047425680fd015a02fc05c892f089e14cc2198071133200840b780cf03ae403c0ce87cc88b3116480b411d806e0f3c24783cf242a24ec41b811d0a6a1314133899b0bae46a2256c3cf006e123e06082a686f70bc41e7837a86b30d64466890c86f73e241838e7c86431f844cc41a580360692178c3cf05e20c8400242f1879e312425685b1091e134c45c847d09ca154c3f3915b0a1219bc05f865b08124bf48b3837b20ae13f439982f1238a10dc17980a31149123e1e784d3095a312445c85b108fa13942a987e722b6142433792fd017e196c247909d22ce12241bd44d3a09e12b61e7870680cb0f3c01b80650e0d06a600d87490bbe17943114065879e00dc03282a682f701cc4234065879e006c25685e9006e030405c915b00ca06a40bd84918dc20db2122d341258d05ee1e7803722b6019428785a9095a17a40bd85850cd61f1423e909113c64da20bdc3cf00ca16a400d84ad0bc202e42f483c5048a45d4099817a848b0f3c49d81a980ca0f3c00d85a9095a178432783c5090a00dc97e915b017e17a432d916705420c24868920f048a0db44f8883720da05bc0d481c520ae0dee0bb82f190521c5c179837b114909162f0850f048901962d483cf003612b42f0803725fa02e406080bf0bd2459c12582a100ca193c1e290d10612483c178816f0352071482b817703f23d3c73083131bcd0bc6013821105e1019625683cf006e0a8412585e125fa456c05c80c1017e459c4be9239043e0fc4032849102ee40d201bc3cf006e0c8605f808b064100de1e7803687631c6c1d844ad81fa02fc15d448d800a0a9a07ec3cf054e0f3c07e803688fb030420343898b3e0e2221cc6d525cd04262be857522ea1bfa00cc36d00320dca058c7270e5a158405892fc81a7)))) (q (q (q (ReplayFast.packedGroup 6 0x2460e58109012a024485e80cb106e037406c81cb070d032e32781cb012a024485e82ef001e00840e880ca8123037406c81d1009e042404a80210f0209cc28680910a6a0db417080e3221a096c788834b021e0d1a084c02109de0254084902f22ee19bc1b9855d047e0dec24980d5028f049c0a34109804213bc04a829f02120eca0b0c3670361042604a818281cf080c30f80dd03d9038e3a58704819f00741708276812b033c04a864f0dfa0084073922505da1f7c1e5801d01c64b5407f40e78042033c04a866f0ce61be437e80e7021206c41e583490976038c8578217044a1d5c7bc4109812a19bc1b940e7819e025433780db00e6030206dc32f066e0942067c0950ce61bf4101808b0042038c3ef83490bda0e0417080db11ba1a6c23582c713321fac06740db8dfa022c04a80e306920b22067c44312a9025607380950c9e036c90e80e70182033c1f2832f06d9033e00980c10c9e036c90e8109065e033a084c6fd01160584010850f0c9e036c10186f90212039c17683a3009e007449b89a706da07d206dc1d501ce1be437980db051621042618433011609fc163428b81ce025206dc64f05161ae400980da83ab039c32786f90de616c40ea82ed001e15220eac64f0cf6025442040e78c9e0f2c177800f0a92193c1e582ef003a12ec17586f90dfa1bcc10180e7108204240ea8161068a424407440e78c9e0f2c177801d09761bf407385a90866022c0b0839a81cf193c1e582ef003a12ec17586fd040619ec30f80e7031e0d1632782ef002e0bac41b906d02c2022c1a2439ba4f6063a1a4c3cb241e257a0fac44b08bd038e32783490b621be401082030736187c07186f90aca07d21cdc64f06920bac37986f902c221040e68d59096e10dc7bc84691ef90d261e592bc85930254060428b8bd248720b0c02102c20f2c06441c786ce09420b0c64f00423c12073c6f90de62104345844c819f0cdc129407580ea039a060c6f90de60b32010c021051502ee12385a4804300841788003079e033c05d82a70542058481d80c112ea19041a4416185e2000c06783cf05420f341df40c186da071c11640bb879e0bc400183cd00ca0d0c06780bb22ce0aec38b82f3054209541df80711052277c06086730ab61fcc2998160818302ec178800300ca0f3c8b380c305e60aec12a80710686033c32d83cd05420efc41489df0592229415380c1012e0db4227915b07a60e6c33d81cb038a46a48af839e87a7193c3338490879b02e440e818e87370bc40018065079e02ec17991670186456c1a180cf0cb6025c15387e10542095403883bf06da20a433d844f0736277c164819d114a1554626822c877f1d2429a843904ed0d268ba85b4819f033c14542f98a9e25f214cc04f090d0a2e05d92bc845b4d0c73f831309c5036e0d885e907c902ee1a783d3017e02ec05a828b053213642c781cb03a2036c07b822d22c20efc04a82f9209e16c42a484e50a6e247c08f88570dfa1be4379834905d50efe26c80f701b60f4c05f828b053206c41e692e3077d0f3605a80bb088e18041f48344877f02fc04a84d922ce098411681b122c203dc06d81d1039602ec1e9828b0532163c05a82f9079a247c29b86fd0de60efc34143cd8346483c25986610a66189a17cc0bf0362136407b80db07a602d405d8113079a068c2a782f8879b02fc0d884d901ee044c1e9883c845b13640e580bb07a602fc14582990b1e486c4ba83cd022208b22a6c0f704a913660f7808b02050a668b385890af6425c30d89ab053222744508fe911310a2e0f7828a87a707bc1459167069e02fc1e94493851638ca22cc9930926136471041eb83d619f218dc4590635141e2d488470789089e01782271e2d0dfe002837e89ab0d3c00244d18056462a267c04f046e3c5a22cc5630dd63f2a18dc4591f8d0a4614886f90635050e0a19329084213442678d091a0611b466744d19cc234ec2368e66899f3df42cf835900aa3d942368d62835f01540d744bd812a0b32069c0d30ab5121600182a688af197c0938e2681a7034c3cd43e9804e12f444a412582260942069c0d30cc2022c12c808b2276134408940d3961a2cac3a289d506ae034c283866100ca289a069c5e913aa2c3459791d70f621fb43d9881f076e0d5c2e88b2b0e8a2cb498a860b08ad00b60f3814b0d0a1cf46be8cf1227e1fe43fa8055103e1f4c0a5868503ce33c464d873d23c6049426a913f0c86174c01680d307d10d26303834880bb084c108848500b9128e12881b088bf37ac693845f1bc9058e25181631c4e133c70f440d86562202083c40d020d0ba620682e887c710341f1454b881a17aa147c40d051d0e6e206839a8623103418841cd881a07320f6c40d03d90176206805c82bb10340ae4293881a0a4a1f3c40d07cd018e206806286df10341b7441b881a106a1cfc40d073d1096206842486b710341ad4535881a27e20cdc40d033514c620688d886c310341b040cb881a032a033c40d00cd14ae206884e8a1b10342864523881a212a290c40d1085147e206926e89b7103441541d7881a075a26cc4db09b1144e17a830d1ba90b4e1878e2681c71034169801d01c5143e020925485670acc009431b881a0c6c3798290836b16640da450b800a0a82025c405009514260f890d522be224c0d64507824e4cbc4a081b700e2) (ReplayFast.packedGroup 6 0xc07581cb001e050c09081db040a01240208432840b0bcc41483430ba2092c38a8ac1114907f60de8049008a009400184f90396010419986950d3207f412a85e721a2063a0fec3730049050e503858512f500960de804509aa00940de804503960104024800f0afe1a64503833b0b861a3a012c02503fa050c1028207842e014a102c045037a003c15182a7188a1b0a0fec143039607f43488c1e83fb050c10b8206804b002c0068045008206f40e58143001e009410d897b06724ab415d40258b0a281c10d802503f9050e0e5804104b2179c2f481bd0092011400684d50546050c10282278c0a063a102c97b0dba4ab40fc41cb83960db410285e90082081402483db085d072e0e58204840f01140249328840b0da404380528397002c0208259048a09420dec041008a03fc95e41b9a596025c26041af8dca18bc3188170835b160c131417d8d221aa20bcc43307e605864e591d1105904ce2648352823305a48d7408d811a109c08c808b10063e640bb91d909ba013c16d408d811a37d4211808b084e010c7cc8fa71cde3e4401c85b7050608848678228811b023420184230116109c08c8043003613ac273816102661dcc0be89c30c5e04dc4d7844b21221ee411082948267108c04681190116109c4da81330442305c14a41618912130408889c482333e64045800503820a62046c08d0086101c2d88240811b046409d84270232010c6fa90f10119046601081192316008c0d641199f323ea42348fa4821717c40e940f39bea12ac18682f71c9902ae3788160804700541bc808b069e15b449681bd0046187482785af05ba1eac1a980bf053a044c22d889107e617dc29081b301560e6421881cb127220b47cd40ef926e014a046c803016501de33c88e880a7014c682808b257a014c682808b00ee014c682808d1eba109c7b791d9035e3df423684531ad2102c7b5408da0ee00147be40779ede01dc0bb81af10be01dc0d78f7d1ef63dbc04b827900a634141028043080e108c7b380ef01e6155c24584c101be023460b40f380a634142118f67008601dc0d78f7d1ef63dbc13c840b013e02340418012811b025c31a80531a0a12cc0468de90442047473140ef80ee08bc6b48f6f01de01dc7bd863d009e25647b78077035e09fa03bc0531a0a01dc2138f5c80ef014c682808b257a014c68290771efa022c00240539ede014c7ae84631ef1014e027817900a63dec038810b04424bac7b780f3084217a47b380551cc6094401781f7094a01dc2cf8f7f1efa462c08c8897037210ec0ee4179840e13540bc42078ea635a20bcc20702f23df2103c0531ef6423422a41799ede0d3c0bc40539ede014c75c85d100e2398c12c876f13023d9a029c5b9009e014c7be859318d2202c3c582271cc5014e73182070ba201c412b80530b320d640728004835f08bc002410b9ede34142108f6700aa06c413c8e63005e08d407981af094a01dc2b5859f1efe1d747be9055081e11e423d8f6b06fe042c07f427f88da3df2117c22f01160962117c34f011606c47bd8d05040a02fc7b78c671efa0a741bc83f30366006c7a88ce91cc618f43aa882d0b320b8c1b59125045d09ce2c692ac848b170c10f423f813e00149b4423387ae38b2116c03d11ad00ee01d803919d908ae4f1896c844b022c2194203a60a38fa0fac2a3257907b62368d968337147428d8723013e35e442b40b5816a113c0cd40ab815606444e581ef21e503e6195886c815702ac07c8aaa83ab0f5c81041cd862e36e20e5c221130208ca0e2c0210276083a0d2c0bf034907060e090af044507063a583f3002906ae87584ff09e90616268861c8307011c06480c5000a1f820bcc04f0c7212b20a0c49b0d6a05020b0c6f70599055e2f981d2828f261474941418d5e14c4283413583de457c00d8919035a04d40d54119805e013c3ae875f20aa1e141be8f171eba15ac2108f671ede015424a840e821314740a085170db503e629c8aa681ef338c66d823919ad03ae15382a30792491c0c740e387aa25ac1ec40d988de119474a4091805e1a82042c0f301d5020618682d280ff02541018021012215d42d4866d0ce616b41b6903b06e604ec073832f065a01fc04280d901c6020206cc0850276080c2a6858f019e013c15282e1134e37d41b283ac8123025406c80f70c9e1b54177801d22a20bac90782030da20244150816106e60b3c07380e381f2038a07bc09501ee1d241b9873301b20244010810900e2093c04280f9248a013c14f83b30d7e06144a086c48213025407b874901ce02440e281c1004203fc28883730442193c81d867b0e3a03640f98203059e04248c482a10bda491c8e883f9047e0354719814706f5042607f84cb0e3a02540108109013a1a4c96a804f00420d2c0c287d482130e6430390bb0bd903de06c80950e09039e81d885481b302440e080950c9e080c37b86f106f2125c1cc832f241e07340ab85c901c603e42184091812a193c10180910dee1bc41bc80e706de0ba4197817902ae0b3449280d903ae0e6490780e301ee10c2071c29f0781036619583790406072c08c835b01c6319499e858d0c3502463278095012208ac1ad832d0daa075c1c580d901c7188400940d98122040a065c24515c9024608480950042037404880cb017a0a8482f92450459032e0488095053d)) (q (ReplayFast.packedGroup 6 0xd8403580b103561bc4261807f0042413c1b683ff23b60f02054c28f112e1ac435b8132805700ac05480ab0dfa10fa055c02b0116044c1f080ab09a20d3a055c02b0116044c00181988153006c01580ab0d72225c054807f06da0de486f91790bc200842d3808b15ce06cc07f809d015a161430985f90d9e03b41d3877f0c120ff40b640ab8056022c08983e10056022c08985a7015217742ea40a986e600ae08480a9069e02ac01581c4815702ac08480a90dee1bc407980b1017503ce08480a9004202ac1a7908d01160de43b191db11fa03cc1d381b3217903ce07983df080a1dfa079c9f101e502a61a78109015202ac37e81b70262022c1bc908d09a244340d98b4d0d4e1b1a054c109015602a2084c61d0157042405585a70961042605581090236022c8978240823717dc2c282472381042632e80ab811644bc3098109028a02aa084c08b225e0de41a781b3217a02dc05e91790c26019400d85a70e3a15842de85c90a2a140c2a4849b0c9a082409d81090456278c27e83a1023602cc7b8849d128502ae045912f069e02f403280ab0971051600d871b0b7e141c27d4131869e1bf401592b0825727a40938a3e822f045c57d40af822e2bec09880af15c605140fd83b302562bd44e6817d15fe2c041ec82710406464457c414582562bd40578ae3139a05f457f80211602475c1db865f0f621fb40bf8aef23222be429681ce82572b8c4e681e502fa2bfc34282ab028a04aa0bec1b1015e27341b38ae306ae014a057c11715f602bc098c74b215e4af2057cae3160204c408b8afb06da27340be895923e202bc1d9417d8262045c57d89b306d904c65718acd139a0d340294117939a2b8c1ab8117026214ec1d94131804214e4580412b82560eca08bd089022e3a42095c0211601045e844802103f5029e09880d2805b00b40108059896a016429c875080b34764016c02d0cae0fcc095802d0a8a045a016c02d0ea205f43a5852f0a82029c8578058814f45e436989470382085c053417d805a284c3a590af0257285450482d71261029e1b98052805b14ec487853312161b4c4d280a7071e111450a849d030205f422289a510ca21a40168a0f0256165c0294181942a0b5c50440a7934a285424e80a7030105f61b18a08814f1b4c0be8a0f095e04ac28e8c570e4e1c4c053417d81ca2854304886510d2219c0be8a0b0c5206c42e886150c262484504844506c600b20bec08b01ba06d40d887090cd6423c0158c64826b022c12c843301fe011c05b813502fa081a09ac08b09ad027612585e7056901a63c9825a808b222c6264019808a0aec02281a3033a08148af801b032e006426d806791564af200cc2050032019c320825480cf4af4022c019034606741028197026a0d740338430803308140d1819d048a075c1c2822f008a068c0ce820522be476400d806909660f9c0bb87730bd20062034c02101720274034848683af0e14117804503460674102915f23b2006c0cb8369047e097c0eb83e700420274243831125a5097e0d1819d048b0ac409a41d7808a06740cb81a3003608148af836903ae0e1411791d902ed075e2608773013e113c0eb423f817202fc22781d70ee605da117c1a3045e0dcc35c821a845f092c0d1819d040a457c117842b050e086a117c04f0442132c8e883768437400c74983151f310816102825f0576081610d91d9008a04841a192150e5604f4165822f0042145c35c82050346006c0cb819d0566106a117c045034645ec17f42298bd2140210dc04522f6068c010867905fd08164528717055e0bcc2ad8533221d08068f190dd0abd07f615081a3054507ee1da83b2838307041c74119875204620dac573036900be01784ce83a702545ec4091807a02420e5c01d09ed06f62d884be836f1bf400441b58afe18920c6c2010525057e3fc87f70eda1dd40af81b7031905563f7800d0579054606e808b0826442c883842b21764ab2085c08b01ba441c0a8815504e502a601083d0800f001c02dc08b0151001e00980070116016c0858dd1049e08fc064410b8116374404e80c90216055e64b850a8217004c003808b11ce016e6e880c904f200142118427013a023c110810b0492016a085c3d71f01016e1eb8fe51fee3c2c0ab8ee2800f016c04580c9000e001455e405b811637440648007002608fc04e82210492142c002830500b600f423282830b721daa02dc10b08a63b2c02d8e04821737f402d8ec2800f022c003810b0bde004c11080c91ba209e4047809d0846114c0298fdb1e0209240e98ed48217108c045800700a6374404e808f0192001413c8013044209240c1830502163f7c7678e0f00b716e402d410b8b6e042c0ab8f0300b6373a085ced91b8a016e01c8282800f004c11080070846022c0648dd104f2001404e8fd91eda3bf412481831da60c1402d82a91c2600e40da4007884600fc003809d01160312003c00701160322003c08b04f2004c6e8808f000e08847b48efb1fae09242f881d31da1001e6e8808f04f218242cc8013044218d4029824905420c140858a67023a1e0c76680071df1042e6e68e09021637020bac30d0901050e2ff860302e9012643584ec804b0a7c246400d808a00940e5800d06ce0104426400d804a0dcc022804101fe009402281bd0092121400684f903f607f403982cd0e66) (ReplayFast.packedGroup 6 0x7e1a780bf017a022c08b8133026202ec32d854909ca0fcc030935304a209648e789ff0ba24bac1f185e9003e07844d84061811606cc05b80bd024610c412a85d700c2173407c821e8177045c09980bb107904c67498279026104ce1fe904f023202ec1ee4117822e09e40548e930263000c800812f822e03942cf863703ee01547ff84211fb504b640c825482530f2c09f4125803223f2091c01b022501b62c9905b07110186030806d0861046e82786c282333eec08c904f2005046608c865b11050466011811120de12da08bc1a7028d042e0a1839704ed03d6006854e8197001419040b383660572025c08b00960492055c0450415029e51d80b30582029a008c4cb001a04ec09e917b004204341578011015622940a580cb024647c438b40cb8686015c21e40ab8022132c006813d021a02ac3924011899604ec06580110185032e265813b00420abc4148735015604bc1428add12b641b445240b5816a0abc010806f0a8204bc71040b5825e14fc710401180420abc09784cb002247c403b401183e2132c006917b002200640d1835110a5004626592bd001a07c401082af0cc60fdc1e4806b0d9614fc5768351257a00340f883f7079201ac8bd82bb1e7e0b7c4ad8329027a0434395917b0c8e0be40088f3b0046092c3ff9025083a18dc4bf40ab801a4852035c06b160e0b0c0358b52813b1bb47334069861a0bd46ef406780323c42025c01b04a100de1868e00803f27fc50189fb0d0a18fa00dc01f003600dc1f992bc806f007c0118037009e045c95e80f5009618e47508f3d05f63ea2025c6b900ce00dc02781170ba20ecc1a1865b0d7e09840df80ca806f007c00dc01b00ce008c01287e1100a093c1258037008e413c06280f508422b9c0d98331100e13142c640378046007c150803701ea0fc418d4037900a178400f80670b52008c3f080250542006c01b83c504d244a460b89f1127500de011864f00d224ea00fc01f257a0a44125808b003e1ae42d481d300ce03fc2c8804b059e03fc8ed81b306da0f4433a871504da1e042ff92d5006d012e2d486b900ce007c045829115ce03fc2c881d30b0a02741b6401f8d720db42d481d306e6092c02582970bc2019c05583410392070c00f827b00e6037a00fc589012e007c2ae8925018102ae2d486b900ce0dcc125804b016a074c14b839d00460d0c32d85d10d0202ac094809707e6183c9ae82fd117a11a4306863f11bd02ae35c86490b52019c1c2804b052e008c05581ad0842102c0de81b301db066c07640b5804604ec27581ac809716a401186b900ce0db41c2837304960a8c0e980b5009604261e58107a48e082a05ac6b90046413c3ac8045031d012e98686770cf20adc324804b0dc1019e2d486b9020e008433b864d043219e400f81d306da0dcc04e81c9038607440a9814f03d2042494080b500cd042635c8107004219e41b9801f043216a40e9836d013a07441c2802309d6006494f80eb2579041e35c85a900360dcc1258021083e40fc00c87e6807700ec6d640fb830e270a07ac07f0f5103ce157854500dd03b6156909c81d305a440a4087804607fc2e1808711364362043c087049644541f780650fde21ca043c0530bce085c1fa80870bca278a069c0e916da263c15f80d281d30024074808b05b103a64f980e916da27cc52680ed174203cc2828ba881e7022c4f989b322f22eb45d7868523320ef412e87b30ba21f9411e843081db29341f98ba911fe03b407a88a881db042c0a840e986ae2db2070c16906ae077c1da814905be0c9c1f5870b0e1a0fec08c40df81820f52063c0e101f6037c25940bb8116044a03bc6e300ed02c61e590c0800b000c00240ab8a8e11ac34e4015811602ac01f80b1018e00540ab80c8802b02c40458021002902c621381ac8157109c31640a985762a5c0589179015228544e08aad0e8e02aa058c0a9142a2704559873b07e62ab429e8172815302c40548444816302ec4e08363076e475c3d987b1103e1fb40168a64815700b40b940a9936602c40298aad016202a40748aa2815306c405887471382079444480a9154a000c055802d19b210441ce8801153e1edc8eb8ab281d327040968ed7142a02ee0108ab281630d5c4e040ab8ab2042c41640a9805a27044d98aad0362004c1a190e921121fe41ce876d094e06940c4406b92ba2c2415f897280c700348bd40599eae12741af402b899643e426640238006088a007c6370013013c0574003801e00240118003074a413c045804f0d7e07749a94023801216b4001802b01160de4897801b0d6613540d98431017e018c1f9813504b2090c496856d208e01641b5806b02c217f2004c08b0366000c004808b001e44bc015802304b216bc496837906d602ac05f8243127202a2055c4d5001102a6361823b0a4e1112035c5af05ba116a011c009001e134426a400f80560892004c61d00120e94001861d0fae00ac0458acb0862186c36784330bf206142038c65001e095c85884c709e9000e0018023005601ac045811311660dca011c08b00d6041a001c61d011600ac21880a90046022c0358113015211dc258898100060b74074912f03b2022c01581788153022c001806b09a203fa035c02b01160de405486fd003601ac00186b300c610c2035c02b011610cc3a1843101521bf405880e90dfa))) (q (q (ReplayFast.packedGroup 6 0x23e06e80c9020a008c037808f0166049c11980b5018a03f40798a29071d03f6030827900460d0c6da8e29000e18dc1ed8ce102de383204dc1270165023e04d8097019201cc037814b011e0374082806101b2022c07e8151016233f429d80ff1ff903f611082790046045407981d508ce0f5432f83751c4e40947548f0901fa09948568a6680fb197c03e415187961d2c2918872813701bc0a5809b01ba041401185b124a6139428d81d305fa1e3c146845d0a5e384409389fc829f20dc43940fb992a402a001c00301f500c600180308023000c346400180020042035c00100d502d600080b48297000410640f3800203ca0a3c00103e9051600181ae8287000429241418002060a09fc003115504d600084dc8267000c28441318002076a037c00100dd04be00186e08257000421e40c38002030a092c0010609048e00084a0822f00040fc411580020aba089c0011ba1043e001841e8217000c40740d180020342082c0010f25040e000841681ff00040bb40f980062372077c001225103b600092bc81cb000c0b840dd8002102a06cc001170d03560008c14819b000c37340c980020aea063c00112b50316000855a817f00044ed40b780022292059c00105e502c60008716812f0004414408b8002305a043c003089d01fe00080c480c3000406440278006009a02ec001131101660008994809700044bf402d8002268200fc0011345000e04b800187e6022c07f800103de02fc0594001816e012c01680c700b2022c091811307e6008c00080d5010e06cc066800300fe19cc33580b10ec2200c37c801f03fe187c02e4003805a012c06a80cd00b20184001808b02460d3c1f9802300020f0c401852907aa0a5c0c880e70c31033603080cd00060fcc5dc8bc714b60aac5bf408780b200b405b80030116044c1f980230002021c06c86730b620f0c1ec810507263eb2043c04b005a031c06e834f0d26021c02c80030116044c1f980230c9619ac3278697078604146fa8e7506023c8206cc02d009601640458123069e164422d90bb0449031e030836d00b101860258059011600b40918113069e089482784e50862105406380610b21012e1f980011c660164016834f06f60334056834300960d9c1c889df12c5012e0458059005a048c02592390116007c01640cd87e6000c4eb40c7818e0162001c08b00b200b4089865b02460d0c00080b7019a000c24e8863136210c420a80d503c214ec4f489fb0e8e08040638a02800703640668059011600b40918431082a039429d802d019a035407680d9000212740018bbe81db03640668059011600b40918431082a0394000853b093a000c2828b84800700b405b808b00b2044c1a1824d0cde4b7c82780031c41039606680b70116016401681130002127443b8a5f018f05c435886b70ce219a406340d9819a022c02c802d0226196c09183430002039424e843101aa102406c8a5281cb079c02c834f015a0d0c29d855f024e057a06ac0590116048c58c40cd87e6000406a837b069e02b471980cd1175036639f80a2816f0164045802d0246044c1a792530449021e02c808b005a048c089863b044900b602c8373005a022c31581b100b2008c043834f01b20a8404581b306d202dc195810a81b300b44e589810095021e01680590116021c00d89cb130210c2043c1b1069e0a5c04581b300b20da4016808707aa03644e580e50656235206cc08707aa01641b4808b03620d3c573831d052e06cc01680ed0656170c4c0827b0b560362076c08b0c55021e0d88749011600b407280870c550396247805881b3022c21540b38002022c05940cd87e6000429d837a805b00b400080a9093a0fcc1a780a9015a2a544df8a130e8a0652063c53108b502ce57381b3009e147c1a5409d81aa0d5c719405980a6027402c80010166263424e80a9011608d2059c08b217d016602c8000813b0d3c063809d03fe07cc0458a7922f242bc38d80cd04b244ec05f80b70166040c494858f02d6072c88083d50971033602781f314f203ba063c09d03e6022c0d98981084a012a04ec053018e134c4d98a85215e1c6c9a4809c818f022c251409d81160cec19f8153022a09ca034c979162901562a180690139012e04584308007422409540019d2603342cf834f0096000c01180c70002022c07280d901da345c007835900aa3f74458802e81db0004045801f03610366001800102490336011900080970004001808b024606c2001c04b0006098a025c08b019a031c0258cdd1b62000c70d804f025d012e029830d0002022c0d880f901b216ac0118e9901fe06cc02592eb01da013c2e190bb1d2a0fcc43c810e81f30334045935281db008422840d9819a014c06380010116000c68b836502b21afa066d04f07fa04641ee40c78002002205ec1191c2902ee2d881d28063031c82b402f85aa3862015c3c70546099c6024029895237d200fc04b04a900060458d130176007c000802f0062022c0d9834f016e02fc05e8003157a215c06e8029036a03b40668141005613b43cd4031869e02fc42c402f8176007c7dd8031000603e400d8fc1093210043e0878b005e036474c40f98002022c9a982b880030004110834f003e3eec05f82791d2624ac265813a800302ec04581230442007c7dd80e504f24d4c000875f0f0a0df474940bb844a) (ReplayFast.packedGroup 6 0x388a01ac00902ea014c011802f009e069c04980350c6e033c01e837d12561e1482985d900da1a7c03b40cf805e008c004817500a63804049c01b0b3a002402781a70626299c3c290531f5218dc054809304923af200ac0151f4d02760ba8052805f002402781a7005e0104088917b0046132c495809d011a0c1c070809900a50276017805500ce002402984e102a50156011800901c100be0198009809e00241fe801f004600bc02a84230232033c082805305ea40dc057863b079207f48ec831f0139033e004802f00aa11c40298007001200bc1fe8119003e033c0f68009005e0154011801f0881033e017800900aa0ff408c80cf08da0c8a067c00907fa00bc08c842300aa008c80f81651296036202ac04300460ff48bd811109d6108c837811901da25ac50382a3063e195432980ff23b21062017c037000e00ba01cc1bd013e228a017c009006e015405d8023003e108c01c80cf1c5a07b401740cf803e008c1b281a70b32033c698907d08da1e144068e0a819f34cc70d894b1c1d00e6011801f060200e46ad86d71e8900e61808039009e069c2cc92330f0a414c06786370152047404982491d65033e79a8bd71e5502ee01180bb085a03c49124055806e008c02a859b10e2389c18180cf000e3492067c3030dad015601b8009000e008c00f804f00aa02bc4b581070545015607d831906c900de029830d006e012670a84691c4100de186803580463892004c04f034e00d40208037020a002449584cb04dd00260048035006e04140b34037806a010402781a7006e24ac265862d034604d201bc0090d9900d601a80070c5900d6004802300a6015409782f5061a11bc6ed400980460024020917b022241bc01a80fd0092051a01ac009022241bc020917b0046014c07c802304fa0c3c0d3804f099624ac6bf80350f0a414c09d80151fa50026011804f034e002449584cb006e001c0678095027e19e2067c5a108e60a0201bc04f034e002400a837d0f0a414c49584cb00a604f418680950cf21a7c01b85d91c4500de186801500460d92004c009000e00da004c03702720254011813f0432006c0a6800912d613e44fb80cf244905360118594827f10b435b86b1244a22044b584bc8273008c00a8139027e002201bc03700a504fe4b584f9248e1a1a09cc1390c6e381418c901e825f144c02940f993ee03b2078c381000e051a05ec0830fd6044409f40ab8d220d9c8f781cb027d017600d82fe803f03242f4811700a6007c00d83fd017900b607c812e803f006c00f8099000e00ca00fc01f01da176c01182a3004602aa00fc427084203b400d85ab017222dc6698023003e03c4236814c803f008c13c801f203e1aac75082370949007e439863900460a8c4b5831f00ba007c82f846d1b01007e016865f003e356407f40bd9d26400c10d83190179056601191e700c225aa0abc0b50e920f2c2954153861e3e3a06bc0d7106505463d68394829b407c672831919e903a630580e882970c0467f40298f321eb401440ad815a0312045c08b026d04f60408053111e36ca040c08100a504ee011901f0c6e262c7f184231f9904e60f18e02826b022c09c4105813203f607e813b09d213ac011818f008a051a07ec0f309d6006401180eb01d903ce0628001016503a606990a709bd038615380ec81bf0bc40a540c3813e030a06cce8706063caa066c09f0d85030e01180b5161e033451440b98bd2032205ac09f00460ec406481a92291027e04f866f004204ec056c0b50165027e33780c48137008c1464077899601da04cc0190209024600e82e6811f1b8c0f5407f822a197c04b407d822e014a03ac00d027901a63f080f480c30444033405b80c2001c0118134807708b4048803a8097338403c8e0c800f0324003804b0042016c3a781a10aa1016e025871d000e00841ce83430e9a0d9c07680c3079201ac08a80c700b602c407f849d0246127c59b814d00b1016e03581150166031c365814905be47c406180b10a721ebc14d9093064a01a2025c04b0452001c00c80ed009602cc05a80c5004204540d08a7901621ce41e4806b0d960d9c06380c301720d0c0388999090602dc95082c50245012e0038021073a0d0c025865b022a025c05992c5220602c2025c00701da0f240258837003213c40a1404b800e008400c91030162045404b853900f900fe62f879c800f03240828061011e00fc1e5807f00961e7412a805b000d012e030803f020a032404780ad00fe01bc1e5806b02d20e741a1804b00e60db409880b3024e062c3bb876d00ea0ccc34d82550bea02da03ac06f024e008c06f80b500a2166c961823908de36d2025c02306860d9c05980c7024e0b7c0a480e11bbe377403a8637009501fe011801b0cb2006c11083cb106e09e421a895f014e23b201fc39d013601fc01f808f0192041406c839d07aa027c12a801b01320376059806f022a115c04b409984aa006c1b380b3022a23ac43980c501320d5204fc0ad0496216c1a180e70c3202cc079806f022a025c093873504e2064c0ca883116f501fe047810500fe027c01180b300de049c9a1400780460d0c0038daf0166049c037409b815a0d0c05b80f300de3464059408f808e0374064810500c2022c056808f003617a421081b900de025c04d8e270cbe04541e58d5900d602c44ef80ff01d1)) (q (ReplayFast.packedGroup 6 0x1e00180f30006026400880c90006000400281050b660d9c1a1800d024213e405980eb018e0524098813700de120c05b812d00e2056c3b4879f0f4a01ac0948269022a042c47d80b0800702b400880c90006002412c8089000a014c0008021216e4634003812b04261a44072810304d602ac2f6897c8013001c008866900060a2406480210002001402982a30256084c8688274800f00443618003815a000400884330852004c0418003007e005c0038297031a00bc20a80fe800f001400382a0800700140008011086610b427986a3000e421401440018022000c08d800301e600440648367000604143728a890132030c62885db001a001415382a3096e04041dc800101fe3134018819080070044002800b0542000c3618039216e033402285190011002e00880030d8600e485b80cd02020026008805318a202cc08a80b106ae023c091801c800700440648367000a000c05a82a70046002405084230196005c007800b0b6211f4068400f800a0a9c1508011080605048f880ff063e0514184858101210026002800300460044064825500121a24007815100f618dc42e8034801300440648255000a000c15380470fc20a840a080330d6e1ac401c818d0a6a171c10a88270fce16d40528027071a047a001c01101920d9c00280030012010c2a4800ba406034c16881628013000c01b8011013e16c428b80c904aa0d9c1724003802203240028403080a001c01e80a10846002404f80390cd202ec001800b01fe12da004c00706ce00ac004403d800a001c15184050022032412a80370d6e027c01c818d0cd20854413833d06e100de00880c904aa00140038367006e0f245f78008806f0044372800701920d9c002800902ae038a004c0091bad004608b80108043094c064401180a600440798020804b029c01e4021815a00460028011004202641534021800e001412d8011020a003400285db01320a8c012804d006e008403f8045037500de15183af189a082a008c037002200143f082a1054e0dcc02080cb02261e8c626831a8083039c49d4011800a1f84153837306da1014201814101be021c019803917b2043c1088010806f001c01b803f800a096a014c051005211cc2cd403786e6100c01b803f0042476433b874f02f500fe059806f024e00f201bc005000e0a8c01b80dd0792041a01bc005000e0424151403582c6034a017c13300b5000600080d6805300041dd4023800239ba00ec0011d29005e0008e92802b000406980e91d41003e00081cd1d5d002e2a88c510386043a004c00908da000475040099a8a00060648001003a003c000800904b2008c092801f00a60bd400a800b1aae11cc79e401580161b32007c0370003002c000800f00ba002c02f8fa7020a0052007c0070046096c00380230002007c0078105002e002c2204017801e0414000801f0016107400f8017060611d46d1401780161b5c6ad400f8002007c00591b88003003c04c8001001624ea007c001004a03b2000c007002e041400580090756005c110800f020a00240278c2924661e243df800b016600041f68166802f001c02785d10046002c00b878f015d005e2e8800f0052008c004842f0812196c12a834324720f6c19980b3012e01cc06081150e6a028c05b89690461003e0038017001e0c0c082802f0046407a017cd9b08da400a007c0ed00460a8c0118017020a176c022800e802f001c0178301002e013c01480390cb617442cc834300f200d4004825500460d0c91c83db20da0d9404280b3012e016405f80a2806b16641a18079004600246958e0f08ea012a017c00b1aae1b5c04d40298046001c00588710b36389c18186d71a4900760058034802f002c004814b19bd00560058964801f002c796832308c23cf2005c0c9002a002c00f800904b2095400780610066497406a925d002e0074005832b244a008c150838d08fe087c26180df08910056005801f00120964003800f81da002c00f800904b2095419580230055002e0648015001e00bc265800b00c6002412a801b099619940e381428017132c42e832b0b9e0104014811122f6002c01f4041a0f602d4328402f802a00bc0888023001e019c070402f802a003c017803b803600ca017c0090076013c11080150046003c12a859d11623c5c3c2892b20a600bc18980f71bf638145348e02805f00246858fa71f1a29a47c1401581920054007800904a2008c04e811101da0c2c15340158192003c0048259004609442e180150c9e2fa406d91ef013a01a40764015801e008c10780ed0fc203bc153400f81da003c00a8023000e00aa007c00f002a0e0c00480c902ba067c00780150ace15fc004884904a10056064800f002a03b4082811102b21f6403a4015801e00540cf800901b6008c12891ef066a03b407a854b03f900560aa800f8192003c00a801b0012095420680e70036002412a925d002e0cac35b821c802b032400780950c9e002412c80b92201003e00780070101003e011814710d613cc21a80c4801300540178105001e002401ac053060e0bd478d402f802a015400780090132214a00ac0091276003e004804f034e00bc01a804122f6041401184cb09d6014c49583071f1a096c00a800f0c6e02f40544035806a00240468313007b008c0248e24806b00240ba802f00a6006c01a8fa70626) (q (ReplayFast.packedGroup 2 0x179c0aa8b1f06da00b404c82270545000e001803b0001000e00280030002007c00d83c900ca116400a814f09e5000e000803b0002007c00d80c90bd221cc012895f01b900060088003000e1b0c06680090a2e008400090ed001a45ec03a810d00ae087a004c003001a001c01080090c82022a004c001007d) (ReplayFast.packedGroup 1 0x768001000602e403e40038006001c0028001003e00640754007800202e4001800d0002007c00283730496)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29432 : (runProg 6 (evenMask 217) (s29432,get4 s29432 0) p29432).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h38 h44 h76 h82 h87 h88 h90 h96 h100 h102 h104 h108 h110 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29432 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R (R (R Z7825 u44 44) u104 104) u108 108),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5052 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1736 u36 36),Z6110,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2743 113),(R (R Z7132 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u100 Z174 100),(R Z4210 u96 96),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u24 Z1080 24),Z5243,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2015,(R (R Z6550 u44 44) u108 108),Z2015,Z2015⟩,⟨Z3018,(R Z7254 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4664 u120 120),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1296 26),(R Z5416 u120 120),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2230,Z6818,Z2230,Z2230⟩,⟨Z3225,(R (R (R Z7469 u44 44) u104 104) u108 108),Z3225,Z3225⟩⟩,⟨⟨Z671,(R Z4857 u96 96),Z671,Z671⟩,⟨Z1478,(R Z5748 u96 96),Z1478,Z1478⟩,⟨(R u113 Z2532 113),Z7008,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3463,Z7685,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R Z7849 u110 110),(R u65 Z30 65)⟩,⟨Z970,Z5084,Z970,Z970⟩,⟨(R u100 Z1847 100),(R (R Z6206 u82 82) u104 104),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R (R Z7163 u44 44) u108 108) u110 110),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4298,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1124 u82 82) u88 88),Z5294,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u38 Z2046 38),Z6622,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z3086,(R (R (R Z7285 u44 44) u82 82) u108 108),Z3086,Z3086⟩⟩,⟨⟨Z459,(R Z4733 u76 76),Z459,Z459⟩,⟨(R u26 Z1314 26),(R (R Z5485 u87 87) u120 120),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2347,Z6881,Z2347,Z2347⟩,⟨(R u127 Z3253 127),Z7586,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z711,(R Z4901 u120 120),Z711,Z711⟩,⟨Z1502,(R Z5840 u120 120),Z1502,Z1502⟩,⟨(R u49 Z2549 49),Z7034,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3575,(R Z7717 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3992 u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z987 24),(R Z5146 u96 96),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1913,(R (R Z6331 u44 44) u108 108),Z1913,Z1913⟩,⟨Z2912,(R Z7191 u82 82),Z2912,Z2912⟩⟩,⟨⟨Z290,(R Z4426 u96 96),Z290,Z290⟩,⟨(R u24 Z1191 24),(R (R Z5324 u87 87) u120 120),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2128,(R (R Z6686 u44 44) u108 108),Z2128,Z2128⟩,⟨(R Z3120 u108 108),Z7352,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4769 u87 87),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1393,(R (R Z5605 u96 96) u120 120),Z1393,Z1393⟩,⟨(R u38 Z2366 38),(R Z6909 u82 82),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3271 63),(R Z7627 u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4934 u76 76) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u26 Z1518 26),(R Z5863 u120 120),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2623 113),Z7060,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3641,(R Z7752 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4108 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1045,(R Z5191 u120 120),Z1045,Z1045⟩,⟨(R u38 Z1934 38),(R Z6466 u104 104),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u26 Z2981 26),(R (R Z7231 u82 82) u104 104),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4540 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1273,(R Z5369 u96 96),Z1273,Z1273⟩,⟨(R Z2159 u44 44),(R Z6744 u110 110),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3175,(R Z7392 u110 110),Z3175,Z3175⟩⟩,⟨⟨(R Z589 u44 44),(R Z4806 u87 87),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1411,(R Z5727 u96 96),Z1411,Z1411⟩,⟨Z2478,Z6972,Z2478,Z2478⟩,⟨Z3357,Z7650,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4988 u76 76) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6011 u44 44) u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u100 Z2683 100),Z7106,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3710,(R (R Z7789 u44 44) u108 108),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R Z7830 u104 104),(R u1 Z18 1)⟩,⟨Z922,(R Z5062 u96 96),Z922,Z922⟩,⟨Z1765,Z6138,Z1765,Z1765⟩,⟨Z2753,Z7137,Z2753,Z2753⟩⟩,⟨⟨(R u100 Z183 100),(R Z4242 u120 120),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u24 Z1087 24),(R Z5247 u96 96),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R Z2024 u104 104),Z6559,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3037 63),(R (R Z7265 u82 82) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4680,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1300 26),(R (R Z5451 u87 87) u120 120),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2238 u108 108),Z6827,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3229 u110 110),(R Z7485 u110 110),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z691,(R Z4880 u120 120),Z691,Z691⟩,⟨Z1482,Z5819,Z1482,Z1482⟩,⟨(R u113 Z2536 113),Z7015,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3495,(R (R Z7692 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨Z974,(R (R Z5099 u87 87) u120 120),Z974,Z974⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R Z6218 u82 82) u110 110),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u63 Z2814 63),(R Z7168 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4303 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1130 24),(R Z5304 u120 120),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2084,(R (R (R Z6636 u44 44) u104 104) u108 108),Z2084,Z2084⟩,⟨(R Z3095 u44 44),(R (R Z7289 u82 82) u110 110),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z472,(R Z4744 u76 76),Z472,Z472⟩,⟨Z1366,(R Z5490 u87 87),Z1366,Z1366⟩,⟨(R u38 Z2353 38),Z6891,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3259 127),Z7596,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z4906 u76 76) u87 87),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u26 Z1506 26),(R Z5847 u120 120),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2569 113),(R Z7041 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3593,(R (R Z7725 u44 44) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4024,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1004,Z5173,Z1004,Z1004⟩,⟨(R Z1920 u102 102),Z6414,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2940 113),(R Z7200 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z297 u102 102),Z4456,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u24 Z1195 24),Z5345,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2135,Z6706,Z2135,Z2135⟩,⟨(R u63 Z3127 63),Z7359,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4779,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u26 Z1397 26),Z5639,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6915 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3291 127),Z7633,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4941 u76 76) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1534,(R Z5870 u120 120),Z1534,Z1534⟩,⟨(R u113 Z2634 113),Z7071,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3649,(R (R Z7760 u44 44) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4123,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1058,Z5206,Z1058,Z1058⟩,⟨(R u38 Z1938 38),Z6482,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2994,(R Z7237 u82 82),Z2994,Z2994⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4544 u96 96) u120 120),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1282 u90 90),Z5393,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2172,(R Z6752 u82 82),Z2172,Z2172⟩,⟨Z3199,(R (R Z7429 u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z621 15),(R Z4811 u87 87),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5731 u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6977 u44 44) u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3432,(R Z7660 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5009 u76 76) u96 96) u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u24 Z1617 24),Z6042,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u100 Z2693 100),(R (R Z7113 u44 44) u108 108),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3724,(R (R Z7799 u104 104) u110 110),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R (R Z7835 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z951,Z5068,Z951,Z951⟩,⟨(R Z1789 u36 36),Z6159,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2775,(R (R Z7147 u44 44) u108 108),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z200 1),(R Z4269 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1091 24),(R Z5262 u96 96),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2029,(R (R Z6582 u44 44) u108 108),Z2029,Z2029⟩,⟨(R u127 Z3051 127),(R Z7271 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4704,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1304 26),(R (R Z5459 u87 87) u96 96),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2301,(R (R Z6858 u44 44) u108 108),Z2301,Z2301⟩,⟨(R u63 Z3237 63),(R (R Z7573 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z695,Z4889,Z695,Z695⟩,⟨Z1493,Z5828,Z1493,Z1493⟩,⟨Z2541,(R Z7020 u104 104),Z2541,Z2541⟩,⟨Z3501,(R (R Z7700 u44 44) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z978,Z5125,Z978,Z978⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R Z6230 u82 82),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u127 Z2849 127),(R Z7177 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4326 u87 87) u96 96),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u24 Z1183 24),(R Z5310 u120 120),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2112,(R (R (R Z6674 u44 44) u108 108) u110 110),Z2112,Z2112⟩,⟨Z3101,Z7321,Z3101,Z3101⟩⟩,⟨⟨(R u26 Z478 26),Z4751,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1375,(R Z5495 u87 87),Z1375,Z1375⟩,⟨Z2358,(R (R Z6896 u44 44) u108 108),Z2358,Z2358⟩,⟨(R u127 Z3263 127),(R (R Z7614 u104 104) u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4918 u76 76) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1510,Z5853,Z1510,Z1510⟩,⟨(R u113 Z2575 113),(R (R Z7046 u82 82) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3615,Z7730,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4038 u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5179,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u38 Z1926 38),(R (R Z6431 u44 44) u108 108),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2952 113),(R (R Z7220 u82 82) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4502 u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1199 24),(R Z5352 u96 96),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2143,Z6721,Z2143,Z2143⟩,⟨(R u127 Z3152 127),(R Z7370 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4784 u87 87),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1402,(R Z5659 u96 96),Z1402,Z1402⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6936,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3317,(R (R Z7638 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z751 79),(R Z4951 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5947,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2647,Z7095,Z2647,Z2647⟩,⟨Z3679,Z7766,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z141,(R Z4146 u96 96),Z141,Z141⟩,⟨(R Z1071 u87 87),(R Z5215 u87 87),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨(R u38 Z1942 38),(R Z6518 u110 110),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z3005,(R (R Z7244 u82 82) u110 110),Z3005,Z3005⟩⟩,⟨⟨(R u24 Z370 24),(R Z4552 u96 96),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1287,Z5401,Z1287,Z1287⟩,⟨(R (R Z2185 u108 108) u110 110),(R (R Z6760 u82 82) u110 110),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3208,Z7445,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z646 79),(R Z4838 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5737 u96 96),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2524 49),(R (R Z6987 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3439,(R (R Z7669 u104 104) u110 110),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5033 u76 76) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6082 u44 44) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2707 49),Z7117,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3739,(R (R Z7810 u44 44) u108 108),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R (R (R Z7845 u44 44) u108 108) u110 110),(R u65 Z26 65)⟩,⟨(R Z965 u87 87),(R Z5073 u87 87),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨(R u100 Z1799 100),(R Z6190 u82 82),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2801 u120 120),(R Z7155 u104 104),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4282,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1111,(R Z5266 u96 96),Z1111,Z1111⟩,⟨Z2038,(R (R Z6611 u44 44) u108 108),Z2038,Z2038⟩,⟨(R u127 Z3062 127),(R (R Z7276 u82 82) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4716,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1308 26),(R (R Z5463 u87 87) u96 96),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2342 u110 110),(R (R Z6876 u44 44) u108 108),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3248 127),(R Z7581 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z703,Z4894,Z703,Z703⟩,⟨Z1497,Z5834,Z1497,Z1497⟩,⟨(R u49 Z2545 49),(R (R Z7029 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3536,(R (R (R Z7713 u44 44) u104 104) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3978,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z983 24),Z5137,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1885,Z6298,Z1885,Z1885⟩,⟨(R u24 Z2875 24),(R (R Z7184 u82 82) u110 110),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z281,(R (R Z4358 u87 87) u120 120),Z281,Z281⟩,⟨(R u24 Z1187 24),(R (R Z5316 u87 87) u96 96),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2119,(R (R Z6679 u44 44) u108 108),Z2119,Z2119⟩,⟨Z3112,(R (R Z7338 u44 44) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R Z507 u76 76),Z4762,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1388,(R (R Z5503 u87 87) u120 120),Z1388,Z1388⟩,⟨(R u38 Z2362 38),(R Z6904 u82 82),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3267 63),(R (R (R Z7623 u44 44) u108 108) u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4926 u76 76) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1514,(R Z5857 u120 120),Z1514,Z1514⟩,⟨(R u49 Z2598 49),(R Z7051 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3620,Z7746,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4078 u76 76) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5186,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u38 Z1930 38),Z6446,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2961,(R Z7225 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z328 79),(R Z4532 u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1203 24),(R Z5365 u96 96),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2153,Z6736,Z2153,Z2153⟩,⟨(R u127 Z3163 127),(R Z7381 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z579,(R Z4796 u120 120),Z579,Z579⟩,⟨(R u26 Z1407 26),Z5688,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2454,(R Z6967 u110 110),Z2454,Z2454⟩,⟨Z3324,Z7644,Z3324,Z3324⟩⟩,⟨⟨Z758,(R (R (R Z4963 u76 76) u87 87) u120 120),Z758,Z758⟩,⟨(R (R Z1552 u90 90) u96 96),Z5978,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R Z2672 u36 36),(R (R Z7102 u44 44) u108 108),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3691,Z7774,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4190,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1076,(R Z5220 u87 87),Z1076,Z1076⟩,⟨Z1977,Z6539,Z1977,Z1977⟩,⟨(R Z3014 u90 90),(R Z7249 u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z390,Z4652,Z390,Z390⟩,⟨(R u26 Z1292 26),(R Z5409 u120 120),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2189,(R (R Z6774 u44 44) u108 108),Z2189,Z2189⟩,⟨Z3216,Z7453,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z657 79),(R Z4853 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1464,(R Z5743 u96 96),Z1464,Z1464⟩,⟨(R u113 Z2528 113),(R Z6997 u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3456,(R (R (R Z7678 u44 44) u108 108) u110 110),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5043 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6091,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2732 113),Z7127,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3760,(R (R Z7819 u104 104) u110 110),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,(R (R (R Z7826 u44 44) u104 104) u108 108),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5054 u76 76) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1752 100),Z6123,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2744 113),Z7134,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u100 Z177 100),Z4228,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1081,(R Z5244 u120 120),Z1081,Z1081⟩,⟨Z2016,(R (R Z6551 u44 44) u108 108),Z2016,Z2016⟩,⟨(R u63 Z3023 63),(R Z7255 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4668,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1297 26),(R (R Z5432 u87 87) u96 96),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2235,(R Z6822 u104 104),Z2235,Z2235⟩,⟨(R Z3226 u110 110),(R Z7472 u104 104),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z688,(R Z4858 u96 96),Z688,Z688⟩,⟨Z1479,(R Z5749 u96 96),Z1479,Z1479⟩,⟨(R u113 Z2533 113),(R (R Z7011 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3488,Z7688,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R Z7850 u110 110),(R u65 Z31 65)⟩,⟨(R u24 Z971 24),(R Z5085 u120 120),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u100 Z1848 100),(R Z6210 u82 82),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2806,(R (R Z7164 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z233 65),Z4300,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5295 u120 120),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2050,Z6623,Z2050,Z2050⟩,⟨(R Z3092 u44 44),(R (R (R Z7286 u44 44) u82 82) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4734 u76 76),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1341,(R Z5486 u87 87),Z1341,Z1341⟩,⟨(R u38 Z2350 38),(R Z6884 u82 82),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3254 127),Z7587,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z714,(R Z4902 u120 120),Z714,Z714⟩,⟨Z1503,Z5842,Z1503,Z1503⟩,⟨(R u49 Z2550 49),Z7035,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3578,Z7722,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4002,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z988 24),(R Z5147 u96 96),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1917,Z6402,Z1917,Z1917⟩,⟨(R u49 Z2920 49),(R Z7192 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z294,(R Z4428 u96 96),Z294,Z294⟩,⟨(R u24 Z1192 24),(R Z5325 u87 87),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2131,(R (R Z6687 u44 44) u108 108),Z2131,Z2131⟩,⟨(R Z3121 u108 108),Z7354,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z512,Z4771,Z512,Z512⟩,⟨Z1394,(R Z5606 u96 96),Z1394,Z1394⟩,⟨Z2367,(R (R Z6910 u82 82) u104 104),Z2367,Z2367⟩,⟨(R u63 Z3272 63),(R Z7629 u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4935 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u26 Z1519 26),Z5864,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2624 113),(R (R Z7063 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3642,(R Z7753 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4110 u76 76) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1046,(R Z5193 u87 87),Z1046,Z1046⟩,⟨(R u38 Z1935 38),(R (R Z6473 u44 44) u108 108),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u26 Z2984 26),(R (R (R Z7233 u44 44) u82 82) u108 108),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4541 u96 96) u120 120),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1274,(R (R Z5370 u96 96) u120 120),Z1274,Z1274⟩,⟨(R Z2162 u44 44),Z6745,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3177,Z7395,Z3177,Z3177⟩⟩,⟨⟨(R Z590 u44 44),(R Z4807 u87 87),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1413,(R Z5728 u96 96),Z1413,Z1413⟩,⟨(R Z2479 u44 44),Z6973,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3359,Z7651,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z763 15),(R Z4989 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6014 u110 110),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u100 Z2687 100),Z7107,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3716,(R (R Z7790 u44 44) u108 108),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R Z7831 u104 104),(R u65 Z19 65)⟩,⟨Z938,Z5065,Z938,Z938⟩,⟨(R Z1786 u36 36),Z6147,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u38 Z2767 38),(R Z7138 u104 104),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u100 Z186 100),Z4250,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u24 Z1088 24),(R Z5255 u120 120),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R Z2025 u104 104),Z6562,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3045 127),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4682 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1301 26),(R (R Z5456 u87 87) u96 96),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2240 u108 108),(R (R Z6834 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3232 63),Z7486,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z692,Z4881,Z692,Z692⟩,⟨Z1490,(R Z5820 u120 120),Z1490,Z1490⟩,⟨(R u113 Z2537 113),(R (R (R Z7017 u44 44) u104 104) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3496,(R Z7693 u110 110),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z975 24),(R Z5100 u87 87),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R Z6219 u82 82) u110 110),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u63 Z2815 63),(R Z7169 u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z244,(R Z4304 u120 120),Z244,Z244⟩,⟨(R u24 Z1132 24),Z5306,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2104,(R (R Z6655 u44 44) u108 108),Z2104,Z2104⟩,⟨(R Z3096 u44 44),(R Z7290 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4747 u76 76),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1369,(R (R Z5491 u87 87) u120 120),Z1369,Z1369⟩,⟨Z2354,Z6892,Z2354,Z2354⟩,⟨(R u127 Z3260 127),Z7603,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z721 u110 110),(R Z4908 u76 76),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u26 Z1507 26),Z5849,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2570 113),(R Z7042 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3601,(R (R Z7726 u44 44) u108 108),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4032,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1005,Z5174,Z1005,Z1005⟩,⟨(R Z1922 u102 102),Z6418,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2943 113),(R Z7215 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4458 u120 120),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 Z1196 24),Z5348,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2136,Z6713,Z2136,Z2136⟩,⟨(R u63 Z3128 63),Z7360,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4780,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z1398 26),Z5643,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6916 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3293 127),Z7634,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4945 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1535,Z5883,Z1535,Z1535⟩,⟨(R u113 Z2635 113),Z7072,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3651,(R (R Z7761 u44 44) u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4126,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1059,(R Z5209 u87 87),Z1059,Z1059⟩,⟨(R u38 Z1939 38),Z6494,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2997,(R Z7238 u82 82),Z2997,Z2997⟩⟩,⟨⟨(R u24 Z365 24),(R Z4546 u96 96),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1283 u90 90),(R Z5394 u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2182,(R Z6753 u82 82),Z2182,Z2182⟩,⟨Z3200,(R (R Z7439 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z622 15),(R Z4812 u87 87),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5734 u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u49 Z2509 49),(R Z6978 u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3433,(R (R Z7662 u44 44) u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5010 u76 76) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1629,Z6050,Z1629,Z1629⟩,⟨(R Z2695 u120 120),(R Z7114 u110 110),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3733,(R Z7800 u104 104),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R (R Z7836 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z952,Z5069,Z952,Z952⟩,⟨(R u100 Z1796 100),Z6163,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2788,Z7150,Z2788,Z2788⟩⟩,⟨⟨(R u1 Z201 1),(R Z4270 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1092 24),(R Z5263 u96 96),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u38 Z2032 38),(R (R Z6583 u44 44) u108 108),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z3056 127),(R (R (R (R Z7273 u44 44) u82 82) u104 104) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4708,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1305 26),(R (R Z5460 u87 87) u96 96),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2319,(R (R (R Z6864 u44 44) u104 104) u108 108),Z2319,Z2319⟩,⟨(R u63 Z3239 63),Z7575,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z696,Z4890,Z696,Z696⟩,⟨Z1494,(R Z5829 u120 120),Z1494,Z1494⟩,⟨(R u49 Z2542 49),(R Z7021 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3505,(R (R Z7707 u44 44) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,(R Z5127 u96 96),Z980,Z980⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z6247,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z7178 u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨Z268,(R (R Z4328 u87 87) u96 96),Z268,Z268⟩,⟨(R u24 Z1184 24),(R Z5311 u120 120),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2113,(R (R (R Z6675 u44 44) u108 108) u110 110),Z2113,Z2113⟩,⟨Z3106,Z7323,Z3106,Z3106⟩⟩,⟨⟨Z492,(R Z4753 u87 87),Z492,Z492⟩,⟨Z1376,(R (R Z5496 u87 87) u120 120),Z1376,Z1376⟩,⟨(R u38 Z2359 38),Z6899,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3264,(R Z7615 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z727 15),(R Z4919 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u26 Z1511 26),(R Z5854 u120 120),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R Z2593 u82 82),(R (R (R Z7048 u44 44) u82 82) u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3616,(R (R Z7743 u44 44) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4040 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5180 u120 120),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u38 Z1927 38),(R Z6434 u110 110),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2953 113),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4524 u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 Z1200 24),Z5356,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2144,(R (R Z6726 u44 44) u108 108),Z2144,Z2144⟩,⟨(R u127 Z3153 127),Z7375,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4788 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1404,(R (R Z5660 u96 96) u120 120),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6941 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,(R Z7639 u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4955 u76 76) u87 87) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5954,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2658,Z7096,Z2658,Z2658⟩,⟨Z3680,Z7767,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z152,(R Z4148 u96 96),Z152,Z152⟩,⟨(R Z1072 u87 87),(R Z5216 u87 87),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u38 Z1943 38),(R Z6519 u110 110),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z3008,(R Z7245 u82 82),Z3008,Z3008⟩⟩,⟨⟨(R u24 Z372 24),Z4634,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u26 Z1289 26),Z5402,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R Z2186 u108 108),(R Z6761 u82 82),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3210,(R Z7446 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z647 79),(R Z4846 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5738 u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2525 113),Z6993,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3451,(R Z7670 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5039 u76 76) u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6083 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),(R Z7121 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3756,(R (R Z7811 u44 44) u108 108),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,(R (R Z7846 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R Z966 u87 87),Z5076,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u100 Z1800 100),(R Z6194 u82 82),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z7156 u104 104),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z225 65),Z4288,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1112,(R Z5267 u96 96),Z1112,Z1112⟩,⟨Z2040,(R (R Z6612 u44 44) u108 108),Z2040,Z2040⟩,⟨(R u127 Z3063 127),(R (R Z7277 u82 82) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4720,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1310 26),(R Z5481 u87 87),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2343 u110 110),(R (R Z6877 u44 44) u108 108),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3249 127),(R (R Z7583 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z705,(R Z4895 u120 120),Z705,Z705⟩,⟨Z1499,(R Z5835 u120 120),Z1499,Z1499⟩,⟨(R u49 Z2546 49),(R (R Z7030 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3547,(R (R Z7714 u104 104) u110 110),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3982,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z984,(R Z5141 u96 96),Z984,Z984⟩,⟨Z1897,Z6306,Z1897,Z1897⟩,⟨(R u24 Z2877 24),(R Z7185 u82 82),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z284,(R (R Z4360 u87 87) u120 120),Z284,Z284⟩,⟨(R u24 Z1188 24),(R Z5320 u87 87),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2121,(R (R Z6682 u44 44) u108 108),Z2121,Z2121⟩,⟨Z3115,Z7340,Z3115,Z3115⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4765 u120 120),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1389,(R (R Z5506 u87 87) u120 120),Z1389,Z1389⟩,⟨(R u38 Z2363 38),(R Z6905 u82 82),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3268 63),(R (R Z7624 u44 44) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4929 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1515,Z5858,Z1515,Z1515⟩,⟨(R u49 Z2610 49),(R Z7052 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3633,(R (R (R Z7749 u44 44) u104 104) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4096 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1023,(R Z5187 u120 120),Z1023,Z1023⟩,⟨(R u38 Z1931 38),Z6451,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2965,(R Z7226 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z331 79),(R Z4534 u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1205 24),(R Z5366 u96 96),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2154,Z6738,Z2154,Z2154⟩,⟨(R u127 Z3164 127),(R (R Z7389 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z586,(R Z4800 u87 87),Z586,Z586⟩,⟨(R u26 Z1408 26),Z5694,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R Z2475 u44 44),Z6968,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3325,(R Z7645 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4964 u76 76) u87 87),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1553,Z5990,Z1553,Z1553⟩,⟨(R Z2673 u36 36),(R Z7103 u110 110),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3697,(R (R (R Z7777 u44 44) u104 104) u108 108),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4194 u87 87),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u24 Z1077 24),(R Z5221 u87 87),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z1978,(R Z6542 u104 104),Z1978,Z1978⟩,⟨(R Z3015 u90 90),(R (R Z7250 u82 82) u104 104),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z400 u88 88),Z4656,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1293 26),(R Z5412 u120 120),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2212 u44 44),(R Z6775 u110 110),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3218,(R Z7461 u104 104),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z658 79),(R Z4854 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1469,(R (R Z5744 u96 96) u120 120),Z1469,Z1469⟩,⟨(R u113 Z2529 113),Z6998,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3458,(R (R Z7679 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5044 u76 76) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6094,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2733 113),Z7128,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3761,(R Z7822 u104 104),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3793,(R (R Z7828 u104 104) u110 110),(R u1 Z6 1)⟩,⟨Z887,(R (R Z5055 u76 76) u120 120),Z887,Z887⟩,⟨(R u100 Z1753 100),Z6130,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2745 113),Z7135,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z179,Z4234,Z179,Z179⟩,⟨Z1082,Z5245,Z1082,Z1082⟩,⟨Z2019,(R Z6555 u110 110),Z2019,Z2019⟩,⟨(R u63 Z3024 63),(R Z7256 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4672,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1298 26),(R (R Z5440 u87 87) u120 120),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2236 u108 108),(R (R Z6824 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3227 u110 110),(R (R Z7481 u44 44) u108 108),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z689,Z4877,Z689,Z689⟩,⟨Z1480,(R (R Z5750 u96 96) u120 120),Z1480,Z1480⟩,⟨(R u113 Z2534 113),(R Z7012 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3489,Z7689,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R Z7851 u110 110),(R u65 Z32 65)⟩,⟨Z972,(R (R Z5091 u87 87) u96 96),Z972,Z972⟩,⟨(R u100 Z1854 100),(R (R (R Z6214 u44 44) u82 82) u108 108),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u63 Z2808 63),(R (R Z7165 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4301 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1126 u88 88),(R Z5300 u120 120),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2055 u36 36),(R (R (R Z6634 u44 44) u104 104) u108 108),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3093,(R (R Z7287 u82 82) u110 110),Z3093,Z3093⟩⟩,⟨⟨Z463,(R (R Z4736 u76 76) u87 87),Z463,Z463⟩,⟨Z1362,(R Z5487 u87 87),Z1362,Z1362⟩,⟨Z2351,Z6888,Z2351,Z2351⟩,⟨(R u127 Z3256 127),(R Z7590 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z718,(R Z4904 u76 76),Z718,Z718⟩,⟨Z1504,Z5843,Z1504,Z1504⟩,⟨(R u49 Z2551 49),Z7036,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3579,(R (R (R Z7723 u44 44) u108 108) u110 110),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4006 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z989 24),Z5168,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z1918 u102 102),Z6406,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2929 49),(R (R Z7195 u82 82) u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z295 u102 102),Z4444,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 Z1193 24),(R Z5326 u87 87),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2133,(R Z6695 u110 110),Z2133,Z2133⟩,⟨(R Z3122 u108 108),(R Z7355 u104 104),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4773 u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u26 Z1395 26),(R Z5607 u96 96),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u38 Z2368 38),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3273 63),Z7630,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4936 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1520,Z5865,Z1520,Z1520⟩,⟨(R u113 Z2632 113),Z7066,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3645,(R (R Z7754 u44 44) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4121,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1048,(R Z5197 u96 96),Z1048,Z1048⟩,⟨(R u38 Z1936 38),(R (R Z6474 u44 44) u108 108),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2986,(R Z7235 u82 82),Z2986,Z2986⟩⟩,⟨⟨Z353,(R (R Z4542 u96 96) u120 120),Z353,Z353⟩,⟨Z1277,(R Z5371 u96 96),Z1277,Z1277⟩,⟨Z2170,Z6746,Z2170,Z2170⟩,⟨Z3195,Z7412,Z3195,Z3195⟩⟩,⟨⟨(R Z591 u44 44),(R Z4809 u87 87),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1414,(R (R Z5729 u96 96) u120 120),Z1414,Z1414⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),Z6974,(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,⟨Z3378,(R Z7653 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5005 u76 76) u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6030,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2688,Z7110,Z2688,Z2688⟩,⟨Z3719,Z7794,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R Z7832 u104 104),(R u65 Z20 65)⟩,⟨Z940,Z5066,Z940,Z940⟩,⟨(R Z1787 u36 36),(R (R Z6150 u44 44) u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u38 Z2769 38),(R Z7141 u110 110),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4254 u87 87),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1089 24),(R Z5260 u96 96),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R Z2027 u104 104),Z6563,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3049 127),(R (R Z7268 u82 82) u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4694,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1302 26),(R (R Z5457 u87 87) u96 96),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2241,Z6836,Z2241,Z2241⟩,⟨(R u63 Z3233 63),Z7567,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z693,Z4883,Z693,Z693⟩,⟨Z1491,Z5824,Z1491,Z1491⟩,⟨(R u113 Z2538 113),(R (R Z7018 u104 104) u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3498,Z7695,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z976 24),(R Z5101 u87 87),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z6222 u82 82),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u63 Z2826 63),Z7170,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z247,(R Z4318 u87 87),Z247,Z247⟩,⟨(R u24 Z1135 24),(R Z5307 u120 120),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2108,Z6666,Z2108,Z2108⟩,⟨(R Z3097 u44 44),(R Z7291 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z474,(R (R Z4748 u76 76) u120 120),Z474,Z474⟩,⟨Z1370,(R Z5492 u87 87),Z1370,Z1370⟩,⟨(R u38 Z2356 38),Z6893,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3261 127),(R (R Z7607 u44 44) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z4910 u76 76) u96 96),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1508,(R Z5850 u120 120),Z1508,Z1508⟩,⟨(R u113 Z2572 113),(R Z7043 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3613,(R Z7728 u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z4034,Z88,Z88⟩,⟨Z1006,(R Z5175 u120 120),Z1006,Z1006⟩,⟨Z1923,Z6426,Z1923,Z1923⟩,⟨(R u113 Z2946 113),(R Z7216 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4470 u96 96),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u24 Z1197 24),(R Z5349 u120 120),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2141,(R Z6714 u82 82),Z2141,Z2141⟩,⟨(R u63 Z3140 63),Z7362,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4781 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1400,Z5648,Z1400,Z1400⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6922,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3296 127),Z7635,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4949 u76 76) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1536,Z5907,Z1536,Z1536⟩,⟨(R u113 Z2636 113),Z7074,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3665,(R (R Z7762 u44 44) u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4130 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1069,(R Z5210 u87 87),Z1069,Z1069⟩,⟨(R u38 Z1940 38),(R (R Z6514 u44 44) u108 108),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z3002,(R (R Z7241 u82 82) u104 104),Z3002,Z3002⟩⟩,⟨⟨Z366,(R Z4548 u96 96),Z366,Z366⟩,⟨(R Z1285 u90 90),Z5398,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6754 u82 82),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3201,Z7442,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z634 15),(R Z4827 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5735 u96 96) u120 120),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2510 49),Z6980,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3434,Z7665,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5011 u76 76) u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6062,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2700,Z7115,Z2700,Z2700⟩,⟨Z3735,(R (R (R Z7808 u44 44) u108 108) u110 110),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3847,(R (R (R Z7843 u44 44) u108 108) u110 110),(R u65 Z24 65)⟩,⟨Z953,(R Z5070 u120 120),Z953,Z953⟩,⟨(R u100 Z1797 100),(R Z6174 u82 82),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2797,(R (R (R Z7153 u44 44) u104 104) u108 108),Z2797,Z2797⟩⟩,⟨⟨(R u1 Z212 1),(R Z4271 u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1095,(R Z5264 u96 96),Z1095,Z1095⟩,⟨(R u38 Z2033 38),Z6598,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z3057 127),(R (R (R Z7274 u82 82) u104 104) u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4710 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1306 26),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2338,(R (R Z6865 u104 104) u110 110),Z2338,Z2338⟩,⟨(R u63 Z3242 63),Z7576,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z697,(R Z4891 u120 120),Z697,Z697⟩,⟨Z1495,(R Z5832 u120 120),Z1495,Z1495⟩,⟨(R u49 Z2543 49),(R (R (R Z7027 u44 44) u108 108) u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3517,(R Z7708 u110 110),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z981 24),Z5134,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u38 Z1873 38),(R (R Z6274 u44 44) u108 108),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2871,(R (R Z7181 u82 82) u104 104),Z2871,Z2871⟩⟩,⟨⟨Z275,(R Z4350 u87 87),Z275,Z275⟩,⟨(R u24 Z1185 24),(R Z5314 u87 87),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2115,(R (R (R Z6676 u44 44) u108 108) u110 110),Z2115,Z2115⟩,⟨Z3108,Z7332,Z3108,Z3108⟩⟩,⟨⟨Z503,(R Z4757 u96 96),Z503,Z503⟩,⟨Z1381,(R Z5499 u87 87),Z1381,Z1381⟩,⟨Z2360,Z6900,Z2360,Z2360⟩,⟨(R u63 Z3265 63),(R Z7616 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4921 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u26 Z1512 26),Z5855,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2594,(R (R Z7049 u82 82) u110 110),Z2594,Z2594⟩,⟨Z3618,(R Z7744 u110 110),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4048,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5183,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u38 Z1928 38),Z6438,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2956 113),(R (R Z7223 u82 82) u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4528 u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 Z1201 24),(R Z5360 u120 120),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2145,Z6730,Z2145,Z2145⟩,⟨(R u127 Z3154 127),(R (R (R Z7378 u44 44) u104 104) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4792,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1405 26),(R Z5662 u96 96),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6944,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3319,Z7640,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4959 u76 76) u87 87),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5958,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z2670 u36 36),Z7097,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3682,Z7768,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z158,Z4164,Z158,Z158⟩,⟨Z1074,(R Z5218 u87 87),Z1074,Z1074⟩,⟨(R u38 Z1944 38),Z6534,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z3012,(R Z7246 u82 82),Z3012,Z3012⟩⟩,⟨⟨Z375,Z4636,Z375,Z375⟩,⟨(R u26 Z1290 26),(R Z5405 u120 120),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2187 u110 110),(R Z6762 u82 82),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3212,(R (R Z7448 u44 44) u108 108),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z648 79),(R Z4851 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1447,(R Z5739 u96 96),Z1447,Z1447⟩,⟨(R u113 Z2526 113),(R Z6994 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3452,(R Z7671 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5040 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6084 u44 44) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2727 113),(R (R Z7123 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3758,(R Z7813 u110 110),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3859,(R (R Z7847 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z967,(R Z5077 u96 96),Z967,Z967⟩,⟨Z1808,(R Z6198 u82 82),Z1808,Z1808⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z7157 u104 104),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4294,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1122,Z5288,Z1122,Z1122⟩,⟨(R u38 Z2044 38),(R Z6615 u110 110),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z3068,(R (R (R (R Z7283 u44 44) u82 82) u108 108) u110 110),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z452 65),(R Z4722 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1311 26),(R Z5483 u87 87),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2344 u110 110),(R Z6878 u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3250 127),(R Z7584 u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z708,(R Z4898 u120 120),Z708,Z708⟩,⟨Z1500,(R Z5836 u120 120),Z1500,Z1500⟩,⟨(R u49 Z2547 49),(R Z7032 u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3566,(R Z7715 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3986,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z985,(R Z5144 u96 96),Z985,Z985⟩,⟨Z1911,Z6310,Z1911,Z1911⟩,⟨(R u24 Z2878 24),(R Z7186 u82 82),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z285,(R Z4362 u87 87),Z285,Z285⟩,⟨(R u24 Z1189 24),(R Z5321 u87 87),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2122,(R (R Z6683 u44 44) u108 108),Z2122,Z2122⟩,⟨(R Z3118 u108 108),(R (R Z7348 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4767,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1390,(R (R Z5507 u87 87) u120 120),Z1390,Z1390⟩,⟨Z2364,(R Z6906 u82 82),Z2364,Z2364⟩,⟨(R u63 Z3269 63),(R (R Z7625 u44 44) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4930 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1516,Z5859,Z1516,Z1516⟩,⟨(R u113 Z2621 113),Z7057,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3637,(R (R Z7750 u104 104) u110 110),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4104 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1025,Z5189,Z1025,Z1025⟩,⟨(R u38 Z1932 38),Z6454,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2977,(R Z7227 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z335 79),(R Z4536 u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1235,(R Z5367 u96 96),Z1235,Z1235⟩,⟨Z2155,(R Z6741 u104 104),Z2155,Z2155⟩,⟨(R u127 Z3165 127),(R (R Z7390 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4801 u87 87),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u26 Z1409 26),Z5704,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R Z2476 u44 44),Z6969,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3351,(R (R Z7647 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4980 u76 76) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5994,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u100 Z2681 100),Z7104,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3703,(R Z7779 u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4202,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u24 Z1078 24),(R Z5236 u96 96),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2001,Z6546,Z2001,Z2001⟩,⟨(R Z3016 u90 90),(R (R (R Z7252 u44 44) u82 82) u108 108),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z401 u104 104),Z4658,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u26 Z1294 26),Z5414,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2214 u44 44),Z6776,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3221,Z7466,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z659 79),(R Z4855 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1470,(R Z5746 u96 96),Z1470,Z1470⟩,⟨(R u113 Z2530 113),Z6999,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,(R (R Z7680 u44 44) u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5048 u76 76) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1712,Z6095,Z1712,Z1712⟩,⟨(R u113 Z2738 113),Z7129,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3762,(R (R (R (R Z7823 u44 44) u104 104) u108 108) u110 110),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R (R Z7829 u104 104) u110 110),(R u1 Z8 1)⟩,⟨Z917,(R Z5058 u87 87),Z917,Z917⟩,⟨(R Z1763 u102 102),Z6131,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2750,Z7136,Z2750,Z2750⟩⟩,⟨⟨(R u100 Z180 100),Z4238,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1083,Z5246,Z1083,Z1083⟩,⟨Z2022,Z6558,Z2022,Z2022⟩,⟨(R u63 Z3025 63),(R Z7263 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,Z4678,Z406,Z406⟩,⟨(R u26 Z1299 26),(R (R Z5443 u87 87) u96 96),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2237 u108 108),Z6826,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3228 u110 110),(R (R Z7482 u44 44) u108 108),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z690,Z4879,Z690,Z690⟩,⟨Z1481,(R (R Z5751 u96 96) u120 120),Z1481,Z1481⟩,⟨(R u113 Z2535 113),Z7014,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3491,Z7691,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,Z7852,(R u65 Z34 65)⟩,⟨Z973,(R Z5095 u87 87),Z973,Z973⟩,⟨(R u100 Z1860 100),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u63 Z2811 63),(R (R Z7166 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4302 u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1128 u82 82) u88 88),Z5303,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2083,(R (R (R Z6635 u44 44) u104 104) u108 108),Z2083,Z2083⟩,⟨(R Z3094 u44 44),(R (R Z7288 u82 82) u110 110),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4740 u76 76) u96 96),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1364,(R Z5489 u87 87),Z1364,Z1364⟩,⟨Z2352,Z6889,Z2352,Z2352⟩,⟨(R u127 Z3257 127),(R (R Z7592 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z719 u110 110),(R Z4905 u76 76),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u26 Z1505 26),(R Z5844 u120 120),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2568 113),(R Z7040 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3589,(R (R Z7724 u44 44) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4008 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z990,(R Z5169 u120 120),Z990,Z990⟩,⟨(R Z1919 u102 102),Z6410,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2932 49),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z296 u102 102),Z4454,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u24 Z1194 24),(R Z5341 u96 96),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2134,Z6703,Z2134,Z2134⟩,⟨(R Z3123 u108 108),(R (R Z7357 u44 44) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z517 15),Z4777,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u26 Z1396 26),Z5628,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2401,(R (R Z6913 u82 82) u110 110),Z2401,Z2401⟩,⟨(R u63 Z3274 63),Z7632,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4937 u76 76) u87 87),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1524,(R Z5869 u120 120),Z1524,Z1524⟩,⟨(R u113 Z2633 113),Z7070,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3647,(R (R (R Z7759 u44 44) u108 108) u110 110),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4122,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1057,(R Z5205 u120 120),Z1057,Z1057⟩,⟨(R u38 Z1937 38),(R (R Z6476 u44 44) u108 108),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2992,(R Z7236 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4543 u96 96) u120 120),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1280,(R Z5372 u96 96),Z1280,Z1280⟩,⟨Z2171,(R Z6748 u82 82),Z2171,Z2171⟩,⟨Z3198,Z7423,Z3198,Z3198⟩⟩,⟨⟨Z618,(R (R Z4810 u87 87) u120 120),Z618,Z618⟩,⟨Z1429,(R Z5730 u96 96),Z1429,Z1429⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),(R Z6975 u104 104),(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,⟨Z3395,(R (R Z7655 u44 44) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5008 u76 76) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6034 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u100 Z2689 100),(R Z7111 u104 104),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3722,(R (R (R Z7798 u44 44) u104 104) u108 108),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R (R (R Z7833 u44 44) u108 108) u110 110),(R u65 Z21 65)⟩,⟨Z941,Z5067,Z941,Z941⟩,⟨(R Z1788 u36 36),(R (R Z6151 u44 44) u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u38 Z2773 38),Z7143,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z194,Z4266,Z194,Z194⟩,⟨(R u24 Z1090 24),(R Z5261 u96 96),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R Z2028 u104 104),Z6566,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3050 127),(R Z7270 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4696,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1303 26),(R (R Z5458 u87 87) u96 96),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2300,(R (R Z6843 u44 44) u108 108),Z2300,Z2300⟩,⟨(R u63 Z3235 63),(R Z7571 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z694,(R Z4886 u120 120),Z694,Z694⟩,⟨Z1492,(R Z5825 u120 120),Z1492,Z1492⟩,⟨(R u113 Z2540 113),(R Z7019 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3500,Z7696,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z977 24),(R Z5116 u96 96),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z6226 u82 82),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u127 Z2846 127),Z7172,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4322 u87 87),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1155,Z5309,Z1155,Z1155⟩,⟨Z2110,Z6667,Z2110,Z2110⟩,⟨Z3099,(R Z7292 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u26 Z475 26),(R Z4749 u76 76),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1371,(R Z5493 u87 87),Z1371,Z1371⟩,⟨(R u38 Z2357 38),(R Z6894 u104 104),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3262 127),(R (R (R Z7613 u44 44) u104 104) u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R Z723 u110 110),(R Z4917 u76 76),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1509,(R Z5851 u120 120),Z1509,Z1509⟩,⟨(R u113 Z2573 113),(R Z7045 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3614,(R Z7729 u110 110),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4036,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1016,Z5177,Z1016,Z1016⟩,⟨(R u38 Z1925 38),(R (R Z6430 u44 44) u108 108),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2947 113),(R Z7217 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z300,(R Z4472 u96 96),Z300,Z300⟩,⟨(R u24 Z1198 24),Z5350,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2142,Z6719,Z2142,Z2142⟩,⟨(R u127 Z3151 127),Z7368,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4783,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1401,(R Z5650 u120 120),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6935,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z7636 u104 104),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4950 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1546,Z5915,Z1546,Z1546⟩,⟨Z2645,Z7080,Z2645,Z2645⟩,⟨Z3671,(R Z7764 u110 110),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z139,Z4142,Z139,Z139⟩,⟨(R Z1070 u87 87),(R (R Z5211 u87 87) u96 96),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u38 Z1941 38),(R (R Z6515 u44 44) u108 108),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z3003,(R (R (R Z7243 u44 44) u82 82) u108 108),Z3003,Z3003⟩⟩,⟨⟨(R u24 Z369 24),(R Z4550 u96 96),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1286 u90 90),(R Z5400 u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2184 u108 108) u110 110),(R (R (R Z6759 u44 44) u82 82) u108 108),(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,⟨Z3203,Z7443,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z645 79),(R Z4835 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5736 u96 96),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2514 49),Z6982,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3437,(R (R (R Z7668 u44 44) u104 104) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z786 79),(R Z5032 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6070,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2706 49),Z7116,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3738,(R (R Z7809 u44 44) u108 108),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3848,(R (R (R Z7844 u44 44) u108 108) u110 110),(R u65 Z25 65)⟩,⟨(R Z964 u87 87),Z5072,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u100 Z1798 100),(R Z6182 u82 82),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z7154 u104 104) u110 110),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4272 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1110,(R (R Z5265 u96 96) u120 120),Z1110,Z1110⟩,⟨(R u38 Z2034 38),(R (R Z6610 u44 44) u108 108),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3061 127),(R (R Z7275 u82 82) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4712 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1307 26),(R (R Z5462 u87 87) u96 96),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2339,(R (R Z6875 u44 44) u108 108),Z2339,Z2339⟩,⟨(R u63 Z3247 63),Z7577,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z702,Z4893,Z702,Z702⟩,⟨Z1496,Z5833,Z1496,Z1496⟩,⟨(R u49 Z2544 49),(R (R Z7028 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3519,Z7710,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z982 24),(R Z5135 u120 120),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u38 Z1880 38),(R (R Z6275 u44 44) u108 108),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u24 Z2872 24),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z276,(R Z4354 u87 87),Z276,Z276⟩,⟨(R u24 Z1186 24),(R Z5315 u87 87),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2116,(R (R Z6678 u44 44) u108 108),Z2116,Z2116⟩,⟨Z3110,(R Z7336 u104 104),Z3110,Z3110⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4761,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1382,(R (R Z5500 u87 87) u120 120),Z1382,Z1382⟩,⟨Z2361,(R Z6902 u82 82),Z2361,Z2361⟩,⟨(R u63 Z3266 63),(R Z7617 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4922 u76 76) u87 87),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u26 Z1513 26),Z5856,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2597 49),(R Z7050 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3619,Z7745,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4062 u76 76) u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1021 u88 88),(R Z5184 u120 120),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u38 Z1929 38),Z6442,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2958 113),(R Z7224 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4530 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1202 24),Z5362,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2146,(R Z6731 u82 82),Z2146,Z2146⟩,⟨(R u127 Z3162 127),(R Z7380 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4795,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1406 26),Z5683,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6966 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,Z7642,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4962 u76 76) u87 87),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1550 u96 96),(R Z5962 u82 82),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R Z2671 u36 36),(R Z7100 u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3684,(R Z7769 u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4178 u120 120),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1075 u87 87),(R (R Z5219 u87 87) u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u38 Z1950 38),Z6538,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R Z3013 u90 90),(R Z7247 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z380,(R Z4640 u120 120),Z380,Z380⟩,⟨(R u26 Z1291 26),Z5408,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z6763 u82 82),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3214,Z7450,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z656 79),(R Z4852 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1452,(R (R Z5740 u96 96) u120 120),Z1452,Z1452⟩,⟨(R u113 Z2527 113),(R (R Z6996 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3454,(R Z7672 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5042 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6087 u110 110),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2731 113),Z7125,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3759,Z7815,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3860,(R (R Z7848 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R Z969 u87 87),Z5081,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1817,(R Z6202 u82 82),Z1817,Z1817⟩,⟨(R Z2804 u102 102),(R (R Z7158 u44 44) u108 108),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u65 Z227 65),Z4296,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5289 u120 120),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u38 Z2045 38),Z6619,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3071,(R (R (R Z7284 u44 44) u82 82) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z455,Z4732,Z455,Z455⟩,⟨(R u26 Z1312 26),(R Z5484 u87 87),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2345 u110 110),(R Z6880 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3252 127),Z7585,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z709,Z4899,Z709,Z709⟩,⟨(R u26 Z1501 26),Z5839,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2548 49),(R Z7033 u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3572,(R Z7716 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3990 u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z986,(R (R Z5145 u96 96) u120 120),Z986,Z986⟩,⟨Z1912,(R (R Z6330 u44 44) u108 108),Z1912,Z1912⟩,⟨Z2880,(R Z7187 u82 82),Z2880,Z2880⟩⟩,⟨⟨Z287,(R Z4366 u87 87),Z287,Z287⟩,⟨(R u24 Z1190 24),(R Z5323 u87 87),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2125,(R (R Z6684 u44 44) u108 108),Z2125,Z2125⟩,⟨Z3119,Z7351,Z3119,Z3119⟩⟩,⟨⟨(R Z510 u90 90),Z4768,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1392,(R Z5604 u96 96),Z1392,Z1392⟩,⟨(R u38 Z2365 38),(R Z6907 u82 82),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3270 63),(R (R Z7626 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4933 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u26 Z1517 26),(R Z5860 u120 120),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2622 113),Z7058,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3639,(R Z7751 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4106 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1044,(R Z5190 u120 120),Z1044,Z1044⟩,⟨(R u38 Z1933 38),Z6458,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u26 Z2978 26),(R Z7228 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4538 u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1236 26),(R Z5368 u96 96),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2156,(R (R Z6743 u44 44) u108 108),Z2156,Z2156⟩,⟨(R u127 Z3166 127),(R (R Z7391 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4802 u87 87) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u26 Z1410 26),(R Z5725 u96 96),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2477 u44 44),Z6971,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3352,(R Z7648 u110 110),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z761 15),(R Z4987 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6010 u44 44) u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2682,Z7105,Z2682,Z2682⟩,⟨Z3708,(R Z7780 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z173,Z4206,Z173,Z173⟩,⟨(R u24 Z1079 24),Z5239,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2002,Z6547,Z2002,Z2002⟩,⟨(R Z3017 u90 90),(R (R Z7253 u82 82) u110 110),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4662 u120 120),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u26 Z1295 26),(R Z5415 u120 120),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2229,(R (R Z6813 u44 44) u108 108),Z2229,Z2229⟩,⟨(R Z3224 u110 110),Z7467,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4856 u96 96) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1471,(R (R Z5747 u96 96) u120 120),Z1471,Z1471⟩,⟨(R u113 Z2531 113),Z7000,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3462,(R (R Z7681 u44 44) u108 108),Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5051 u76 76) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1730 38),(R Z6102 u82 82),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2739 113),(R Z7130 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3763,(R (R (R Z7824 u44 44) u104 104) u108 108),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29432 ok29432)
