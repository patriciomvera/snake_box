import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s29013 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309941) (lf 90117) (lf 90117)) (node (lf 1035927981531652230) (lf 1080962874132299828) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12470512453668972429395) (lf 6375833642) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 8121147447) (lf 108856349261836) (lf 8121147447) (lf 8121147447))) (node (node (lf 2885804043) (lf 864770297587499024) (lf 2885804043) (lf 2885804043)) (node (lf 12148170901) (lf 136352327729216) (lf 12148170901) (lf 12148170901)) (node (lf 9224371956933029675162) (lf 134153237332028) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 1098959680723976212) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 29139004497941) (lf 100060658843672) (lf 29139004497941) (lf 29139004497941)) (node (lf 1126004372998078618) (lf 74773166129160) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7986798663) (lf 1099005867393450088) (lf 7986798663) (lf 7986798663)) (node (lf 3178765) (lf 127550328635434) (lf 3178765) (lf 3178765))) (node (node (lf 51131384569869) (lf 109961632350236) (lf 51131384569869) (lf 51131384569869)) (node (lf 57729259986953) (lf 127550328922124) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943791) (lf 8560181037701221892104) (lf 16040943791) (lf 16040943791)) (node (lf 3440961) (lf 1098997068683182136) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 11142328850567594852366) (lf 109963377180726) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5704933397) (lf 97860763222066) (lf 5704933397) (lf 5704933397)) (node (lf 66528306077753) (lf 1098993765584617484) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3154255887) (lf 810727102864588816) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669479) (lf 131954818023496) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766813) (lf 1098987173548294214) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056879) (lf 1098997066267262996) (lf 1056879) (lf 1056879))) (node (node (lf 810733704834072708) (lf 1135012667535654936) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 532543) (lf 1004413776705437704) (lf 532543) (lf 532543)) (node (lf 8121032807) (lf 1098953083653816328) (lf 8121032807) (lf 8121032807)) (node (lf 3375385) (lf 8560118010396182773810) (lf 3375385) (lf 3375385))) (node (node (lf 188431) (lf 138548935098396) (lf 188431) (lf 188431)) (node (lf 12175328519692063703115) (lf 81368088805396) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 17248952553) (lf 8560280116893024223240) (lf 17248952553) (lf 17248952553)) (node (lf 3342663) (lf 115455969345596) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764917767) (lf 131954482479128) (lf 4764917767) (lf 4764917767)) (node (lf 1466419) (lf 9150449853951027707962) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 122607492759602) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641107641) (lf 801722100888190996) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 9346855575561) (lf 109960827043856) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524816023607) (lf 16912449612) (lf 66524816023607) (lf 66524816023607)) (node (lf 942183) (lf 122610043732050) (lf 942183) (lf 942183)) (node (lf 2056431) (lf 7748461264554416341030) (lf 2056431) (lf 2056431))) (node (node (lf 18143619751945) (lf 16912449560) (lf 18143619751945) (lf 18143619751945)) (node (lf 1153027620231119008) (lf 1099000913752653832) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1117024664621465800) (lf 747672312182259720) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3522847) (lf 9002956961756329164850) (lf 3522847) (lf 3522847))) (node (node (lf 1826959) (lf 131953073193006) (lf 1826959) (lf 1826959)) (node (lf 59929625469003) (lf 1004423673115541524) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577880243) (lf 828753594659684364) (lf 16577880243) (lf 16577880243)) (node (lf 3391835) (lf 1044943972449714246) (lf 3391835) (lf 3391835)))) (node (node (node (lf 40133852209159) (lf 1080973874818842696) (lf 40133852209159) (lf 40133852209159)) (node (lf 1089973376486105234) (lf 8855337980866691924032) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 67626206978123) (lf 1098983324787834936) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599019) (lf 801722104780570644) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570453523) (lf 1134992876326060056) (lf 5570453523) (lf 5570453523)) (node (lf 136902151184567) (lf 1117024657037197396) (lf 136902151184567) (lf 136902151184567)) (node (lf 7315726437) (lf 14967046252) (lf 7315726437) (lf 7315726437)) (node (lf 17249050865) (lf 1044926380263669798) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537361547) (lf 7379535384781250838556) (lf 10537361547) (lf 10537361547)) (node (lf 12027736550504451858438) (lf 12818284556) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 13429734148749317144652) (lf 972878683709046792) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3326259) (lf 1098979471933276216) (lf 3326259) (lf 3326259))) (node (node (lf 1482885) (lf 864790089602433076) (lf 1482885) (lf 1482885)) (node (lf 8781650092016033906830) (lf 122606687060006) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187076642734132) (lf 891810587452260364) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 3178861) (lf 1044956074325377116) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 155659) (lf 3424633) (lf 155659) (lf 155659)) (node (lf 7046897673) (lf 136351522422836) (lf 7046897673) (lf 7046897673)) (node (lf 12470512453668972421138) (lf 122609640030250) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16712130803) (lf 127550328635404) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624369291) (lf 1116971880478343184) (lf 13624369291) (lf 13624369291)) (node (lf 16443187381) (lf 9298276011418640646208) (lf 16443187381) (lf 16443187381)) (node (lf 51133398294605) (lf 1004413780866187334) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792889672658419804) (lf 9002902902068126203924) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 83417800140907063963435012) (lf 1116992771199516696) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723839311931) (lf 1004393985495842824) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638257863) (lf 747672307484426248) (lf 15638257863) (lf 15638257863)) (node (lf 3326221) (lf 1098989367538040874) (lf 3326221) (lf 3326221))) (node (node (lf 121506572230805) (lf 1116978477548535836) (lf 121506572230805) (lf 121506572230805)) (node (lf 13490512009) (lf 14966161420) (lf 13490512009) (lf 13490512009)) (node (lf 8855513644349823500462) (lf 972888579313844232) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3547567) (lf 9003056044246666379320) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (node (lf 16040452239) (lf 1135007169977614390) (lf 16040452239) (lf 16040452239)) (node (lf 64327672045589) (lf 1004411580500721714) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710125199416) (lf 134154915053580) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5301723143) (lf 8855247882485865283600) (lf 5301723143) (lf 5301723143)) (node (lf 7010591510958326464662) (lf 981897974504865868) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138553297944732) (lf 1004418179181199434) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007727) (lf 1044916484659019796) (lf 1007727) (lf 1007727))) (node (node (lf 1677910023) (lf 1117002666804314136) (lf 1677910023) (lf 1677910023)) (node (lf 1581247) (lf 118756383383560) (lf 1581247) (lf 1581247)) (node (lf 7584161865) (lf 7305577260705321746440) (lf 7584161865) (lf 7584161865)) (node (lf 3490073) (lf 118759201669170) (lf 3490073) (lf 3490073))) (node (node (lf 1319067) (lf 98967723868206) (lf 1319067) (lf 1319067)) (node (lf 129207314800843) (lf 891794096455729172) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990771) (lf 1098953083654602760) (lf 1990771) (lf 1990771)) (node (lf 3342667) (lf 14496399420) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208302727) (lf 1080971124630487086) (lf 11208302727) (lf 11208302727)) (node (lf 63225878437907) (lf 1116994970222952506) (lf 63225878437907) (lf 63225878437907)) (node (lf 8191327264458147414166) (lf 122607895019576) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136904835801273) (lf 118757188255764) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1224996691971784712) (lf 1134986279256752144) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 4362543157) (lf 117661569302606) (lf 4362543157) (lf 4362543157)) (node (lf 1892581) (lf 1044950569250971730) (lf 1892581) (lf 1892581)) (node (lf 2023647) (lf 118758396362790) (lf 2023647) (lf 2023647))) (node (node (lf 10330320810210796666888) (lf 6862999529118679597084) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 5704884297) (lf 105014500835340) (lf 5704884297) (lf 5704884297)) (node (lf 7315742795) (lf 118756382949384) (lf 7315742795) (lf 7315742795)) (node (lf 3244331) (lf 1098997068280528946) (lf 3244331) (lf 3244331))) (node (node (lf 2214830097) (lf 7084369478396991160372) (lf 2214830097) (lf 2214830097)) (node (lf 6241755149) (lf 105013293449236) (lf 6241755149) (lf 6241755149)) (node (lf 9224480056519836713138) (lf 118758396182540) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3178845) (lf 118760812675146) (lf 3178845) (lf 3178845)))) (node (node (node (lf 4899151881) (lf 119852807847971) (lf 4899151881) (lf 4899151881)) (node (lf 31339638579221) (lf 12885524544) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510733439179) (lf 122609103093820) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 7748461254658811691028) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161191059) (lf 864790088797028376) (lf 14161191059) (lf 14161191059)) (node (lf 136351858475188) (lf 136354072559706) (lf 136351858475188) (lf 136351858475188)) (node (lf 893029) (lf 1044956072647655516) (lf 893029) (lf 893029)) (node (lf 17248952513) (lf 118759201587242) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698111123) (lf 8855274910680699322396) (lf 14698111123) (lf 14698111123)) (node (lf 127008023060679) (lf 122608834625548) (lf 127008023060679) (lf 127008023060679)) (node (lf 1957999) (lf 9002839845076273135624) (lf 1957999) (lf 1957999)) (node (lf 3506487) (lf 9002902921859335503928) (lf 3506487) (lf 3506487))) (node (node (lf 1368103) (lf 9298023803242437673012) (lf 1368103) (lf 1368103)) (node (lf 16174882961) (lf 122610043371558) (lf 16174882961) (lf 16174882961)) (node (lf 139104933028069) (lf 1044932977064558604) (lf 139104933028069) (lf 139104933028069)) (node (lf 3342701) (lf 1099005866923688040) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 58827831894059) (lf 102266795671606) (lf 58827831894059) (lf 58827831894059)) (node (lf 981902380672499858) (lf 127556167467050) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880279) (lf 1098987168514752524) (lf 16577880279) (lf 16577880279))) (node (node (lf 42333143965709) (lf 7084252365015470014480) (lf 42333143965709) (lf 42333143965709)) (node (lf 93696104730989123407855654) (lf 1080973869248512072) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398229021) (lf 122610043633734) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067245789) (lf 972892978165727252) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 83418980840616371454885892) (lf 1116994970222805016) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738221977629) (lf 860288693024784392) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577781959) (lf 74770817318920) (lf 16577781959) (lf 16577781959)) (node (lf 3457297) (lf 134154915053610) (lf 3457297) (lf 3457297))) (node (node (lf 120957017759898) (lf 963856087936303132) (lf 120957017759898) (lf 120957017759898)) (node (lf 15638143177) (lf 860278798225293332) (lf 15638143177) (lf 15638143177)) (node (lf 13577380161132323242088) (lf 972892977360420872) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3260741) (lf 108858899480636) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122437) (lf 900827137522073616) (lf 1122437) (lf 1122437)) (node (lf 1433745) (lf 136351656640566) (lf 1433745) (lf 1433745)) (node (lf 65426781003799) (lf 118760075051058) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775456473) (lf 127550597431308) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 13892722831) (lf 7084387473004291375120) (lf 13892722831) (lf 13892722831)) (node (lf 9076653868811560468630) (lf 688204) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 1004423676739420234) (lf 778331) (lf 778331)) (node (lf 909407) (lf 91263491981350) (lf 909407) (lf 909407))) (node (node (lf 12282159251) (lf 622616) (lf 12282159251) (lf 12282159251)) (node (lf 1581121) (lf 1044940126038065160) (lf 1581121) (lf 1581121)) (node (lf 136904835915977) (lf 8559955857719852957704) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440925) (lf 1098976173398392882) (lf 3440925) (lf 3440925))) (node (node (lf 1826977) (lf 102266258800686) (lf 1826977) (lf 1826977)) (node (lf 1053962173398212802) (lf 1004413777510744084) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7986896947) (lf 81367887151116) (lf 7986896947) (lf 7986896947)) (node (lf 3162451) (lf 1098999263142838332) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208417415) (lf 107214866645050) (lf 11208417415) (lf 11208417415)) (node (lf 102816619602099) (lf 119859250413626) (lf 102816619602099) (lf 102816619602099)) (node (lf 136903762043081) (lf 945860937456959544) (lf 136903762043081) (lf 136903762043081)) (node (lf 9187586568371679461560) (lf 6789203541226405904404) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1319057) (lf 138548129792016) (lf 1319057) (lf 1319057)) (node (lf 8120639541) (lf 138552290541646) (lf 8120639541) (lf 8120639541)) (node (lf 1925351) (lf 1098993770618060882) (lf 1925351) (lf 1925351)) (node (lf 9445859000902036996286) (lf 8560181054193896308774) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10330428900450345582600) (lf 810733700471226396) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1459221260487163908) (lf 6375686156) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 16040943819) (lf 801715504489578504) (lf 16040943819) (lf 16040943819)) (node (lf 3408175) (lf 1098976173398786098) (lf 3408175) (lf 3408175))) (node (node (lf 4362346513) (lf 9150404814656219037748) (lf 4362346513) (lf 4362346513)) (node (lf 12322920488879339945998) (lf 1099000914557960212) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727597867093) (lf 97859890659340) (lf 68727597867093) (lf 68727597867093)) (node (lf 3514795) (lf 990910679370924114) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900799099506311300) (lf 138551552344148) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64324987412501) (lf 113262583201856) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733373595) (lf 14967046204) (lf 121510733373595) (lf 121510733373595)) (node (lf 9298289549712696230074) (lf 828743702544842772) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161240211) (lf 963869282075574296) (lf 14161240211) (lf 14161240211)) (node (lf 33539064487979) (lf 138555109113976) (lf 33539064487979) (lf 33539064487979)) (node (lf 2007269) (lf 122610311331932) (lf 2007269) (lf 2007269)) (node (lf 3219847) (lf 945857082320945194) (lf 3219847) (lf 3219847))) (node (node (lf 8043618171440365453450) (lf 864776895462899740) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489772093634) (lf 122609640030220) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584210991) (lf 118756383096840) (lf 7584210991) (lf 7584210991)) (node (lf 3506491) (lf 972892980581646392) (lf 3506491) (lf 3506491))) (node (node (lf 56628003266567) (lf 9298059832039456702516) (lf 56628003266567) (lf 56628003266567)) (node (lf 131955221397648) (lf 122606687453222) (lf 131955221397648) (lf 131955221397648)) (node (lf 9298276040563618513076) (lf 891813885987192844) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3408241) (lf 1098999263142969436) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 10994736881380117200906) (lf 864791189650931766) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6241820755) (lf 134148203995178) (lf 6241820755) (lf 6241820755)) (node (lf 16577650871) (lf 111057922768908) (lf 16577650871) (lf 16577650871))) (node (node (lf 9887797112474236461066) (lf 6641611572038928285712) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 101717107957927) (lf 1117002666804412488) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718556701) (lf 1044943972181205062) (lf 68725718556701) (lf 68725718556701)) (node (lf 140754468946140) (lf 9002956945263654748180) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 810733704834072708) (lf 105558753935384) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11658630518499585720348) (lf 74773166522376) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1908841) (lf 118756382703624) (lf 1908841) (lf 1908841)) (node (lf 3227925) (lf 134148204101674) (lf 3227925) (lf 3227925))) (node (node (lf 270351) (lf 117658213859356) (lf 270351) (lf 270351)) (node (lf 1044953874296258696) (lf 860285395295158292) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1657395039200723048) (lf 990910674404868104) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3211591) (lf 1044946171204288572) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1543577607) (lf 109964249595928) (lf 1543577607) (lf 1543577607)) (node (lf 1974465) (lf 7379562422871689527354) (lf 1974465) (lf 1974465)) (node (lf 119311441748167) (lf 1044940128856637490) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956283609) (lf 747678906030800916) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 13892706439) (lf 9150449830861283524624) (lf 13892706439) (lf 13892706439)) (node (lf 31339772813337) (lf 14362001484) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827031) (lf 1098989372571549770) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 801731997163995174) (lf 2105583) (lf 2105583))) (node (node (lf 14429905047) (lf 136347495596056) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705601568) (lf 74774039224328) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9150666052579048063176) (lf 747672308961034248) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359007) (lf 7748542335944778924082) (lf 3359007) (lf 3359007))) (node (node (lf 1826971) (lf 109962840309806) (lf 1826971) (lf 1826971)) (node (lf 8634058124478159274122) (lf 118757188689940) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846332147) (lf 990873288056143884) (lf 16846332147) (lf 16846332147)) (node (lf 3359063) (lf 1044953874094161990) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122313) (lf 927851487487967304) (lf 1122313) (lf 1122313)) (node (lf 133603213615283) (lf 9298239979323086733370) (lf 133603213615283) (lf 133603213615283)) (node (lf 136354006221000) (lf 990896933730746424) (lf 136354006221000) (lf 136354006221000)) (node (lf 8389615707) (lf 7748434233061047418900) (lf 8389615707) (lf 8389615707))) (node (node (lf 3422724115) (lf 85767007469592) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023577) (lf 1117012562409111636) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925315) (lf 127557845188703) (lf 1925315) (lf 1925315)) (node (lf 8658034801) (lf 990910676418134054) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959644179) (lf 7084369465202851627036) (lf 3959644179) (lf 3959644179)) (node (lf 47834057990151) (lf 122607492284428) (lf 47834057990151) (lf 47834057990151)) (node (lf 68726792478797) (lf 828737102253850632) (lf 68726792478797) (lf 68726792478797)) (node (lf 3162419) (lf 118759604322360) (lf 3162419) (lf 3162419))) (node (node (lf 105563922071696) (lf 837768492375031860) (lf 105563922071696) (lf 105563922071696)) (node (lf 13893197967) (lf 1004400584578973734) (lf 13893197967) (lf 13893197967)) (node (lf 112434676557187077582389332) (lf 14495858700) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3260771) (lf 9003002015344788996178) (lf 3260771) (lf 3260771)))) (node (node (node (lf 109960827576452) (lf 16644595832) (lf 109960827576452) (lf 109960827576452)) (node (lf 64325524299797) (lf 1135012667535818816) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003407855771) (lf 127556167467068) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732019293) (lf 118757188403220) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 15944596496403) (lf 1135006070465789976) (lf 15944596496403) (lf 15944596496403)) (node (lf 94905178124558541550600218) (lf 122608834625599) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047274567) (lf 127550597431391) (lf 7047274567) (lf 7047274567)) (node (lf 3285391) (lf 1098979471933243434) (lf 3285391) (lf 3285391))) (node (node (lf 33537319477269) (lf 9150449837458353291292) (lf 33537319477269) (lf 33537319477269)) (node (lf 8486466157489704943750) (lf 120959097602060) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194347) (lf 1098953083654209544) (lf 16175194347) (lf 16175194347)) (node (lf 3326269) (lf 9002956965054864048184) (lf 3326269) (lf 3326269))) (node (node (lf 100067236438150) (lf 927840484922605620) (lf 100067236438150) (lf 100067236438150)) (node (lf 63227757764691) (lf 122607492284458) (lf 63227757764691) (lf 63227757764691)) (node (lf 1135043461982748852) (lf 990893079265738764) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3506545))))) (node (node (node (node (node (lf 155653) (lf 3342709) (lf 155653) (lf 155653)) (node (lf 3825524745) (lf 1135006070466052148) (lf 3825524745) (lf 3825524745)) (node (lf 12470404365078758055954) (lf 14965768234) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 7986896983) (lf 111055640952844) (lf 7986896983) (lf 7986896983))) (node (node (lf 2885902347) (lf 79169937670160) (lf 2885902347) (lf 2885902347)) (node (lf 16443154611) (lf 138551351017536) (lf 16443154611) (lf 16443154611)) (node (lf 9224371956933029609626) (lf 134148203995196) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366077) (lf 972886381095862292) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 46731190542357) (lf 100061195714584) (lf 46731190542357) (lf 46731190542357)) (node (lf 137451705688218) (lf 122604673400840) (lf 137451705688218) (lf 137451705688218)) (node (lf 6912794663) (lf 134148204101727) (lf 6912794663) (lf 6912794663)) (node (lf 3244301) (lf 134148203708458) (lf 3244301) (lf 3244301))) (node (node (lf 85837127537679366701088780) (lf 9298059818845317169180) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7047028745) (lf 127558314950668) (lf 7047028745) (lf 7047028745)) (node (lf 16040911055) (lf 891787500258377736) (lf 16040911055) (lf 16040911055)) (node (lf 3473729) (lf 990893080339775544) (lf 3473729) (lf 3473729)))) (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594819598) (lf 963870381587398710) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327135158293) (lf 97862910705714) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259515448) (lf 120960775323660) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5301739535) (lf 7600869285471334072336) (lf 5301739535) (lf 5301739535)) (node (lf 100617327796375) (lf 136352864600136) (lf 100617327796375) (lf 100617327796375)) (node (lf 16913244378) (lf 1098987168514957382) (lf 16913244378) (lf 16913244378)) (node (lf 1056863) (lf 8560280123490093989908) (lf 1056863) (lf 1056863))) (node (node (lf 98966516703364) (lf 109956263641112) (lf 98966516703364) (lf 98966516703364)) (node (lf 516155) (lf 945860934235734024) (lf 516155) (lf 516155)) (node (lf 7047274569) (lf 6567707497755597504520) (lf 7047274569) (lf 7047274569)) (node (lf 3408153) (lf 828760195219259442) (lf 3408153) (lf 3408153))) (node (node (lf 778263) (lf 9298239962830412316700) (lf 778263) (lf 778263)) (node (lf 12175256455500821782538) (lf 105013293056020) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 17248952553) (lf 990866692060708872) (lf 17248952553) (lf 17248952553)) (node (lf 3162443) (lf 1098993765584617532) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4765048839) (lf 10469269532) (lf 4765048839) (lf 4765048839)) (node (lf 32439284441139) (lf 9298023806540972556346) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804250415255) (lf 1098983324385181746) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303956185305) (lf 828743699055067156) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 18143082815497) (lf 9664299024) (lf 18143082815497) (lf 18143082815497)) (node (lf 3825655833) (lf 1135043453861691468) (lf 3825655833) (lf 3825655833)) (node (lf 843811) (lf 990907373118521426) (lf 843811) (lf 843811)) (node (lf 2056415) (lf 972878685722312742) (lf 2056415) (lf 2056415))) (node (node (lf 31338296188949) (lf 1117024657037197336) (lf 31338296188949) (lf 31338296188949)) (node (lf 1630403) (lf 105013292728332) (lf 1630403) (lf 1630403)) (node (lf 1117024664621449416) (lf 9002758780282980319240) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3375401) (lf 990910677223440434) (lf 3375401) (lf 3375401))) (node (node (lf 8191210140627507527822) (lf 136351119769646) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51132458688525) (lf 1044940126843371540) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846315731) (lf 91263491948556) (lf 16846315731) (lf 16846315731)) (node (lf 3440987) (lf 9003056051943247773766) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1677860873) (lf 1117002671837872200) (lf 1677860873) (lf 1677860873)) (node (lf 1089973376620322962) (lf 9150485886046581620800) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 50033349713947) (lf 1099000916973879352) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599003) (lf 9002812830075578630164) (lf 16980599003) (lf 16980599003))) (node (node (lf 10134659219) (lf 810743593928343576) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184565) (lf 119861129461846) (lf 136902151184565) (lf 136902151184565)) (node (lf 7852597349) (lf 134154915668084) (lf 7852597349) (lf 7852597349)) (node (lf 17249050817) (lf 9003056034351061729318) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550643867) (lf 837755297698627612) (lf 12550643867) (lf 12550643867)) (node (lf 12027736550504854511622) (lf 6375833612) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13429788193594314408012) (lf 8117396129536604045320) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3424565) (lf 972886383511781432) (lf 3424565) (lf 3424565))) (node (node (lf 1876149) (lf 864790090139303988) (lf 1876149) (lf 1876149)) (node (lf 16174932169) (lf 1004411579695415334) (lf 16174932169) (lf 16174932169)) (node (lf 139104933028083) (lf 945853783786012684) (lf 139104933028083) (lf 139104933028083)) (node (lf 3244397) (lf 120960775454812) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 9518673074317735018500) (lf 3449251) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 162734700691494) (lf 138550545711156) (lf 162734700691494) (lf 162734700691494)) (node (lf 133605361377491) (lf 14497079338) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130791) (lf 7248248844) (lf 16712130791) (lf 16712130791))) (node (node (lf 111061010333835) (lf 1134986279256260624) (lf 111061010333835) (lf 111061010333835)) (node (lf 16443154581) (lf 109956800544840) (lf 16443154581) (lf 16443154581)) (node (lf 68725718605909) (lf 945864779774967878) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419772) (lf 8560199058696801173524) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 83418980732527781374738436) (lf 1135007169977434136) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33539064504349) (lf 105012487602184) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638257831) (lf 74769609359368) (lf 15638257831) (lf 15638257831)) (node (lf 3375377) (lf 1098993765584617514) (lf 3375377) (lf 3375377))) (node (node (lf 121506840682645) (lf 1134992876326453276) (lf 121506840682645) (lf 121506840682645)) (node (lf 128107668906183) (lf 134153237331980) (lf 128107668906183) (lf 128107668906183)) (node (lf 1974385) (lf 8560199052099731406856) (lf 1974385) (lf 1974385)) (node (lf 3178821) (lf 1098979471933669432) (lf 3178821) (lf 3178821)))) (node (node (node (lf 106501) (lf 3539327) (lf 106501) (lf 106501)) (node (lf 131403384938639) (lf 12214501430) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852433429) (lf 909832140035276850) (lf 7852433429) (lf 7852433429)) (node (lf 136905775554793) (lf 1044956066809085964) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5301985295) (lf 9297969740255699828752) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925158) (lf 13825065036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553297944732) (lf 118760812568650) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007711) (lf 9003056024455457079316) (lf 1007711) (lf 1007711))) (node (node (lf 3691192343) (lf 5637767192) (lf 3691192343) (lf 3691192343)) (node (lf 1564859) (lf 122610043125768) (lf 1564859) (lf 1564859)) (node (lf 8121032777) (lf 7748299118475156291592) (lf 8121032777) (lf 8121032777)) (node (lf 3522841) (lf 990889780730888242) (lf 3522841) (lf 3522841))) (node (node (lf 1319063) (lf 8855247898978539700270) (lf 1319063) (lf 1319063)) (node (lf 120410416439435) (lf 1004411578487455764) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986913395) (lf 81366679191564) (lf 7986913395) (lf 7986913395)) (node (lf 3359055) (lf 134154915053628) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355786375) (lf 107214463991860) (lf 13355786375) (lf 13355786375)) (node (lf 92487031319406406334308386) (lf 1135009369000869946) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9076798002144061571222) (lf 891817741928415288) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302812360920) (lf 1044916484390076436) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1224996691971768328) (lf 119856431841296) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 35737953542169) (lf 119860592590926) (lf 35737953542169) (lf 35737953542169)) (node (lf 1925349) (lf 1044957723190165586) (lf 1925349) (lf 1925349)) (node (lf 2023615) (lf 1044926379994873894) (lf 2023615) (lf 2023615))) (node (node (lf 10330428900450345598996) (lf 7084360458003596869660) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1459221260487196744) (lf 91265840758796) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 7315742763) (lf 74774038790152) (lf 7315742763) (lf 7315742763)) (node (lf 3309867) (lf 990889781804892210) (lf 3309867) (lf 3309867))) (node (node (lf 4362346525) (lf 819754093865517108) (lf 4362346525) (lf 4362346525)) (node (lf 7315496973) (lf 81371108990996) (lf 7315496973) (lf 7315496973)) (node (lf 2007157) (lf 1044926379994693644) (lf 2007157) (lf 2007157)) (node (lf 3244381) (lf 990902975944425546) (lf 3244381) (lf 3244381)))) (node (node (node (lf 110510650499207) (lf 1597516) (lf 110510650499207) (lf 110510650499207)) (node (lf 64325255864371) (lf 1080969471202000960) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003542139091) (lf 122609640030268) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250203) (lf 972878684514353172) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013723795) (lf 900818886352863256) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 138553095848026) (lf 136352328261814) (lf 136352328261814)) (node (lf 958565) (lf 1044956066809110620) (lf 958565) (lf 958565)) (node (lf 1157563659344281792) (lf 1098976173398310954) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 12550627467) (lf 9150422815860589019164) (lf 12550627467) (lf 12550627467)) (node (lf 118210990497927) (lf 111057050353676) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584211051) (lf 891787497708158984) (lf 7584211051) (lf 7584211051)) (node (lf 3359035) (lf 972888582535069752) (lf 3359035) (lf 3359035))) (node (node (lf 3691372583) (lf 900818886621462580) (lf 3691372583) (lf 3691372583)) (node (lf 16107815112) (lf 1004423674323501094) (lf 16107815112) (lf 16107815112)) (node (lf 139104933028021) (lf 97863783038988) (lf 139104933028021) (lf 139104933028021)) (node (lf 3211631) (lf 134154915053676) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 10994520702000933650442) (lf 9297996782744185028662) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1089988771729391762) (lf 7248535594) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880247) (lf 118760812396556) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887580933094851559428) (lf 702640712344371216) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 93696104730989123407855638) (lf 1135017065582264392) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 990900776048754758) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719069) (lf 8117513229723985657876) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 83418980840616371656237060) (lf 1135009369000722456) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 68723839311925) (lf 1004403881100640264) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577781927) (lf 891787497707765768) (lf 16577781927) (lf 16577781927)) (node (lf 3490065) (lf 1098999263142838314) (lf 3490065) (lf 3490065))) (node (node (lf 120956816408724) (lf 10469670940) (lf 120956816408724) (lf 120956816408724)) (node (lf 14564270217) (lf 1004393986301149204) (lf 14564270217) (lf 14564270217)) (node (lf 13577380161132323242088) (lf 8560235080896750436360) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3293509) (lf 1098987168514752572) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1220741) (lf 13087408144) (lf 1220741) (lf 1220741)) (node (lf 1974447) (lf 138550679928886) (lf 1974447) (lf 1974447)) (node (lf 12618104422856248672326) (lf 118759201955890) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905775456441) (lf 1099005860212703244) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11745222795) (lf 102264245534736) (lf 11745222795) (lf 11745222795)) (node (lf 1515577) (lf 136347495596108) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 1044946177043005514) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 91266713206822) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429642899) (lf 136347495530520) (lf 14429642899) (lf 14429642899)) (node (lf 11806208975238779568160) (lf 1044909887320743944) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136905372803301) (lf 666607518889443336) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473693) (lf 972886383109128242) (lf 3473693) (lf 3473693))) (node (node (lf 1269911) (lf 9297996778346138517550) (lf 1269911) (lf 1269911)) (node (lf 981897982089117834) (lf 945860935041040404) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8255332403) (lf 909808493555515404) (lf 8255332403) (lf 8255332403)) (node (lf 3195219) (lf 127550597431356) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13355901063) (lf 13087752250) (lf 13355901063) (lf 13355901063)) (node (lf 100617462112403) (lf 131953878499386) (lf 100617462112403) (lf 100617462112403)) (node (lf 136354006221000) (lf 1004418177973239864) (lf 136354006221000) (lf 136354006221000)) (node (lf 9445854497302006923448) (lf 801722101559345172) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1204243) (lf 837755296490422296) (lf 1204243) (lf 1204243)) (node (lf 66524279119897) (lf 14362001492) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990887) (lf 1099000918718709842) (lf 1990887) (lf 1990887)) (node (lf 8658067577) (lf 909818391442309158) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269787) (lf 98966515908636) (lf 1269787) (lf 1269787)) (node (lf 1459221260487196676) (lf 14965620748) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 16846250187) (lf 972875385174114312) (lf 16846250187) (lf 16846250187)) (node (lf 3440943) (lf 891813885987225656) (lf 3440943) (lf 3440943))) (node (node (lf 10805813393) (lf 9297978767246163886132) (lf 10805813393) (lf 10805813393)) (node (lf 12322920488879339913230) (lf 105014500868134) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727597867061) (lf 101158828195852) (lf 68727597867061) (lf 68727597867061)) (node (lf 3162467) (lf 118761349546066) (lf 3162467) (lf 3162467)))) (node (node (node (lf 900799099506311300) (lf 14362894422) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 33538930286613) (lf 12885590080) (lf 33538930286613) (lf 33538930286613)) (node (lf 138003542139035) (lf 120952655151164) (lf 138003542139035) (lf 138003542139035)) (node (lf 2072701) (lf 9002839851673342902292) (lf 2072701) (lf 2072701))) (node (node (lf 14161436819) (lf 981883680853491736) (lf 14161436819) (lf 14161436819)) (node (lf 32439015923739) (lf 9298276037806919712880) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892455) (lf 1098999268176199772) (lf 1892455) (lf 1892455)) (node (lf 3227907) (lf 118759604289578) (lf 3227907) (lf 3227907))) (node (node (lf 1286173) (lf 864776895999770652) (lf 1286173) (lf 1286173)) (node (lf 7896134315035445444742) (lf 14497079308) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449927759) (lf 990866690986704904) (lf 7449927759) (lf 7449927759)) (node (lf 3522875) (lf 8117513249515194957880) (lf 3522875) (lf 3522875))) (node (node (lf 100617059360903) (lf 98961684267060) (lf 100617059360903) (lf 100617059360903)) (node (lf 16107765904) (lf 1098983323579875366) (lf 16107765904) (lf 16107765904)) (node (lf 1135043461982863540) (lf 909828284765110284) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3441009) (lf 1099005860212736104) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1204363) (lf 3506557) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 105565330604086) (lf 1433647) (lf 1433647)) (node (lf 64327672045651) (lf 134155384815658) (lf 64327672045651) (lf 64327672045651)) (node (lf 2039929) (lf 1098989367538040844) (lf 2039929) (lf 2039929))) (node (node (lf 9887797112474035109892) (lf 95667175669776) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 101717107957911) (lf 1135017065582329928) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718491165) (lf 108864469827654) (lf 68725718491165) (lf 68725718491165)) (node (lf 139105000128732) (lf 990910675210174484) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 85771907383428) (lf 12885426200) (lf 85771907383428) (lf 85771907383428)) (node (lf 11658900736126696767540) (lf 122604673794056) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 66528037642343) (lf 990866690986311688) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277077) (lf 828760191998033970) (lf 3277077) (lf 3277077))) (node (node (lf 778273) (lf 119857237147676) (lf 778273) (lf 778273)) (node (lf 1663051) (lf 1004400583371014164) (lf 1663051) (lf 1663051)) (node (lf 1657395039200706664) (lf 1044953869933412360) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3227975) (lf 111057922768956) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617319431) (lf 113262784528408) (lf 2617319431) (lf 2617319431)) (node (lf 1974417) (lf 864793388674187322) (lf 1974417) (lf 1974417)) (node (lf 135804250415315) (lf 1044957721042681906) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303956283577) (lf 7748380189865518874644) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13892968591) (lf 9298023783451228373008) (lf 13892968591) (lf 13892968591)) (node (lf 66524279136309) (lf 14630469708) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827023) (lf 1099000918181838922) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 801732000385220646) (lf 2105567) (lf 2105567))) (node (node (lf 963870385950048390) (lf 14630469656) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11806492703664705568800) (lf 122604674187272) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1117024664621465828) (lf 972868788104249352) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408159) (lf 909824988512075826) (lf 3408159) (lf 3408159))) (node (node (lf 1237135) (lf 11677564974) (lf 1237135) (lf 1237135)) (node (lf 6241755211) (lf 122610043224084) (lf 6241755211) (lf 6241755211)) (node (lf 16443662547) (lf 81371108376588) (lf 16443662547) (lf 16443662547)) (node (lf 3490135) (lf 118760544239686) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13745036271623) (lf 109964249694280) (lf 13745036271623) (lf 13745036271623)) (node (lf 837769598330101906) (lf 9298276008120105762874) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 16644776136) (lf 1044940129259290680) (lf 16644776136) (lf 16644776136)) (node (lf 8389615675) (lf 972875385979420692) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570207763) (lf 85767544340504) (lf 5570207763) (lf 5570207763)) (node (lf 8120639513) (lf 16107044948) (lf 8120639513) (lf 8120639513)) (node (lf 1990851) (lf 127558315868264) (lf 1990851) (lf 1990851)) (node (lf 8658034753) (lf 1044953871946678310) (lf 8658034753) (lf 8658034753))) (node (node (lf 6107127819) (lf 100066027552796) (lf 6107127819) (lf 6107127819)) (node (lf 12027736550504854519879) (lf 105015708942348) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 68727060930637) (lf 7305739390291907379208) (lf 68727060930637) (lf 68727060930637)) (node (lf 3227955) (lf 990893079265771576) (lf 3227955) (lf 3227955))) (node (node (lf 319523) (lf 102266661453876) (lf 319523) (lf 319523)) (node (lf 16040714439) (lf 860288695038050342) (lf 16040714439) (lf 16040714439)) (node (lf 112434676557187077582389300) (lf 134148203560972) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3309923) (lf 1044950569519480914) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1138699) (lf 16913031292) (lf 1138699) (lf 1138699)) (node (lf 11363716799950966136852) (lf 117660629778496) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 138003407790235) (lf 7248273468) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926889558125) (lf 990873288056471572) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 29138736029715) (lf 837769590141796376) (lf 29138736029715) (lf 29138736029715)) (node (lf 138001260109979) (lf 14967046207) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047274535) (lf 127558314983528) (lf 7047274535) (lf 7047274535)) (node (lf 3293443) (lf 111055640952874) (lf 3293443) (lf 3293443))) (node (node (lf 33537050976269) (lf 9298023790048298139676) (lf 33537050976269) (lf 33537050976269)) (node (lf 1646665) (lf 120952655151116) (lf 1646665) (lf 1646665)) (node (lf 16175194343) (lf 7748524298456525225992) (lf 16175194343) (lf 16175194343)) (node (lf 3350935) (lf 990910677626093624) (lf 3350935) (lf 3350935))) (node (node (lf 126456052433063) (lf 113261777895476) (lf 126456052433063) (lf 126456052433063)) (node (lf 63228026216531) (lf 105015708942378) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147507) (lf 1044936275599491084) (lf 8121147507) (lf 8121147507)) (lf 3539313))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (node (lf 7046897703) (lf 119858847760436) (lf 7046897703) (lf 7046897703)) (node (lf 12470512451469814947858) (lf 108864469516330) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 7986798647) (lf 14496006156) (lf 7986798647) (lf 7986798647))) (node (node (lf 5033517067) (lf 79170474541072) (lf 5033517067) (lf 5033517067)) (node (lf 134702322573461) (lf 9150666030031676768320) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956382669815962) (lf 134155384815676) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329235005) (lf 8560181044298291658772) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 46732801155093) (lf 12214255640) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738222026805) (lf 860268901815189512) (lf 35738222026805) (lf 35738222026805)) (node (lf 16040927463) (lf 134155384815724) (lf 16040927463) (lf 16040927463)) (node (lf 3260685) (lf 1098987168514752554) (lf 3260685) (lf 3260685))) (node (node (lf 85837127663781805736280084) (lf 85767544733724) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14564270279) (lf 12818677772) (lf 14564270279) (lf 14564270279)) (node (lf 16040911023) (lf 9002902895471056437256) (lf 16040911023) (lf 16040911023)) (node (lf 3506497) (lf 9003002001051137835064) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 3441023) (lf 1409359877) (lf 1409359877)) (node (lf 11745419407) (lf 12214435894) (lf 11745419407) (lf 11745419407)) (node (lf 7852499029) (lf 122607492366386) (lf 7852499029) (lf 7852499029)) (node (lf 13872496543863466164280) (lf 127557845188620) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5301723147) (lf 810727103401459728) (lf 5301723147) (lf 5301723147)) (node (lf 135801968418983) (lf 138551887888456) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832844956) (lf 1099000917913403462) (lf 14832844956) (lf 14832844956)) (node (lf 1056831) (lf 990873289130475540) (lf 1056831) (lf 1056831))) (node (node (lf 1237015) (lf 109956800512024) (lf 1237015) (lf 1237015)) (node (lf 516151) (lf 945830694914506760) (lf 516151) (lf 516151)) (node (lf 66528037642313) (lf 6789068426640514777096) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424537) (lf 9002839868166017318962) (lf 3424537) (lf 3424537))) (node (node (lf 778255) (lf 9298275991627431346204) (lf 778255) (lf 778255)) (node (lf 12175328513094859710474) (lf 81370236289044) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1974505) (lf 1044909887589253128) (lf 1974505) (lf 1974505)) (node (lf 3244363) (lf 120960775323708) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9597689991) (lf 13087506460) (lf 9597689991) (lf 9597689991)) (node (lf 63225878454323) (lf 9298059835337991585850) (lf 63225878454323) (lf 63225878454323)) (node (lf 135804116066455) (lf 1099000916571226162) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956185273) (lf 81367887331348) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1224988445433233416) (lf 1134986279256686608) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8120639543) (lf 13825114190) (lf 8120639543) (lf 8120639543)) (node (lf 942187) (lf 1004423677276291154) (lf 942187) (lf 942187)) (node (lf 2056383) (lf 828753598149492774) (lf 2056383) (lf 2056383))) (node (node (lf 31337759285257) (lf 1135043453861691416) (lf 31337759285257) (lf 31337759285257)) (node (lf 1663171) (lf 81370235961356) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 828737101985300488) (lf 1925227) (lf 1925227)) (node (lf 3424553) (lf 1044953872751984690) (lf 3424553) (lf 3424553))) (node (node (lf 1318945) (lf 138550143057966) (lf 1318945) (lf 1318945)) (node (lf 59928551710733) (lf 1044916484390510612) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846315699) (lf 909818389160312844) (lf 16846315699) (lf 16846315699)) (node (lf 3490139) (lf 1098987168515063878) (lf 3490139) (lf 3490139)))) (node (node (node (lf 40133852274697) (lf 5637767203) (lf 40133852274697) (lf 40133852274697)) (node (lf 1482805) (lf 9298059838636526469184) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357961242) (lf 108864469516348) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 828743699323617300) (lf 16980598971) (lf 16980598971))) (node (node (lf 10403094675) (lf 11677319192) (lf 10403094675) (lf 10403094675)) (node (lf 105565532897460) (lf 131955757547606) (lf 105565532897460) (lf 105565532897460)) (node (lf 860261) (lf 134154915053663) (lf 860261) (lf 860261)) (node (lf 17249018097) (lf 97860561813546) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698127515) (lf 837755298235498524) (lf 14698127515) (lf 14698127515)) (node (lf 118211393167559) (lf 14965768204) (lf 118211393167559) (lf 118211393167559)) (node (lf 13429788191944845590604) (lf 8560117987306438590472) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3359031) (lf 8560181064089500958776) (lf 3359031) (lf 3359031))) (node (node (lf 1876101) (lf 105565196386356) (lf 1876101) (lf 1876101)) (node (lf 13893181585) (lf 1004413778718703654) (lf 13893181585) (lf 13893181585)) (node (lf 136905641320629) (lf 118759201587212) (lf 136905641320629) (lf 136905641320629)) (node (lf 3260781) (lf 1098999269853921372) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (node (lf 1333122668064718856) (lf 7084387493895012302902) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 120410953375891) (lf 14967046186) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130775) (lf 134148203708428) (lf 16712130775) (lf 16712130775))) (node (node (lf 42332338626571) (lf 6641530507245635469328) (lf 42332338626571) (lf 42332338626571)) (node (lf 1098979476296319124) (lf 963880277192048712) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51133398294557) (lf 1004418178912763974) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658288700) (lf 909808495837659156) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 83418980840616371656237074) (lf 864793387331960856) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 68723570860085) (lf 860285394489851912) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040911047) (lf 801715503818178568) (lf 16040911047) (lf 16040911047)) (node (lf 3408145) (lf 127557845188650) (lf 3408145) (lf 3408145))) (node (node (lf 87971467575444) (lf 113260167282716) (lf 87971467575444) (lf 87971467575444)) (node (lf 119310502125705) (lf 134148203995148) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129856946281) (lf 909801898767892488) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195205) (lf 118760543928380) (lf 3195205) (lf 3195205)))) (node (node (node (lf 172037) (lf 109964249595939) (lf 172037) (lf 172037)) (node (lf 1071961176664227982) (lf 1116992771199762486) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 945860937054306354) (lf 1761367) (lf 1761367)) (node (lf 136905775554777) (lf 120953527566348) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 9731956875) (lf 100065222246416) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651925142) (lf 117653516222540) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16913244316) (lf 122610043666506) (lf 16913244316) (lf 16913244316)) (node (lf 974959) (lf 1098959680724369428) (lf 974959) (lf 974959))) (node (node (lf 5838675991) (lf 117653516156952) (lf 5838675991) (lf 5838675991)) (node (lf 1564855) (lf 990866691188293640) (lf 1564855) (lf 1564855)) (node (lf 108807751488355205487820872) (lf 972858892499451912) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375389) (lf 1044932977064640562) (lf 3375389) (lf 3375389))) (node (node (lf 1319055) (lf 9297969756748374245422) (lf 1319055) (lf 1319055)) (node (lf 129206509461643) (lf 909832138022010900) (lf 129206509461643) (lf 129206509461643)) (node (lf 7852679251) (lf 801722100888010764) (lf 7852679251) (lf 7852679251)) (node (lf 3408207) (lf 1044956066809086012) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11208351879) (lf 13087703092) (lf 11208351879) (lf 11208351879)) (node (lf 92487031301390908245950482) (lf 12482936890) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061472918) (lf 1004411580903374904) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302812360888) (lf 81371108556820) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1187983) (lf 131951059927056) (lf 1187983) (lf 1187983)) (node (lf 66524816023605) (lf 131955220676686) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990885) (lf 115455969452114) (lf 1990885) (lf 1990885)) (node (lf 1958111) (lf 91266713354278) (lf 1958111) (lf 1958111))) (node (node (lf 10330428896601853558792) (lf 7379508363183486566428) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1459212463857270788) (lf 122606686879756) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 7449960523) (lf 1098953083654062088) (lf 7449960523) (lf 7449960523)) (node (lf 3326251) (lf 1044932977333436466) (lf 3326251) (lf 3326251))) (node (node (lf 2214797329) (lf 100067638165556) (lf 2214797329) (lf 2214797329)) (node (lf 59929625468941) (lf 122605479493652) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727597867123) (lf 91266713174028) (lf 68727597867123) (lf 68727597867123)) (node (lf 3277149) (lf 1044946171472969802) (lf 3277149) (lf 3277149)))) (node (node (node (lf 110510650499205) (lf 13826023502) (lf 110510650499205) (lf 110510650499205)) (node (lf 33538661834773) (lf 1116998268757835840) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733439131) (lf 14497079356) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250171) (lf 8117396136133673811988) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161207443) (lf 98961147199512) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261812) (lf 136355548954736) (lf 136352328261812) (lf 136352328261812)) (node (lf 16443580645) (lf 1044957723861254236) (lf 16443580645) (lf 16443580645)) (node (lf 3162371) (lf 101159096746026) (lf 3162371) (lf 3162371))) (node (node (lf 14698111115) (lf 9297996768450533867548) (lf 14698111115) (lf 14698111115)) (node (lf 127008023109831) (lf 115461539381260) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211047) (lf 909801896486076424) (lf 7584211047) (lf 7584211047)) (node (lf 3391803) (lf 8117477220718175928376) (lf 3391803) (lf 3391803))) (node (node (lf 6912598055) (lf 900818887158333492) (lf 6912598055) (lf 6912598055)) (node (lf 13826064528) (lf 1044940128051331110) (lf 13826064528) (lf 13826064528)) (node (lf 139104664461493) (lf 1098976173398310924) (lf 139104664461493) (lf 139104664461493)) (node (lf 3285391) (lf 1044956067077619804) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 1138823) (lf 1138823)) (node (lf 10994736881380318601250) (lf 7379562420672666271798) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1089990970752647314) (lf 14966161450) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781975) (lf 990902974870536204) (lf 16577781975) (lf 16577781975))) (node (node (lf 81000833945388945089052676) (lf 85771570872336) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 93696104730989123407757334) (lf 13422461000) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718556749) (lf 1004423676470984774) (lf 68725718556749) (lf 68725718556749)) (node (lf 140754468946164) (lf 8560235087493820203028) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 99516339626131) (lf 900825483422728216) (lf 99516339626131) (lf 99516339626131)) (node (lf 68723839311901) (lf 74771019038728) (lf 68723839311901) (lf 68723839311901)) (node (lf 15503777959) (lf 909801896485683208) (lf 15503777959) (lf 15503777959)) (node (lf 3522833) (lf 127550597431338) (lf 3522833) (lf 3522833))) (node (node (lf 120957017759892) (lf 1116978477548601372) (lf 120957017759892) (lf 120957017759892)) (node (lf 15638012041) (lf 105013292908564) (lf 15638012041) (lf 15638012041)) (node (lf 1657386792662171752) (lf 945830695786921992) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3342661) (lf 945866977925742652) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 107214061027352) (lf 1105927) (lf 1105927)) (node (lf 16174669969) (lf 9150666024534118629430) (lf 16174669969) (lf 16174669969)) (node (lf 12618104422856248672278) (lf 122610043469874) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775325369) (lf 134148204101644) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 13892706443) (lf 9297996761853464100880) (lf 13892706443) (lf 13892706443)) (node (lf 35737953558581) (lf 138546787287116) (lf 35737953558581) (lf 35737953558581)) (node (lf 778319) (lf 111057922941002) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 1098969576328478758) (lf 2105595) (lf 2105595))) (node (node (lf 12282159239) (lf 138546787221528) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705601592) (lf 1044957718224109576) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136904835899593) (lf 9002677715489687502856) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490077) (lf 891810590002561074) (lf 3490077) (lf 3490077))) (node (node (lf 1269903) (lf 105564793733166) (lf 1269903) (lf 1269903)) (node (lf 1053955576127045770) (lf 1004418175557320724) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7718199347) (lf 945837291111350284) (lf 7718199347) (lf 7718199347)) (node (lf 3227987) (lf 1099005860212703292) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13356032135) (lf 1135014320964337722) (lf 13356032135) (lf 13356032135)) (node (lf 133602945179827) (lf 136351925076026) (lf 133602945179827) (lf 133602945179827)) (node (lf 14564376776) (lf 118760075100216) (lf 14564376776) (lf 14564376776)) (node (lf 9445854496202495295672) (lf 7305712375291212873748) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1543675923) (lf 864776894657298456) (lf 1543675923) (lf 1543675923)) (node (lf 4362543129) (lf 1117010363385823316) (lf 4362543129) (lf 4362543129)) (node (lf 1892547) (lf 120960775348316) (lf 1892547) (lf 1892547)) (node (lf 8658067569) (lf 945847188461338662) (lf 8658067569) (lf 8658067569))) (node (node (lf 3959660571) (lf 9297969746852769595420) (lf 3959660571) (lf 3959660571)) (node (lf 1630279) (lf 105015306240012) (lf 1630279) (lf 1630279)) (node (lf 137454927306954) (lf 801715507710803976) (lf 137454927306954) (lf 137454927306954)) (node (lf 3506479) (lf 909828284765143096) (lf 3506479) (lf 3506479))) (node (node (lf 12953329821) (lf 7084387492795500675124) (lf 12953329821) (lf 12953329821)) (node (lf 13893198023) (lf 122606686912550) (lf 13893198023) (lf 13893198023)) (node (lf 66528305913909) (lf 4026875916) (lf 66528305913909) (lf 66528305913909)) (node (lf 3195235) (lf 1098997070428012626) (lf 3195235) (lf 3195235)))) (node (node (node (lf 109960357789828) (lf 14631329882) (lf 109960357789828) (lf 109960357789828)) (node (lf 64325524332597) (lf 1080969471202066496) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003407855819) (lf 122610311200828) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084845) (lf 891794094777925652) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7748434236364146507923) (lf 12080021528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 67623924949035) (lf 122605479125012) (lf 67623924949035) (lf 67623924949035)) (node (lf 7449944167) (lf 1099000919389798492) (lf 7449944167) (lf 7449944167)) (node (lf 3252619) (lf 1044936275599491114) (lf 3252619) (lf 3252619))) (node (node (lf 15944730714125) (lf 105563585773596) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486430125394151096454) (lf 14496292876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449731119) (lf 1044909887320457224) (lf 7449731119) (lf 7449731119)) (node (lf 3178813) (lf 8560235107285029503032) (lf 3178813) (lf 3178813))) (node (node (lf 127005875364007) (lf 12080218164) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728595) (lf 1099000915765919782) (lf 1728595) (lf 1728595)) (node (lf 1117027414004498612) (lf 945857082320945164) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3457393)))) (node (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (node (lf 25841409253391) (lf 9150449851752004452406) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995624981) (lf 860288695843356722) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528440393833) (lf 118761349333004) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9887797112474236461060) (lf 6715425569931664982032) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 135802102669491) (lf 117661166649416) (lf 135802102669491) (lf 135802102669491)) (node (lf 12839492372788973043788) (lf 108858899685446) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 140754468896988) (lf 1044953870738718740) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 98966516703378) (lf 1080969471201902616) (lf 98966516703378) (lf 98966516703378)) (node (lf 11658900734477227950108) (lf 891817738707189768) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 62129454243913) (lf 1044909887320064008) (lf 62129454243913) (lf 62129454243913)) (node (lf 3293461) (lf 7748461271151486107698) (lf 3293461) (lf 3293461))) (node (node (lf 221207) (lf 131951865233436) (lf 221207) (lf 221207)) (node (lf 50033081294923) (lf 860288693830090772) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194345) (lf 118756383490056) (lf 16175194345) (lf 16175194345)) (node (lf 3260743) (lf 990907372917112892) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4764803079) (lf 117660831105048) (lf 4764803079) (lf 4764803079)) (node (lf 16174817425) (lf 105565599039546) (lf 16174817425) (lf 16174817425)) (node (lf 119311441748119) (lf 97863783145522) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641238745) (lf 972868788909555732) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 7600842263877932630150) (lf 900799095412162576) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4362543159) (lf 16107044940) (lf 4362543159) (lf 4362543159)) (node (lf 843877) (lf 118761350226002) (lf 843877) (lf 843877)) (node (lf 2105535) (lf 9002812839971183280166) (lf 2105535) (lf 2105535))) (node (node (lf 13745439023113) (lf 16107044888) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526433) (lf 1098983321566609416) (lf 12953526433) (lf 12953526433)) (node (lf 1080992019110461640) (lf 8117315064743311228936) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3473695) (lf 972892980178993202) (lf 3473695) (lf 3473695))) (node (node (lf 1826967) (lf 113261375242286) (lf 1826967) (lf 1826967)) (node (lf 7315497035) (lf 990896931314827284) (lf 7315497035) (lf 7315497035)) (node (lf 16443662515) (lf 1098959680723648524) (lf 16443662515) (lf 16443662515)) (node (lf 3539287) (lf 1098997069622706246) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1140924423) (lf 963880284506996808) (lf 1140924423) (lf 1140924423)) (node (lf 1089973376620331187) (lf 900825483691229248) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1794139) (lf 1044957721445335096) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 8117369114535909539860) (lf 8255135803) (lf 8255135803))) (node (node (lf 3422740499) (lf 10469212184) (lf 3422740499) (lf 3422740499)) (node (lf 106115288719541) (lf 16643981396) (lf 106115288719541) (lf 106115288719541)) (node (lf 1089999768121016514) (lf 14497079404) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 8657969217) (lf 118758396756006) (lf 8657969217) (lf 8657969217))) (node (node (lf 6107389979) (lf 9297978754052024352796) (lf 6107389979) (lf 6107389979)) (node (lf 12027664488512367419398) (lf 101161445556236) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 110016824881924623630630988) (lf 7453313342881852227592) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3277107) (lf 1044936275599523896) (lf 3277107) (lf 3277107))) (node (node (lf 352291) (lf 9297996781644673400884) (lf 352291) (lf 352291)) (node (lf 13893165199) (lf 1004403883113906214) (lf 13893165199) (lf 13893165199)) (node (lf 112434528969722038816768052) (lf 828760191729549324) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3342691) (lf 9003056058540317540434) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2885787659) (lf 702640708586242064) (lf 2885787659) (lf 2885787659)) (node (lf 12416622771) (lf 119859653066816) (lf 12416622771) (lf 12416622771)) (node (lf 9224371956933029675210) (lf 7248535612) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889558077) (lf 1044916484390223892) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 46730922074131) (lf 864791188308672536) (lf 46730922074131) (lf 46730922074131)) (node (lf 104466155454618) (lf 127558314950719) (lf 104466155454618) (lf 104466155454618)) (node (lf 7449927751) (lf 1099005865245966440) (lf 7449927751) (lf 7449927751)) (node (lf 3318163) (lf 14496006186) (lf 3318163) (lf 3318163))) (node (node (lf 51129237020685) (lf 900805692481929244) (lf 51129237020685) (lf 51129237020685)) (node (lf 7047028807) (lf 122610311200780) (lf 7047028807) (lf 7047028807)) (node (lf 16175194319) (lf 972886380290555912) (lf 16175194319) (lf 16175194319)) (node (lf 3375425) (lf 1044953873154637880) (lf 3375425) (lf 3375425))) (node (node (lf 126455515504774) (lf 8855364995867386429492) (lf 126455515504774) (lf 126455515504774)) (node (lf 50033618214931) (lf 122607894986794) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147495) (lf 101162317971468) (lf 8121147495) (lf 8121147495)) (lf 3178869))))) (node (node (node (node (node (lf 90119) (lf 3375481) (lf 90119) (lf 90119)) (node (lf 7046750217) (lf 131953475846196) (lf 7046750217) (lf 7046750217)) (node (lf 12470512453668838203410) (lf 122609103093802) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 7986667575) (lf 120952453562380) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624270987) (lf 9663873040) (lf 13624270987) (lf 13624270987)) (node (lf 12416622741) (lf 9298239982621621616704) (lf 12416622741) (lf 12416622741)) (node (lf 1810525) (lf 909835982755938374) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 891794097328144404) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 46732801187861) (lf 1080963973643681816) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738222026781) (lf 1004384089891045384) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577798375) (lf 666607512983797768) (lf 16577798375) (lf 16577798375)) (node (lf 3293453) (lf 945866977925742634) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736280076) (lf 10469605404) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15638012103) (lf 7248535564) (lf 15638012103) (lf 15638012103)) (node (lf 16040714415) (lf 7748542312855034740744) (lf 16040714415) (lf 16040714415)) (node (lf 3522881) (lf 1044936275868319800) (lf 3522881) (lf 3522881)))) (node (node (node (lf 73733) (lf 3473791) (lf 73733) (lf 73733)) (node (lf 16040452263) (lf 1116992771199696950) (lf 16040452263) (lf 16040452263)) (node (lf 6241820693) (lf 891817741525762098) (lf 6241820693) (lf 6241820693)) (node (lf 13872528070710259417144) (lf 14496399372) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3154239495) (lf 98965710602256) (lf 3154239495) (lf 3154239495)) (node (lf 135801968320663) (lf 113255335444556) (lf 135801968320663) (lf 135801968320663)) (node (lf 138553297944732) (lf 945866978798223434) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007735) (lf 9003001981259928535060) (lf 1007735) (lf 1007735))) (node (node (lf 1677910035) (lf 13422362648) (lf 1677910035) (lf 1677910035)) (node (lf 516143) (lf 1004418174752014344) (lf 516143) (lf 516143)) (node (lf 8121098345) (lf 666607515668217864) (lf 8121098345) (lf 8121098345)) (node (lf 3473689) (lf 891810587452342322) (lf 3473689) (lf 3473689))) (node (node (lf 86441664369572614215221262) (lf 7600869301964008489006) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175328519691929477130) (lf 122605479100436) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 2105585) (lf 9003056017858387312648) (lf 2105585) (lf 2105585)) (node (lf 3293515) (lf 127557845188668) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10134560903) (lf 13087653934) (lf 10134560903) (lf 10134560903)) (node (lf 63225610002451) (lf 12482871354) (lf 63225610002451) (lf 63225610002451)) (node (lf 9076798002144061571270) (lf 105015708975160) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956054201) (lf 909808493555695636) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1224996691971784716) (lf 9664364560) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 66524279136281) (lf 1135020364117213262) (lf 66524279136281) (lf 66524279136281)) (node (lf 13060808272824844976162) (lf 1044950575089516626) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 2023663) (lf 9002839861568947552294) (lf 2023663) (lf 2023663))) (node (node (lf 84626873552489231146975240) (lf 95667980976156) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1728707) (lf 122605478772748) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 74770817564680) (lf 7449976939) (lf 7449976939)) (node (lf 3162411) (lf 118759202062386) (lf 3162411) (lf 3162411))) (node (node (lf 2214830105) (lf 6863008549512073887796) (lf 2214830105) (lf 2214830105)) (node (lf 7315628109) (lf 1044957719029415956) (lf 7315628109) (lf 7315628109)) (node (lf 16309182643) (lf 945847186716147724) (lf 16309182643) (lf 16309182643)) (node (lf 3539291) (lf 1044953874362597450) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4899086345) (lf 13086916684) (lf 4899086345) (lf 4899086345)) (node (lf 33538930286643) (lf 105558754033728) (lf 33538930286643) (lf 33538930286643)) (node (lf 104576584825608357357895706) (lf 122608834625596) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 7305739396888977145876) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013707411) (lf 819754091852234776) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120780468) (lf 131956025983066) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7852630117) (lf 134155385634932) (lf 7852630117) (lf 7852630117)) (node (lf 17249018049) (lf 945853783786012714) (lf 17249018049) (lf 17249018049))) (node (node (lf 12550627475) (lf 102265050841116) (lf 12550627475) (lf 12550627475)) (node (lf 127007486189767) (lf 108858027065356) (lf 127007486189767) (lf 127007486189767)) (node (lf 13429788193594314358860) (lf 828737105475076104) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3424567) (lf 891813888537444408) (lf 3424567) (lf 3424567))) (node (node (lf 15302295684) (lf 9150449850652492824628) (lf 15302295684) (lf 15302295684)) (node (lf 16174932113) (lf 1004418176765280294) (lf 16174932113) (lf 16174932113)) (node (lf 139104664576181) (lf 990889780730806284) (lf 139104664576181) (lf 139104664576181)) (node (lf 3309933) (lf 127557845221480) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 162734700691464) (lf 837769591349788726) (lf 162734700691464) (lf 162734700691464)) (node (lf 1089990970954113218) (lf 122610311200810) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130743) (lf 1044943972181000204) (lf 16712130743) (lf 16712130743))) (node (node (lf 42333143932939) (lf 6862891436130552741904) (lf 42333143932939) (lf 42333143932939)) (node (lf 1499191) (lf 13422395464) (lf 1499191) (lf 1499191)) (node (lf 68725718605901) (lf 118760544133190) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672121417788) (lf 9002920916466635718676) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 83418980840614172431630340) (lf 12482723864) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 68723570860061) (lf 1004400582565707784) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911015) (lf 828737101985054728) (lf 16040911015) (lf 16040911015)) (node (lf 3440913) (lf 14496399402) (lf 3440913) (lf 3440913))) (node (node (lf 990879889489084564) (lf 9298086840443081441308) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 128106595147913) (lf 134155384815628) (lf 128106595147913) (lf 128106595147913)) (node (lf 70926084186217) (lf 9002920909869565952008) (lf 70926084186217) (lf 70926084186217)) (node (lf 3227973) (lf 1044943972181000252) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 107212047581200) (lf 10000343173) (lf 10000343173)) (node (lf 1581231) (lf 131953610063926) (lf 1581231) (lf 1581231)) (node (lf 47834326425623) (lf 1004418177570586674) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775554745) (lf 1098999263142838284) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9731956871) (lf 9150404794865009737744) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651826838) (lf 119852807913548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 990902975072010314) (lf 1826911) (lf 1826911)) (node (lf 974943) (lf 828753594659717158) (lf 974943) (lf 974943))) (node (node (lf 5838921751) (lf 119852807847960) (lf 5838921751) (lf 5838921751)) (node (lf 1564847) (lf 1004423672310235144) (lf 1564847) (lf 1564847)) (node (lf 136905372803303) (lf 8117233999950018412552) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391773) (lf 97863783120946) (lf 3391773) (lf 3391773))) (node (node (lf 1564833) (lf 100067235512366) (lf 1564833) (lf 1564833)) (node (lf 129207314768011) (lf 909808494965243924) (lf 129207314768011) (lf 129207314768011)) (node (lf 7852679219) (lf 828743699054886924) (lf 7852679219) (lf 7852679219)) (node (lf 3490127) (lf 120953527566396) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13355835527) (lf 13087719478) (lf 13355835527) (lf 13355835527)) (node (lf 92487031319405306755432466) (lf 1135009369000935482) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798001593970114710) (lf 909832140437930040) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812229816) (lf 1098959680723828756) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1187977) (lf 136349106503696) (lf 1187977) (lf 1187977)) (node (lf 3825639449) (lf 136353267253326) (lf 3825639449) (lf 3825639449)) (node (lf 1876163) (lf 122609640243282) (lf 1876163) (lf 1876163)) (node (lf 1958079) (lf 1098969576328626214) (lf 1958079) (lf 1958079))) (node (node (lf 10330428900450345598984) (lf 810733699934355484) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1459221259950292996) (lf 12818137100) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 7181262891) (lf 6789203534629336137736) (lf 7181262891) (lf 7181262891)) (node (lf 3359023) (lf 9003056040948131495986) (lf 3359023) (lf 3359023))) (node (node (lf 4362346521) (lf 8855256909476329340980) (lf 4362346521) (lf 4362346521)) (node (lf 1695823) (lf 1098983322371915796) (lf 1695823) (lf 1695823)) (node (lf 64329148440629) (lf 1098969576328445964) (lf 64329148440629) (lf 64329148440629)) (node (lf 3318163) (lf 1098989367538319434) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79174032212100) (lf 1597524) (lf 79174032212100) (lf 79174032212100)) (node (lf 64325524299827) (lf 1135012667535753280) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003542139083) (lf 14496292924) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846119099) (lf 8560117993903508357140) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013756563) (lf 98961684070424) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 138554572243056) (lf 1531963) (lf 1531963)) (node (lf 1908965) (lf 120953527591004) (lf 1908965) (lf 1908965)) (node (lf 3187075) (lf 909828284765110314) (lf 3187075) (lf 3187075))) (node (node (lf 14698373275) (lf 7379562406379015110684) (lf 14698373275) (lf 14698373275)) (node (lf 118211393151111) (lf 115455096930316) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211023) (lf 945830694041911304) (lf 7584211023) (lf 7584211023)) (node (lf 3440955) (lf 909828287046959160) (lf 3440955) (lf 3440955))) (node (node (lf 6912663591) (lf 109963242962996) (lf 6912663591) (lf 6912663591)) (node (lf 16107815056) (lf 105014501408806) (lf 16107815056) (lf 16107815056)) (node (lf 1135043461982863588) (lf 101159096745996) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3375473) (lf 9003056064037875679324) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 10994736874783047434250) (lf 864791189114060854) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8929206034056095482002) (lf 134153237332010) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 1044946171204288524) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887797105876965343236) (lf 9297861653864642740240) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 93696104730988573316399126) (lf 1080973869248577608) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51132995575837) (lf 1044943978019749958) (lf 51132995575837) (lf 51132995575837)) (node (lf 1153060609606975708) (lf 945837292856688660) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 99516339626117) (lf 105558217064472) (lf 99516339626117) (lf 99516339626117)) (node (lf 68723570810909) (lf 105012487749640) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076870068535266164902) (lf 945830694041518088) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178773) (lf 1099005860212703274) (lf 3178773) (lf 3178773))) (node (node (lf 270359) (lf 1134992876326518812) (lf 270359) (lf 270359)) (node (lf 128107668906121) (lf 122605478952980) (lf 128107668906121) (lf 128107668906121)) (node (lf 1657395039200723052) (lf 9002956938666584981512) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3162439) (lf 118760812396604) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1006706695) (lf 107214597963800) (lf 1006706695) (lf 1006706695)) (node (lf 1581201) (lf 9298276005921082507318) (lf 1581201) (lf 1581201)) (node (lf 12618104422856248573974) (lf 1004423675128807474) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141303956283625) (lf 6567788569145960087572) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 11745222791) (lf 105562780467216) (lf 11745222791) (lf 11745222791)) (node (lf 3825655861) (lf 981902372551442508) (lf 3825655861) (lf 3825655861)) (node (lf 1827035) (lf 122609103372362) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 6789203551122010554406) (lf 2105591) (lf 2105591))) (node (node (lf 14429642887) (lf 688152) (lf 14429642887) (lf 14429642887)) (node (lf 96718788228421268288241696) (lf 105012488142856) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136905372803273) (lf 6789149491433807593480) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522845) (lf 9002902918560800620594) (lf 3522845) (lf 3522845))) (node (node (lf 1564827) (lf 900815588086579246) (lf 1564827) (lf 1564827)) (node (lf 1053962173196812426) (lf 118760074805268) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577896691) (lf 118757188075532) (lf 16577896691) (lf 16577896691)) (node (lf 3277139) (lf 134148204101692) (lf 3277139) (lf 3277139)))) (node (node (node (lf 7305658333200028598407) (lf 13087801408) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816485367955) (lf 138550948364346) (lf 102816485367955) (lf 102816485367955)) (node (lf 16644776150) (lf 122610043519032) (lf 16644776150) (lf 16644776150)) (node (lf 8389615731) (lf 7453286327881157722132) (lf 8389615731) (lf 8389615731))) (node (node (lf 1812111379) (lf 900805692213133336) (lf 1812111379) (lf 1812111379)) (node (lf 8120705081) (lf 14630469716) (lf 8120705081) (lf 8120705081)) (node (lf 1990891) (lf 122610312216668) (lf 1990891) (lf 1990891)) (node (lf 8658067521) (lf 9002956955159259398182) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107144219) (lf 6863008536317934354460) (lf 6107144219) (lf 6107144219)) (node (lf 47834058006599) (lf 97862910623756) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129722712141) (lf 9002812823478508863496) (lf 62129722712141) (lf 62129722712141)) (node (lf 3522863) (lf 945857082320977976) (lf 3522863) (lf 3522863))) (node (node (lf 12953329809) (lf 837768491838160948) (lf 12953329809) (lf 12953329809)) (node (lf 16040714443) (lf 860285396503117862) (lf 16040714443) (lf 16040714443)) (node (lf 68727329169461) (lf 115454224187404) (lf 68727329169461) (lf 68727329169461)) (node (lf 3228003) (lf 8560280157574954451026) (lf 3228003) (lf 3228003)))) (node (node (node (lf 109960827576454) (lf 16107724912) (lf 109960827576454) (lf 109960827576454)) (node (lf 64325255864341) (lf 1116998268757901376) (lf 64325255864341) (lf 64325255864341)) (node (lf 120410684874907) (lf 127550328660028) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084797) (lf 909808493555843092) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1220629) (lf 1116991671687872536) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 122606687084582) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7986815079) (lf 127556167499880) (lf 7986815079) (lf 7986815079)) (node (lf 3260675) (lf 101162317971498) (lf 3260675) (lf 3260675))) (node (node (lf 18143888187405) (lf 8855301932278463594524) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486466154191170060422) (lf 14967046156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 110620845065368920025317422) (lf 74774038937608) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3309885) (lf 945857084065988664) (lf 3309885) (lf 3309885))) (node (node (lf 127005875298439) (lf 1135006070465986612) (lf 127005875298439) (lf 127005875298439)) (node (lf 50033618231379) (lf 105015306240042) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135041812513980596) (lf 118759604289548) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 3482023)))) (node (node (node (node (lf 873778601320824964) (lf 3359103) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 61026049777679) (lf 9298023804341949300790) (lf 61026049777679) (lf 61026049777679)) (node (lf 7852433491) (lf 1004403883919212594) (lf 7852433491) (lf 7852433491)) (node (lf 70926621122665) (lf 1044950569250865164) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1171471) (lf 7379508356586416799760) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 119860189937736) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839352759550854397980) (lf 122608834936902) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 1056887) (lf 118757188796436) (lf 1056887) (lf 1056887))) (node (node (lf 98966046916740) (lf 1116998268757737496) (lf 98966046916740) (lf 98966046916740)) (node (lf 11658900736126696718364) (lf 1004411577682149384) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7584161895) (lf 74774038544392) (lf 7584161895) (lf 7584161895)) (node (lf 3326229) (lf 972878686527619122) (lf 3326229) (lf 3326229))) (node (node (lf 221199) (lf 136349911810076) (lf 221199) (lf 221199)) (node (lf 58829979639883) (lf 1004403881905946644) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974511) (lf 1098997065461956616) (lf 1974511) (lf 1974511)) (node (lf 3293511) (lf 1044950569250865212) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617368583) (lf 1597464) (lf 2617368583) (lf 2617368583)) (node (lf 131954281660560) (lf 8855301948771138011194) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804250415303) (lf 97863783407666) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641238713) (lf 9002758786880050085908) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1187857) (lf 900799095949033488) (lf 1187857) (lf 1187857)) (node (lf 35737953558553) (lf 16643981388) (lf 35737953558553) (lf 35737953558553)) (node (lf 876645) (lf 118761349439570) (lf 876645) (lf 876645)) (node (lf 2056439) (lf 828753594928267302) (lf 2056439) (lf 2056439))) (node (node (lf 31337759301653) (lf 16643981336) (lf 31337759301653) (lf 31337759301653)) (node (lf 17248559289) (lf 1098953083654496264) (lf 17248559289) (lf 17248559289)) (node (lf 1117020816129425608) (lf 8560036922513145774088) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3490079) (lf 945853785531105330) (lf 3490079) (lf 3490079))) (node (node (lf 1564815) (lf 11677630510) (lf 1564815) (lf 1564815)) (node (lf 5167996941) (lf 990873288258060308) (lf 5167996941) (lf 5167996941)) (node (lf 16577880275) (lf 801731996492808204) (lf 16577880275) (lf 16577880275)) (node (lf 3359067) (lf 8560280150977884684358) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1677795335) (lf 13423370312) (lf 1677795335) (lf 1677795335)) (node (lf 1089971177462849682) (lf 109964048269376) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 51133398278219) (lf 105015709368376) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599027) (lf 8560090972305744085012) (lf 16980599027) (lf 16980599027))) (node (node (lf 3422773267) (lf 1116978477548142616) (lf 3422773267) (lf 3422773267)) (node (lf 136901614297269) (lf 16912449620) (lf 136901614297269) (lf 136901614297269)) (node (lf 1876069) (lf 14496399455) (lf 1876069) (lf 1876069)) (node (lf 17249050873) (lf 8560280133385698639910) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361555) (lf 7084387479601361141788) (lf 10537361555) (lf 10537361555)) (node (lf 12027736546106405347334) (lf 122607894986764) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13429788193594314408036) (lf 7748461248061741924360) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309875) (lf 101162318004280) (lf 3309875) (lf 3309875))) (node (node (lf 417827) (lf 7379562419573154644020) (lf 417827) (lf 417827)) (node (lf 16040714383) (lf 105014501015590) (lf 16040714383) (lf 16040714383)) (node (lf 112434676543674628493180980) (lf 97860561813516) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3211625) (lf 1098993765584830546) (lf 3211625) (lf 3211625)))) (node (node (node (lf 5033271307) (lf 810727101253746704) (lf 5033271307) (lf 5033271307)) (node (lf 134702591025331) (lf 131954281152576) (lf 134702591025331) (lf 134702591025331)) (node (lf 8191345281055680184474) (lf 14966161468) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889492573) (lf 81371108704276) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 15944596496389) (lf 900819985864507416) (lf 15944596496389) (lf 15944596496389)) (node (lf 137451705688242) (lf 105012487356424) (lf 137451705688242) (lf 137451705688242)) (node (lf 7449927719) (lf 1099005860212703327) (lf 7449927719) (lf 7449927719)) (node (lf 3326211) (lf 120952453562410) (lf 3326211) (lf 3326211))) (node (node (lf 51131384569877) (lf 900805693018800156) (lf 51131384569877) (lf 51131384569877)) (node (lf 4899528713) (lf 127556167467020) (lf 4899528713) (lf 4899528713)) (node (lf 16040943823) (lf 8117459179931387346952) (lf 16040943823) (lf 16040943823)) (node (lf 3408193) (lf 118759604715576) (lf 3408193) (lf 3408193))) (node (node (lf 126456052375686) (lf 12080283700) (lf 126456052375686) (lf 126456052375686)) (node (lf 63227757748243) (lf 12818284586) (lf 63227757748243) (lf 63227757748243)) (node (lf 8121147479) (lf 1098979471933243404) (lf 8121147479) (lf 8121147479)) (lf 3277173))))))
set_option maxRecDepth 524288 in
private def p29013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a4247fca1505aa23fa886c66309421a5a50ac91505862852209c347082538ee20f842b1c75442e0aa81848e6f1e2439b510982ba19741fb8464a20f199417f51058972114a881c50b0a7d44066b88d1902f634b287fce9d084e3f8287ec57b0af21372404c80b101143e616d82c505ae23f2697d0f91a5e05fc0c08d069a5f34bc0bd8d1aa1f7142c29d50f99a4e34440be8d72a1ef0ef41e58e1a9fb33a9c2108fd8a1eb00b408790e5a14a0d42209c5c70825287650e90e4a1e705840c650f18dc21a5276bce3f08423b5a877cbd10842334a7d1ce8108423e8a209c0f3082543b61cc83d506f143ae49f8063119d43a626a801903fd0c061958300a1cf00c4024806e8e9b1dec3a64a1d85aa0b0c50e50e592120af448f50e381d21052870c013003201ba86fd0d121a94376017811b21b7005c03750d98972115a86bc263003e05ac18150d5809207fa869c4b70972103a868c5130a1e1b42126c1df0499433e1a380e9082543362108f9ca197199418050c98a96077481e504b8dc2412a1a0c6e30681431e1a3841291ff23fc15e8914a18b00ac6e750258a1607ea3a7d0250e9d430e050822286070cac18150c18656199418150bf82c6064247bc8f71f7142f62c2858109b93ee60ee807d043138b61cc83db06f138661c1837f1f7127464e88e19077a38b270cc3bb13a138561c184e506a1279e1eb83b893a338641e38e1491ef407438042b5856a23dc4f389c905b227424f3c2bf058e279a47bc2b511ee239c16088e8a17700cc08c50b98d7e1ad432950b78daa1a3285ac02b215d42ce19585b90b7a0bfa858c1dd010a0862857c4e906a542b61e584e90a96077403e802b04321d1c1a947938f9e1e4a855c4f10be11c763e7871ca153168c2ce86d0a14f0f240be903b1ed642963ca871f8ef61c7a851c3c70792347a338c4d109a619c22f9c5150be5428636286c10d7e07d415881bb0459427e3718698a13b205c40c87f0a1371b5c19b50998516421a84bc4e70d06159284ac7590e2d424e83b86df0da142461a184bb09720de2847c6330c8a1b42846c22d010e02ec1da508b810a085a3acc8110eb1422614390878066079a842c0f3082d0a4e1928292a107009c1a7508180aa089c0fe507f82ca05841d9507d8972402400f815f038541ee410874e8e5f206439750798b3240943d550778cc2197c26e507586520d02839c4ed0c7e14ea838c19f018d41ae33184a10d31419e2b88598a0af15c40f58222a0a7128434d504d8cba057417b504b8af21b42822c4b7065619bc36850438b8e03cc12f41958b6e137430585f48327064c0d48194a07b131c83385649ed709c421587e381b2044237ac2d50586285a377c50300860d822aed04d207a35841c180270dde3dac26f8f7f077a0d3c3c786f50fc6152428c84f10ca23e04821855d207f149c55f46558cca1b42328c6550d6e19427bdc17302311e5e3dc88210e411bbe2788f811ef640f46b08383207e1e2c3778797099e132c82b503f89be133c2658351084a107c82983b69ef740f46b084f11f02137c00d8df700460e0c822903f06a241ac8258f7aa08b3dfc3c786f50fc63bcc2788f8120b2152c822506f8d020f342b2506da0421e2a822c4df208941ae1e48df6a097133c266841f209541a626390678fc220443e950658a921582831c54b0ac140f681e90618062411e067806ea07b40f47798f7f00963d8c1be84f11f02137c2a58df70796411a82fc34f0aca41763c7905b900a1f8a824c6830bbd1d1e8248746a0b30f2c6fb5057876a0f3c1ea8f6309f2415601e835ea0a73dec2348f708df31be43ff85dea0a3186409c82aca09f033c039504d89de3df2825cf7108d210523d1c7a3209320443c55047869e1e3c37a87e3208b1594821c6831eb1410600a800f00e540fe1a7903d805637da81dc4eb005a10ac1a950398846036c088444b8c3204e422550378d1a032440b88190e191c6e3f6871aa06b1e8c4088700a06718ac31b86d0872f04b42ff814f0c4e048e39487d1101904761cb807680f3048c008811c80ef01e40068076a0630e4429c86318c62190c368502f8a1640b614f856780a207fa2b1c567097e158a815c0e502310f062a483c10ac940a633682fe800b0014001902881cb039407181c28d3b12ec2c383e08d371a6c35a869ca00b0a1480250298b5e09323cfc7cf0f3d403e8078746a04f1acc2cc881f204b20843f7502390221e8a810c6ef0f2d407e073811ea03b20443a3501b800a00042a582168f6f1be43db47df89f20d7a378c6f10fbd4066074811aa02f006c08d475d8df21d723ccc6f10f3140561c3853ca0271594808c7a3201f20443f0500d8daa16623d3c5a50a791bf637e87a68e9320143a4500b81d20482388c7f70e2140260998137003d401e09a8131003d17e63318165090117ce02a81fe86731dac4108814859b0c8419c42bb81ce097a15cc5f9099a17ca15ac2b505720b4c15d88fc85730ad450e82b9123d0ad616682b505962422802c0e7200716f412f5001835606cc0c84f6d87920efc7b64fff82c205941db4f6f877e0f2c7b74ffd8d7a1aec0c4818b03853fee0d681b503213fe621284191ef1381e7038e0b07923eba703c3cb078e381a7fbc37d070635f27fac6bd0d76013402881c29fc73fd471383c91fc53fd61e583c71c45) (ReplayFast.packedGroup 6 0x432a8e9c17f030236da89cc5272271474609c844ea39f057c0c64fcb93a20efc1e58fca81db03c407681c29f933f241df8e26a39b0e542a04a23825604b451151cb839e0c4c36b82cb066d472619581630385471e0b18302852704bc14950cb8ed60be23aec1632195150e0e486d501221d722a0c5410992150a8bec57101421cb4399907b0e221fd48be507183921c4c39a9070a38b01940a751c3833a0be28e0c6590d1d46e68dc8184a09b00bc0384243848641328dfc0e704b546f609c844c8527181c14951bb825e181c8455137a26e03228dcc7350ee120760aa865b103a061a8dbc73b03091bee01d84fb0df51cde39b868ca36b1c743a551b3812e46c63848794a35f1b5c8d6d169067546ae7d5842b1cf146a684d806ea34f1c943c0833aa34b132c26b85f4a34713b42fa41838206060a8d0c1cd00c60322837c2cd030e1cd43c2475d8ab641ba094c4ef0a7d049e0948127049a1d7437b517982aa45e28cfc15f02c2007a8bcc30f22f14676095814ea33705940c847ad8f821eb28ccc52900ce412a8cbc14f22da03228cac1632181464e35b86bf0d3146462b2918f8e121fa28c6c0e9023d462e30886d0a3130e748c3c57507a117062e086d0844315d411051858056026a8c1c66d060541be050857120dd46060aa8307030d455618a9154a2ff1b1c116517da0ce201410380c8a2f705548bcc65b05f145de36b9175859a1a3c8b9c7ff0efd45c63d787dca2df0194064516d8e4a1c3a8b0c19f22c11c2e83d870aa2d719741ce8466a2d344f40a75167a00e0aba8b2c0ab07a5458e3378484a2c30b348a480c6a2bf450c2cb473b8e5e1cea40ec68f0e6f1cdc40e515d82ba119a8adc04903f9456628581fca2af04b40a751558dae0b328a9c56f07a1454628a83768d43055c249865908cd166e08181848b2b166c3508594a29f072c8a6c6dd0599452e34786a90b2d45263898784a28f00c40f351458fea16628a1c7870ff54506376878aa27f00c4853513d8e521e1289dc3f708c944e62b78598a26f1eac3855135819e01da899c5750445412e064904b0b3144263db8790a1f3196423250ed8f261cfa861c74d0e8142d601990a789de079a84dc045008e070a37dc6fb0e7d42360d080c8a0e341c40c3508b834e1f72837c0c70b2e412e38a87fa9ed700540374e1589d6447250ec3650899279e05180c8905703cc2e382609053003400b8120904f1a34273868e84570cbc1154825868a43b2411c34513cd20861a2908c9033139c837481789624422409c3cb216920460138e14901719848254805864e430a17fc32f05fd1fde87c8a1c8fa30c8484d47cf805a429a3e2c54f21151e260168f6a86770c8419d4221864e088210ac1dd042908660ee8218842f077410b4295864a0a52111c32704450a5e192829685230c94148421383ba084a127c1df049d092e0ef824a866f0c8419b433586420cd2199c3210665119e258846687a312d41e847398f121ce23c3c7890f0d1dce3c487728eaf1e243ab472b8f121caa38ac7890e29069e3e881a68e6b1f4439a47af8fa21eba3bdc7d10f891c4e3e887128e531f44394400b8ef6002a3bcc77b0ef11c263bd87088ec31dec3b046fb8f9e1bea383c7cf0e0d1fd63fb87f48ec7202c3b147ff9032205a3e0c8190f811db640c876c8fb320843ec46ff90421bfa3dfc8210f7d1ee641087b88f5720843d5476b90421daa3b2c8210ec91fb63f687fe8f9b1fb43e647cb900a1f2a3d2c8050f491c0e40287028aef204c2bb47d390221f4a376c8110dd91ec640887b08d67209c359481f90561aca3f5c8230d651f7641486b28fb7209435947d9903e1aca2bbc7eb0aed131e3ec84c68faf1f5c26347d58faa131a3e9c7d3098d1d063ee84c68e7f1f6c26341a78e7e069a39ec73d034d1ce63a081a68dff1ce40d3400b8dfe002a37dc6fb00151bde37b800a8de71bcc00546ed8dda002a17bc32305ed0be619182f888cb12c42324433896610ca21ac4b3086910de259843687a712d41e951078656441a1a0c3290681432e19590caa1c70d1c87150b18a9e42c283fc34520fd42162e39084a09b0c8c8265029865640a22fcc4a10bf108b6197822c87c312ec1f0447d896e11f21dcc34507710ece1a283b287630d141d842ab865a0aaa157c32d055d0ac619682b0881f0d1c207513186560bfa17ec32b05f9105e1a3841688230d1c208437786860dda227c4b9089d113625c844c85530cb415442ad865a0ab21bcc34306f10dd61a1837486e30d0c1b8437386860dca1dac34507690ede1a283b6882b0d1c20a44478972111a224c4b90891121625b8484890312dc240447f896e11fa241c4b709053ffe1a28ffe816f0d0c05b50d3868e434a84cc4f12131112e25c844aa0a30cb48284119805e436c08c512f81b2093484a81108e4b202c392512d8be607fc2858398a1031454840473b8e76069a895c02d06a144a601680db224f4394088512589da14ec26985f08e8b202c3a247bb8fa21eea3b3c80b0ecd448e0b1818ca24307e40fd800d223f13240f3511d8bba446e1a891198f26200288bc0d921e93b5e0bd8dcc9c7738ec76b5115831a059425151138e3a2002888c5130a161932887c04900aa0e62115c6d10456070a05bc0550a2a0de2059c0b70166007a748c4d5003207f250ac41f0856)) (q (ReplayFast.packedGroup 6 0x93c3c4830f0bbd2bfe9038afe99a3072c8374cc790121cc265cd21b0fb932ce1de85490ac93286004824e992f19042fa4c818f0e203a3a0c24f0ec21d02630c24f0eb21dd23bbc79f0eed3166311880f0f0e0cea01fc1db010200fc0054c478996135c2f74c43872601da5bcc30f14752db63768716968747d46218b85185a313c6238b9116861af4362869504ca2db406d85ad085600b40d781b716c206345e787fd10021ec438e8407207211740bf84a916f131461028200989705146254c2d86560cb46164c4f86560cb414091be98970e0c87a4c4789d6310e195832d171630b62de828304b930ae26984cd0a7d30761a9905d0ac12fde2a58565061e42c25e7c4230b5a41225dec23b0a792ece20f85dc975b012c0384ba3865e0ca411f4b998a9620625cac45f074d0f0604d849307812c362a58c1092af48343a58707241d2556196832905d51f7e0bd920e8f4316ec86342478d020f02100c9572432255c64b8247247647c4100832d065e07e40fd9121244e00d400a80170992134426984f30f422c4458687d5211248e45828b3d005a2e523d0c32f065a07ec26881f9002a13cc2698017006a489c8908c97048e48ec8f882010faa009c5cc87df172a255426285b5175a312c5fd8c51188e0bc45d187a10e9a3ee45ad4bad865e0cb40fd81f909e6134c00b8035040248e46508c17190233441788ba30f421d347dc8b8a97470d845cec42d218d25560ef832f065a07ec26881f9002a448413284f3006a08045ce83510f1640843ac87d3174648e45e78c17190203644aa4ba398962fec1af854f079e0ed46274b9d83be0cbc19681fb03f213cc2698017006a08045d18c4b17f62e74213842118b23144863841508d210b462783610a9e1e7c39f4ba383be0cbc19681fb03f213cc269801724722f3c60b8c81084e10841788cf319a22fdc20a846919712e563ef81df04ca0cb419485af183a0bac30d911d0856109420f8ba3177a2ecc20a8469175a2e541788bf6983b172c14647df83be0994143909918962fec6308c470b5e0bc45fb8c4f076a0edc1e787df0f4240843b0878b049e0d44070842518a211a462c4bf78a9e430c8584b99804e08048f882470faa0cbc19681fb09a207e400a84f309a6132400b8035244e325c91d8c27183a2fdc844923903ba2e64621842b06a21e2c810835f06c20f3c21683b51856153c04287d30dda0ffc6164c97848e48ec8f88201244e325c1048b0c992f1f541048b0b15fe00ac59b8b170796483458ec747069d1f561be83831639091e67b923b182207741008c9723e22cc41bf803d004e0cb4197854b03f207ec913801509a213cc61c824719660ed41db83cf06be40843cc878b0faa0d3c2da83c7198e11a4674523b89ca13a467b5239865a0cbc144912091f7243415e88faa46f038437652358246052a919c7ed0bb948c60b984aca45f11a420751178856445a916c02b069e46c4907522b801a48a600b811ea44f0cac196832f03f2005c1318a0f89a607ea124c07d012d091e2a581df06560cb41de8085069e1e2c3e986ed0492091c50752258a961f4a911c32d06521fda910c54f0749487e13282e4a43b13441da521b896a02ac0d34c2da18e30b2100c32d065e145402a8200a4330cb41979024a42f14dc32552158bd6116a908c4f906b52fce21c804b06ed2fbe03f809a97bf10e422a4bdb860e0c545274bd788d212925e9c5bb0bdd2e46195832d169303cc2e38262938f11a4255481f8fde16623abc757103d257608791130bb9255e9088b911692271c362832b0d7a06bc0db8bef17be06345e9817b12ba255c5ed828904fa2fcc34a8bd70d060bc44b6495d97be2fbc4e386c506561af4194895f05e22f5c1418bf30d2a1a0c4bd4957857a2f7c4e386c506561af4196895705e20c245eb895d24270a0c34a5211938e1b1419586bd065a0ca4145828705022fcc5ed8bd717be2fbc34a8bd30d060bc450982bd1485287e50f82c31241277618389dca41f01f404d520d85e248162a58fb892ab0bc41274949929625241848954a4030e0427c91ff807a0d828fec439219d47ee21c838b0a120dda5f6c5b501c210124e3d1ff06560cb48fa8bd717da47f44e38bdf05e22f4a5f6d1f517ae48348ff832d06522fcc5f68b91240a00b42159201139216bc126875f0eb21c743fe810f0bba0b648fd5201a3ea09c45eb4bed97e60cac1968329237e00cc5f68bd703ce09ac2778bdb24020b9a906c4e917dd47fe196832905ca47fa905c5af0bb94816195832d01a6036412d8bd6a3ff47fc194920517b5482615e89e2a40f0cbc19480cf0b4a08fa902c2bd058623a2901c32d06520b925f6cbf3065a0ca401981e709de2fb49008a0905ce18845ed52018d7a0cb4365832905ca19328ffd1f517ae0cb419491fd17e609ac8fd51fda3ea2f5c196832921322e4413491fb85ca2f6a8fcc03123ef13c40f351f586560cb412e825b099a47ce00881e6a3e30cb4197804903f147be2b885968b8317142e0468f8cb61a3a8f6c0910392061a8f5c0ab230d47a60b7866f090102b605680af003d45268a4833aa3cf05548f2c65b05ed478e30b82b0a3c3181c0978294a3bf04b42ff8434903b0c3c40e51dd81da007a8edd007003e094c15651d98ade165a8ebc2c7025647563008294a197201c0aa830f0cb6) (ReplayFast.packedGroup 6 0x1f4c7dc85b50b5a0bbc6208afd1a092e0e1bd9289193e0e0459d8ced19c10d661ac837d17552bd63ca870904912ade7bd920e8fbb038412747bb86a646c404d461f896e187a26fcb830f1910ce0b984a48787033c01790db023d091e1c190828083091c054843309c249bc1e59099008232a45ca84de8083010412384330a9201fc93783cb005602a427084b70786187e3ca878f0e12416c04d85650c3b05cc49d44dfa13232ec6348c070b5a1a0c86444338056187c59d861d196e10cc03f84df0f161e5438480330f7604840b983bf01351eee06980e70dda077c62044df886649bc019909903ce137c1e1461f805e10cc914927088670a1c219461d897212ec01e803b0a9b327c05b8bf088670a2c35d86c9086511860de86bb03621b241409075055a1fda219c64d21b233821e1c0a908660f0c654841f19750f0e35d84b90d920efc1e1834f1996192a219c4bb251e0d44219837b019e0fb21e1c3bf069e1cfc1e1443399522c8465d841f10210f0e6568ce71982107c947439fa3620d3a123c24700810d6625c84bb06f60e0c1b9804b160d091e0d881b9031a12dc252404181520d641238bb117a22f040208bd1178210941e1929480832e4c21284e300564a1c3c887ed0f16408457a84b9095e12dc22f8461176a0d1c8428b9b03be16bc55b861d0c3e1f4c2a6839f0fba1eec5f28433086a0df4020835e97cb12e425d8ac8972712e425d84fb09f22e4c05b8baa956f16bc2ec8685174d0ff625c84548783339c3108c56848f0ff41ac80a9048e49bc272802b07922adc1e08ca9197610642d683530f162e543e981dd180d2e5625c84bb09f613e45f280b719110f061e4802b01521394937807f172a334c5f5842510221e2c3ca878f20461c2482d83a70782333a5cac3c9005610645ca87a306a52fae9378b27166b0e4c89a4ab7a4de2adc6548549199d2ade61d83fc954f12e425d9278848f0d641fe80a909ca00ac55392870f1e416c6738cad048e3382557c4b909762fa405b8c90954f10946734869897212ec5fa80b719492196073826087fb0d641fe473f89720dec22c43fd805632c403f8cf5015233c41e28cd724de331427184b9096e33b4597841f0706420c5568aaf10ca0ff43c546fd897212ec27d84f90a3b2fac05b8c9486b302a462e8cdb06b10ff61fe86ed07f2325401e8cd719da2cba1fcc035097212ec05b837317d60e2401d8b2e86b30efc01580a909ca499c662807f097212dc25d83f9155a2abc553886506a60fec1fe839f0f161bb43e9803506b22cd21fcc3bf005602a49338cc500fe12e467883f907ee2ae21fcc54909ca12e425b8869156e0e9c1fc90230dfa1e2c3f0873f069e14742b04cdb98ba33ec1e184b719b62aea67dc3c3156133b625c839308a9336e1e1807f24ce12e422f848d09ca00ac04d8cc10e121e541a78ccb86f6115262ed267195232c461dc3c908322ac25e3c687174d2e0e378852c966b13cc8488c9495fb16f4073828504c10f0603f83c08fb7483c8d890ae8ee720243ed40a999b62bf405487730972115c3208c5d17062f1c0a2839316692e0e84c877295fb12e422a8cda8ee749dc3b9492f8b5a4a0c81c47c7817e01ba37bc7b70ded1f0e25c84b70822434c00b84d321211dce680892f0ee600ac5c147738ee6186c86c8cda8ee734043b985ad09d60d4c3c887ed0bb21f0c339892d19d91f0e3408cfa8ee74a5468084eb06a61e443f6878b0eb21e540548afd097212bc25b8ccb068e421461d928d007f16bc38f84eb04e21e2406c85df0bba071c0ab925d049e09342498465061e04ac3e187c70ece1dcc39c91d7007e45ea94ac4b7155d0e5e16d8396a527012c848492f8856107c4978bc6a5231b0c35d84b70d2a128a37cc6f90f214a3e1df8352a51b49bc5e3523da47a1e5293fc5bd04c124ee33984a6925f49bc665492d896e128a054c93b125a1b0c35d84b7094649dc497892b07ee332c86985bb0d29029605280a90dd924ee9468ced096e49fc49d528da5022502945c4b9096e2da2944c4b9096e12ec1b8837309a200541dc528787920d4a942c10f2507444c2ef52818d861aec34c527f891624da93ec5bd0bed08860558220a4f70abc12e5279871a4582496c4b9125a49de5c183cb19f545168a2833aa4eb1b7419a5145a28a1e0a939c04924e300bc823526f897212dc932526d81ce42ea935c61b21b149a62158421171e2dc4933c5bb21a549960748410a4c74474930c61b08ad33ce2d780d906a21e2c3ca87910eb21c7c6794b69868e42125a6cb69016e2d328b0c04b06e541be24d809103921b5418a916120dd497e337816f0605243618a830f1219001627587fd10021d643c9800506a145d636b865922e930762748c1ca4bb16cc32d824ea2a301548a8525b8dca194a32ac6e10ca9425684a824ea4b3192429f52578a1649125cac07f07862e5292ac50906e9494e331847ca4a301fc1e28096a49f128c0b284aca49b128c256924b82ca1212924c5a70da2491e22d860d08a90e9603f85490749415627c838120a92f3e13c8bcf02f6200438e9038a48b0a640ff52438cca1a521d2c3c50749490614c825ea47f156c54b523d8e3e043a91dc3cb069d48e62f68694a3a318648e851bf802a0ed2809c07f0a920f1480983a4a18705ac17e504988d2438a679c7ed19d3))) (q (q (ReplayFast.packedGroup 6 0x19e690489ca8bb310145fa8be921b219041678bdc898712f40a0837d0a32130c27283510bb21e2a202c4bd02820df428c84c309ca0d443c887ed0a462f9c5f485ad080a09e45f045d980be2f5433f8bf08a47148c1bd84b9096e0d1c8428bd9097a2fa428c84e50986499c8698bf50b5209c49314523897a2fa40a0851909ca130c1be84b9096e0d1c8428bd908a6499c869861b17ea16a4138911c89ef12e425b80db01b22f9c5b48bd8898700b42a644bd8a3212f407b84b9096e130c21590ef17ea339c20890d30022005c26984cd154e079a261c42b169a339a25ec4210282499c213837d198a30249348ccf0a9619e221bc4f10512325a0adc695094d05062728140828709e40a141418a3215342918aaf02b62f1c1c185190a9a009435d84b90d92115c30d843710d219340a0826504fa44742d78818828312f488e884b028112f613c8ab6895f0a240f3443782b62f1c3208b08880b49ac2ee415b82b62f8c1fec0cf21cd056e1c4873e828312e425b85ad0b5e0ff48428818827f1084947410b851247e202fc51909e613ec27c805f178e4a4c2a684fb09f2017c5e3813f04ca13cc8a391f9099a21a413b8271125a20645f180fb8532097c00b924480bf14642a684f909f62e4c4348383004e04fc25e84c1096e10ac13883510f161e543c887b10e3e1fb440c928b07fa017c06d810b080e05cc29085d90ce6124c25486fc80bf13ec27c8b9310d204fc138881925160ff41c18027097a10ac1a8878b0f62130407d8407028213e427d8b9310d204fc13c842b01f62ec457b813d095e13dc2608383004e12f41a8878b0f6209c440c928b07fa101421b87bd0e72130c0ad805f0dd9206625c84bb10312ec61c18027097a0d443c584c3006e1bb40408c02972713e427d8aaf0fae13e427d8b09841224b2553c1ff05be115a0a1c17f0d0a24ba09fc4f909f6050c09f8523885610845538868827f04fc27c84fb155e148c434864121b22aba291c143005a148a57cc02d06a21e2c3ac80d9049a475c87a4af7897212ec57c80b715ed148e25e84c10a46148488e4aa7a4ce0ff209fc4f909f604fc5574819985202dc5ec413f89f613e449684bd16124a2c09f8bc702860ff406d842118950ff625c84bb17ce02dc64641438a32153209fcb09251613ec27c892d097a130435d84b90d9214645538c8d17622e4c40c8421027e21a4326862108b20dec88e413f961213e45d88b9309f624b494584f9154e3234210881901b62be427b84bd0982130c25783fd06f60d4487a878b0f2a050c09f87b10e3e101c2028111086e055c3de8739014a0a0c25d89f897d713c41419146903313ec27c85190a9a00a440c4b0989f613e44968bb117262c245f181bd0d920ab427990d509f613e44968209178d2c2627d84bd09e612e425b84bb016e0dc48488aa717b22c241bd801701b2051487a842108222f9a5e3c4b909762c7c05b8b08976314645cac0f70a992d3635d84b90d92193422b4ab798ce12e425d80b717c124b625c84bb189a02dc5ee4819897212ec5a647d78c82436239fc4b9097645822a6c54d00822d1c9488b830d761b2484c864d21b22dda33fc1dd09c248922a6c6c30d761a64020854d16fa2e243438b648c3f1a0c63a454d8a9a010401986c303720c0c5a98b6514ae0bc45ac85fb81ce0a0413084cd03cd15360208b468a3703842da874086b3060404d404181521534020851b172e138401583cb06b2187c1a7451b815215340208b9717820f342a584e100560d645e3905e808302a42a680410bf6146a33cc4e100560f2c82f8673125917ee93785fb0cfe302433c8cc08cff16b484c8ce70cf2306a2fdc67f181a49ac2fd467fa4de13840ee854b0cf2330484c8ce7083e204c3c587d309f613e45574679879600ac270861f069e33b41bd837d07064a2458f461f8a9601f41e5802b0c3d17ee270867f24de302420f88130f221fb42ec86831805146e05484e10a3617ec607926f1812106440987910fda19fc2d686788cff426460d46798d0217622fdc0a924de17ec39f854b09c200ac1e586790cfe16a43eb8cd3083216d48568c4505de039c14082608faf13c414592810bed1cfe05484fb09f24264434467f879600ac2a581dd0fae1f4c81e87030f16483c24c88128cf3077401980a9096e12ec37e8cf509e20a2c94085f70b52135c3eb83b90e06006c55b45fb8a9607742708be50dfa331420f85ad21da204a28dc0a90c362ec42fd861b09c20e6c01583cb0e7e0d3c3ca878f0e12416c28d8c0f183618845fe8287096e12ec40c8545077201ec00d809b02e642ea2fdc28b25020ae228dc3cb00562fac5ca854b00fa0f2c01584e1095e12dc25d905f0a360d3c33f86790bf61e2c3ca878f203a1c2482d9205042e483c12485610646124c050858d159645c48c34b958c3633d439f828b17292fae1e5802b24de186c5f28cc50e7e16b428d4bb19762303466b8be5884a2e6482e8812976302a46068ce700560f2c1458b9506f60df49448c90972b152c30d84e120be146c33985a921552e0e27890888a37152c0ee84e1069e1e2c3c787d320b6146c2b0454d81522f342a684e3176115360548041179a49bc6678c151706153425b84bb076215140158b950f160d4420f8bb1a13234125cac1dd1729153625c84bb09f613e42a64b95a03a) (ReplayFast.packedGroup 6 0x4a8608a818ca2f71b04363917aa53f3d8c1be8f7ca53b0944861529b9f0e0f2c6fd43378dba0cda4b0c30912c14a662868378a52f1b6c53f5187a30e477a65bc6db196d02be0578056a52b008c0128db6a51f3e9c1c18d70950f13249474a3f84da3c924bbca8712ee0c3c51f4f1b9ec239941388f1aa527179c878469fa3ae1a7a4b6c30506220c4c4b647d1a4d61f42948c91b038e25d2716ce2d0a1a0e62947c4cb0b114a3685990aaa513126c2498abaa3bb1b3c36686c700ae113c1a391dca473135491c528786220c4c4d152818aa20ed27dfc37f1f7d49e6006800f017949de46e810711e949c60d982aca37b04e48de82b08bab0e0c68c433986721a3a169c2d30ba949ae3d78784a4d3141429e520989a6135c2c44bdd896a2f7432e9208833b040c0e7831509321f443c087850e4a1cd40ce462382561804311526382aa2f8a3cbc79723bd497615682ab026a07f292ac385089d48e626c8588a46b077c28d522982c648961288300833b06740a5521b8d821ae434a52098f821faa8dcc5050a753e6e5ea830f02aa46e23f1c5830fc530a66148f9a9d073a0c1bf8d2ca0b341647bf45d5820a175431151f185121a528f3d1bd23a1475e1a38343088d46f61a385c709b9462612a82aca30f1ee4403862682a3041429386d90baa054234fd009089918a674f83cb1b6d1896314869f0c4946060b28414a1931134864844697c32b0c2ea89f68f5b2f743d68be0a2f712140d9844e8baf175c5044623a46a188a8b8d16d029945ae3898770a2ab006c00b80bca23b04e415850df825e10d286cc2e10c9943561fb8434925b074c496412382560b1c0918098a19304cc20a44839d060df474e418f803605840c7447d890611f40b490c69c3344f448c4cb39c3232ca848c0e50275422e30082c70c4d421607781c28247048c0a74f6f9ede37f41de8df28a071a1c3418f8486c7140c1b1505f877a42ba82bc16f02ce10527fbc139055d01c600b80709f8336941bf8fc09f773f341df8e309ef7072c18a87d09da33f9c1e58e249b0b1f043bf4d019b3a0dfc7dd4cfb8c92150266dc101028d065e36086b924710546314880d0e5205360a88197029906760ce8184923b0b6c48e4cd790560ac2667c05503f9332e32082ec996f0cdc640862699673fdc6cd4cad9b0a0df46d34ca980a611041bb4c9f95aa3aaa64bc455082a113a646c00f002a01d2644c6010256422a634c3bd210531761e283d0989b40743e24c4b8c423faa04ec64108b502663008626800302740008098871f0e3c025925498770e5403b47738ee6189a614c3bf1c152db65b68110982b3f3c1df8e34981b074c0c64c0980960dd2603c5af01b2093a5fec0d9098524be211892e90471544411441d89d2417a0a1c41d02850d6603e8358827f00b409f4bcf89ce2f3a5fad1f121bd20861978820955f03bc5574bf180564a3a25ec4e509791956195865497d300ac9434be789d232ca5f1c32724352f86055918897bb05748b54bd9864e415a5eac30f23cd2f1e0e591548f8b07743e245f9896e17e2123c4e5048d085e03e854b042d2ec623483b6972700bc08f4b718c3246f25afc5050a0e1b425a9c5bd04fe17d21b9c05306e52c262a883b895ef14341ba4ad9809e070a0c7c11f031d2b56212842b1d452ade1c1837f1da12abe0dc81b7154f1704130492d897602c40e14919839e052a41ec83d09b9233e0e581d1039e21f23dac7cb0f6921a643488cf13c6040448c48cf820e040c474486991aa252c08289729097270c05088ce90330c1418389528fc715fc26e43d3814615bc1e946fd811211c41db46f18dbe192a2f8c1d520e917660e591808a5b0b0415f893e898716bc12644bd86fa44aa1fdc5190a9a14b41fd84bd09ca130c0a0837d0bb230d406c90f504ca47e22eccbeb07f514b61fd84bd098605041be84e5005a0d443c686f10bb2017c29682db0216315a2ecc58b07f612ec06783ee87f712f40a0837d09ca00b41a887950e121c7c3c585d924ce130c5958cc1028a315c25e83fb095e0a2400886fd0b7a49022ecc4c302820d5428c8399097a0df449244f78b7a17c2261c4c309ee17623ded0a5022113de104814106fa139428c854d097a00b406d83510f161e543ac871f0f7a1f8c8fc8beb04ca309427b8b588fc72c6c581827309ed1ef606d85b504d243d4161824c8bb31f5c2ec46fd8eb2017c37e8c2518fe300c2da867e8dfb036c01686fd0b6a09b4127811105e205ec5a946fd805a2d646208bf902f60f2c90745d9898605041be84e50d8606e428c8b5f008200a425e80db06a21e5438f84f1189205ec088826504da079c60f80110a4716f4181826089ef05ec08844c382820df4272926707f614645b88041005212f41a8878b203a13dc62992670512130c6178ccf18d6483460444f78a320104014814106fa139425e83510f2a1c7c1048b2723f22fac1328c6b185e05ec3f144af89e212ba261c6c3037216f414c8405860609721fdc5190a9a050425e84f709ca0df42028bf5098616a42ec90f504ca0fec30d84f10be90fee27b84e5097a05041be85d921ea130c2028bf50a462f9c5f484b9096e1bf456a83fb15b11bf60de86c90c822f7415782b7120517662918be7098616d45ec840517ea12f45f481bd0d92176486c864117ba0abc16182831395)) (q (ReplayFast.packedGroup 6 0x4d1e21c84691762135c20753458462333a99ec42519a92fce01583a30f460d3a1c6cb6f267a2d9c58084d316ea0e345f953438502407a619d29118654d068109211191d4cfe00b811a874712d425883a2a67b2dbc5a28b6723fa2dd299dc425221312c499d47b5883e0d448848401896212cc2d68400893b00c403a441b896212cc2d6841b093a1ed4200449d89621a0420d849ca67312c4259841f0b5a4ce4857533b8d02127299cd10908014cde810835c874312d425885490741484625a84b32421100e279853c874701fc1d1434d805a10841a6910902b312c425980db0805020e80e808304320564376424d8b6a093299ac68309ce157a233c0ab08cd0126018804900e54cce2f185e90fc54cbe196860f0da10e5e0e68063072d14ce36e930880ab0154997452f8a6614bc26e53318c1a193244fc8eb00c6227a997c51506e94cb6034806710fd2ace2e0825c8baf17442eb45bf8b8616fc36845d3956a27cc2e98ab2a6570f2412353298a1607fa45ec92300c622f2993c5b90b6e1b42992c4f10bed44ce08a81170165315e055913298ab315c62a81c2a6471ab431353218c16182426e531f867606843c0872523894c7637382e30be145260e89148a6373dc420f8f80a63314dc92d531783a2018c8a4d149019147160e691c4a62314c498853158cc6197c35f84510de217a4864836920ed4c4e1d583e0a62314d483b530f8d5a1662986c60d08994c2e27587890b5e4a0a3edc3cb0fb54c262b880a123314c1e28886d0a55702ac9834fbd9f7a367a7b4d2ab1ed145fe8bf82b094770c341898a3a859b074416653078ae2165c3a78222a57f1b6495f44678aea47ac23382228eaf12d419385750eae088a982c5bb081d4c0e2698538a60306b40da8c0d2542045c05652ff8aa60ec266bc13916e2112c6678cd6a2bf14cc297907688cf1ebc3aa433587f602a2089c6dd22be0cd2086c113000604321e8c39d0ade1b542ad848f0cb216443fc877b0f5e119c0cf83d0a56b493c60684aca52f0b5415e890493470c244d14bcf80522f3a8f3c1cd23cd4a4e36c9296a4db0a0493651898cbe4a4a8b2c61323113fde2ba91649c5b18647fb4ccf8a2a333a3a0c1df0e81049e095812694db4ad47164a17a5fe285c53652ff857a0b5c5134a17858a285a97ec13908a92bde1ed8af692730b5416b8938a5f34bf497c8a6ca5fb0b5c16d8916a5f741741a54af595ea0d3a97cc2d51265083610687450f014bde2a883b0a37b46f422552f186ca2dc294ad0e30942406291cc14f227b44f4199521386a612743e5c7cb0f1d446e2488ad6838b033c0e24fdd9fba108475545e189d600b4215911b0bc107162cf81c4a3e30b5c49f51dd8a4e4a6a535c307148d071611b86c10d7207140cb869524d217ac90a91f123ba1b0435c8695046229aa8eec6c724260aac3fb92c894d74b3497a805125e1071636086b90d2a17ac11b81c523e229ac3fb921305164a52535c1970d821ae434a85eb23724ad497892f7026a38b20e2c1970d821ae434a85eb2372172c11b8457038a0e14118923923e24bdc3fb92f503c20a2c8ee8a6b25e74a6c54092c78a4e29fa8eec1d3181a43cc0da92c6838b1b0435c86950bd6115c2e582370ad20f941c2823123e24bdc3fb92f503c20a2c97981c51f96303487980cd03664772979d2f3257a1b743be878320f61fd42cc8527138628c456780ab17b14bde09c92f0a5eb143c0fd52f395da14b451752f18d8e0a0c15652ef94360b0c48d52959ac237dc7ac8f7f1e3e3bcc7359059252a4bb60bd8956a5a74b4c95e52eb88b632ca974c251220d4b9e28292e589de14f2770c5490a963bba684cd1d040a34226a0cee11b4a08146a04ee18412080c77052e389de46e2909c6c10d72484a8f8c6c10d7247c2970c0230796107296fc3cb23214b766ac8ebf9d7e081c7ae45898a1a0f6c2c452dba5a6453296cc3831a1d4b5e034814ea5ab344c1be8d1c9f870e0c1bf8fc295c314ac2948ae0a5a7450c95d5221810a4882968c1d7068139a6739841f1cd14b3e20f8e14a59b143c0fe4f79804e38526cbc42b08423de2695cd971a56107c69a4d97885610846cb52cb8b5a177a964cec31efa081c6b052c7a0124772962c02d08563852956c5ad0bb54a462e392aca323152c03e9191012d146e0ee82f10a353f2e7e59290a5871b0435c8698a4730f9491c4a6b94da299c4b8891714d6285c36c86238206071c163862291631b6c458833aa58303b420852bf8a4a1662749c41f1d254af636e833a8523180414852b9a572115a95dc6dd0b2d4ae68bd84a49c1f0dfc70752b78bd6193262cc5eb0c9d14b636d861b0c0214b462c52b586860e627e5c1cf0396237252dc65902ae124c23249a58d821ae434a81970bce42f24b5c9a506120c544b549a5934a0c1c52d48bb911e22ea640c55107ae0ec24e8c9d107923f2a458cc810c49224641591d08b3712642cd488f911e224418788b0a2f3156c3474339867245e2959c365089d25ee185830d12f54ac605180a113794abe18b8a5697bb12245ee488f86120c5444751e7839e071c448457f8afe0d948f352ad81e61052955c37f1ad149c6128927106010d8e0218362a5534aa4189831511194aa644b831111553ef61bf8fbca54f00ac2a5841ca54b06ac15752a384aa17223eec5af0fb9) (ReplayFast.packedGroup 6 0xd146c483bd1b39118e1a183990b4a118c43b473da54a41d2231c3430732146423182370462215c42386dd20ce1fec3c3883f0d4b073c16a92bc88c70d141a3883327aa4f5c35186a50daa4eec43d8847014220fc8d08063279a1c446c88d890e7a054c231934b10e94f5e4198343073214649dd88470ae202842cc87f90e26468441f53d5839a20fa9e9c34727a3285475084211fa94f3e35f8694a6970d141a3934aa77708c49dd504b8db2028c2b7852720951cee15081fe830707244368853107e21bc25a80a3064605549e6873b03054f361a18347025604b49e5c84f23a221ca9e4c1a920e94f1e267801303cd4f1643c86d910ed4f0e0ea8340a7831c4c06443978db2149c1cb5253868a0d1c92953bf81222eda8ebc4510c1a475a9ddc23327754ef6187868ea7770fbc9dcc58706860d1405d83e09faf3f5c2108ea2a76f0d0c1a2857d07c13f467e8841f1fc9219e1a289d110cd1a7605d869ca76b09445e051118c1e0aac888925ca767170c20749dd862a25224b6c94912da27729d8c499130d4ebe16d82d712414eb6368847526fd0ce61878338a75739bc2108f74a75333dc1e58b7ea74f0c2434753a5894a27429d1c6df08aa194a8dec2e524fe0ac252cc3690c3246f24d1c6b50b9125de36f865292d325dc4d18969062a29624d1c30713454e862dd8414a73f1b1c35c8652a73b178c2f484dc9897312c7f34a43862e290a921c6e324854e6e74f842b1fd54e66278828b0bed46ce409802b23654e5e262824ea72b4e549cb8fe905123df29cbc42b1d394e561438f7ca72700b41a75391806201ba9c7c5af049d4e3610d8cce99430bc46508218a54f00b41e484270f7a0d3a872c683254d427636f86950d7e1bc22c9c689213a164a086d0e50219447630c911ca71711a4948538985120a0c828538581da11a49608cbd087a135c9c243ff807a408437683ff24014e1e2779088a70b1bf40e153838aa611bc1db538187aa01529bfc5bf08294df604383d907654dee23792fea6f3142c9bbc4ef0f4d46762d28540a29f142c3d3500f87aa0dd2671c5a507e533762dd8cbd88d21052636c42b1f6130c6183914e9817159480790b0976f05541878186912322448284b918996135c2fb495f857e46724a4c94912da25ec4af41f183e233725b9c42517d107c60f88ce316e630b46184b7396e600ac1e58c0b03e2338c5c88c6d02f642645db4b9192ae31b20f8cb7303e2107c65e8c6d0d062e4461884e90796302c108900f241907c60f88c0aa6e713bc13281e683e34dcc0f88cbca6eb135c20a537396e62e4461890ad05e231b20f8d373186216bc07081f110262dca0f8c54b09d208040ed878b203a1f4c5b9807d042e07c401586eca6e7152c274820103b6313c5c88b43176e32f4015807d1026036c2d6878b0dda40743e981f1042d462e25c918a92bb170413144458b5a036c4ae4199844a07f2065c44506f10316062819901954c3e36c87810f0620243fa930f0c4d1ce6192812b0e714dc60d9830099a31b5c0ab849319a144de051913707a54dbe1c283e0a6db199484f51798daa45e20ebc6e703ae41d29b5c4c909a617da9b4c6e70be14d5e3739356a6c7019c6cd51c3a3860a52385c1eb014215c4402870b01914d8616e8e2ca6bf16bc178824a8d9b1b0436686b916be41ca8d8c46b081d39a62108e709b2f365c7344be189a2135c130925c8baf0b3c16d8a088ba7174c2eb8be0a34f4a448e85091829a42160e791a6849b03841264cf5a122070a678d1b10001331627484e509d63fca658cf71084239aa48ec2d7123932564a182d5150931d616a8944986f1344265853a981f0cb409890851783183c1564b7d84a60aa2597d19f03191cfe014817b0135147674f84211fa50fe60e781d1110d08462a5856480871474054804326c61cfc597404387f214742a6802d0152017c272835104221e2c021833519ea4d7c607867f19e1010e25b84bb008601ec1d98cb1077e2df21fcc51d0a9a4d84210936b19e9084628e80a909ca1534016834f0f161e54384878f20b60842021c51d0a9a00b461b81db0dda0fe40218c948423407428e854d005a02a42728c0f16fa33c490282170422483c2b2830f18e91c660ee807d0dd9187e10383348a3b187c89f8b2f004e4d8c28e84ef181e2df467881dd00fa0f2c27490830f161bb461b90871781187e9b48cc5181e2df403e8cf1079613a4409854b0e321e3c5e0905b0516159430f8cf48e33331461b826518ea05ec08887190e06026a662d36119ea0a2c9338bc1084233129b5d26719894da60158b7c8e7f0dec1be873f19294d9e31e845aa6c310ac20f936117814d968d990828a3b12e425d803b007a14729b1c37b097212ec1c1837f01524d4464a5361a4de331261bc0db01b230da9afc5af0b5a30de61b928b19894d7606d8423080f16b42034f419e82398c20f8e589e8310ac2108f4082d305a407a48178916205a9adc60d088d161619785850da14d46284837082db05b49a8435ba0420d6a9acc10113fd4d5e17085f0a6a705bc8b1841326a54d560b793538cde0c0291fc42119991cde30684511439166e24c87370b352a6e54d923f15154d460b4801ea69f107c2128cbf08d233529a6c1bb089d4d2e3318484a2c705bc8b153498cce19ac26e47b589d61ed280bc00f202d)))) (q (q (q (ReplayFast.packedGroup 6 0x4af241dc1bb04590b3618482cc90730b5498b414d80c6053241bc6630d2d20d615582a90d6e2142419c1cd00c6051a418c5a50a7516062c0822c905f1b6c8a4475389b2194430782e48d671afc35b93c90601136e21c9150800b16bc00285dc89ab18b431c86d0899f109c2108f7288ff1b1c35c864a87ff182c28b43e98626262a1f3c54b06af009c20e4347891a12645754345861e27a21a1c1cb039222da11ec48508fe198c256418383060c4c18889968307280c18a8950825f116c5b840758dba451200cc37f06fa35d2009c01310be006403a8849107e073c9e692bd0f021c9496b40759f8e004c26d883f279a04ba00ec44f08a9004e00988570032212441f93cd10de073c00e883307ca21b495e87810f0a1c9448c80f702062114118884717c6054c606401d8026215c41f81cf279a006442492bd0f021c94031814e8027060c03a8849003a004c41f884d10de0b8c98e8237108a046c87088330206018c69242358dba42420f7c4eb06a104be4198849039a053c393871118d2032203ac265278d01ce0f58d368033006403a835710ee01cc11e885680e720cc1f38235109e211c0f588471092060c1a1834710da315c3a987250ece4784439860d089e20fc09281cf029d006600c807500e621544248c6910e620fc09781cd232d01ce1ab884e80330d5c427885f0026006405f807307fe01d40c184cf06860d1c1f486410c9232b40f78d7b03ce0a1c6898d6b1b062f3c69441ef80ea00641ab84d503fe0df469f81db03de36941a38d93083e16b41a28d8b09d615243e9878b17e234721f4c0750026006405f807309aa212426783431ab60df43d38d6480eb01d435983e910ed1ace41f8063106501d626d86b3047601d2359c4db27b601641ff81830c9200641ab84d503fe0d0c3598235156e01a441a81eb106d1ace034884089b720c4417883889b31b9490b435783060d5c267801305be079a1abc35710ed01d642088490032133c26a80130686218403a853d00d2219a1abc6b30476060c1ab85751d224ee48708343068e474443584d909b601a4417c067105d136e424834310e2356a26cc83910ba04b442c4357a1c20d0c1a391d11092136c26784d909aa04940dd93b710d6216441e882f107620e4033835690b3073c42c883180d2018c418485990920d0c6ad814f0e4e1c44438885913ce20c2438c37d0b4a3592435c1830a6e183c372864d0466060c30784cf09aa004c92e828303cd0d5e1ab8d5a90cf356c1be8d6490b70dfc1c18f648d67060c35988569093212441f4855a3ae060a429c6df256d1ace37393bb0d6521460d5907490934eec74882b303060b5442b86e7058641d40d58575109d1ace83a81ab1d2215d630782ae830721ac0c18345068e1acc2ba84a522c6214a2bac5750306465442945758aea21e426d84cf068a17bc42485d1091121263598183068a0d1c42a9163094520b67b68df88d670d144e845f9883e3e722bac57510e2060c4289195068e0d140c1885122c64e922bac18310a219cc1a3834522c6128c4334183830621ba191c3bd0796380a0c1c879064621ac26d85d1099e060c2f78345091343dc60a4323830621ea160c4b51971060e43c8183058208ec11b885703960c1c16b90e910ee149c65b42c185820d1c2fc884483070b041a385f9108a21ac1a382c10bf2494c243934b036a0bbc1a1834521c20ffc95c83e1106602440c142c190ea0c8c437886b091225b416083e710da1eb488542c190d621bc24488330aea0f8c42f8c6910f21b6c1a18347105a114c8e8884f0582019c8a4457590d621b43d68233108d0c8e2ba886b10ee212443693b9278a0c8c43c887509621974874886f108e346441986b30fd6122405087110fea1f042cb915d078a4f540634849879e0fba2bac85b10da21ac9dd8bdd0ade15d44244bdda78a21d4191887921d22f74437485b87ca116c42d4d7f9afe0df46d051ad89ca12f427c90eca21708d442346e98dd217c2874c343068e17fc30093ca98d3028c0508c689f930c3c8854fc7846e215a761c6b520e932e62ba8cb8847b08f44194cd1862a3342058c0b107c1384e36b91489afb1b742cc4d198ade15c4634c86d2772211a385c1cd00c61c2a5d9c60f0c9d1d860dc86d0849b13ac2d7824d0ec2200c5d94c4d8c1e0aaa5dec16305f927767c6837d1f4d102625984b1081125b611c885690c727744b647878f0e3f221f8c58b079e0fc23c3c3bd0f0d20b6416885b819e0ffa416d0e107fd1e1e1e58e1288c715241de856087ff118c26784d506860ffc3d38cb2885f094415582a90d7e4dc21ffd3c708c6133c26a83ff21d210bc3d387871db6080c63447878412081c42d8ec2885f118c4168d3b1b36081442d8d6087ff0ffc217882d1b3613941028d3b1d22086c68c8d9d0f0e35240158b1d042d20b623184cf09aa1e9a217c3431afa118c1a391d110ba364421793c71ac20b7416f88571072218c0e786db23590ffe23193c7004e20b41a18347177a3134634885b1ee23d8c6fb90591efe3bcc27c807d048e1e2c1ff867e90b7133c844828927a6216a634d39510b531361a2820904063c347e38fe71db613a46348e910f16086c62653db847621825dec4cf09aa2ef4418806310714f662748c68a7af13a42b0905d2105362635f86b50c9d316636f8c588f0f) (ReplayFast.packedGroup 6 0x258486f926719822eec88d87d7084224920adc05f1776437c06d90f509d233820a0c13f07f6081c1028b12827f099c173854d015245142918b3b160604fc0ad8b20827f00b402f85490282036c210813f0f2a1c7c088817b16350506593814124ce4a2c3e181df16822e2458f842b2359056e0ad84b7097612bc21b800f09ae0ee2291c2e70152187c5a34267837a0b9c36186bb03721b245ac864b05120cd425781e90022148c18091bd046e08e413345238d8606e42914b59837a0b9c36181b90d922d1c1448335095e0ba40f480110a460ac25a3d14502b52cae1c8854082b706c40dc818d02b52c3e275837f222d0b9e17381b1228a06e40c6828902b7243402186c30d7612dc0ad42e789de451448680430d861aec0d881b9096e079c0068011031a0c0c173863f02b50b9e1738b07a2b208cc87d42e7836206e40c6890d00861b0c35d84b702b606f4364927f05620b9c11c853b109f134c2fa47d796563242133c4bb07dd050625c84b7161e2da4593405f8fae017c0a09267251631120a0c05f04ce1f5c0a08c45185e30940858b0f04ce45143eb8b9b004a10845ac817b17f21f6c620414180be099c8a282650d8606e425b84bb160e0c0c0a0913f09de079c8b3800d001e00448b1826124fe329426b8bd119a62e3c60d8b41007a0ee406d817b0e3232ec380884e82831b0c0dc8303160e017c5b2854d005205ec5cb80a904ce45145a38cd318362d0487780db03ba01f40a0914110212e5e13391450216306c87787db1a092d9636181b90606017c5c78b4784ca13c46ad413f89ca04fa583c05f04ce099464285bd20ee099c02f8c8502162c6c30f80a880bf099c8a284b9096e2d1c5b48b070a9a09e45b284b70972099c8a28b4716d22c1c2a6827918d6108c2d680a909c6017c60181dd172e1f4c3c5881318fd2e5e2a58c7e968f1f5c612827917352c1e13284ef04ce079c0069163227e45148b38b0704f231ac58d8b6518ce442c06d842309d600f41a8878b0e32300a583c26509de099c0f3800d22c644fc8a29167174e2c1c5a38bab176a13ac20f837f06a21e3c82d8bcd09d61a0c1e58211172d099e1338265183e318c6248279173e42d42a64c71a336079a60fc2670fae307c2de82650d9206f48cb833503d20abc638825ca32f099c0e081bd036206e44b08c5498e31b0c0dc83028faf099c13287d704de09b48cb8c7121322e7a8cbcbd1233e2e52638c54d09da18fc12081bd0d920ba417682b1047243ea3ebc267232e09c46248c850fae31c28cfd38718c5465e1338c49174e4e1c2a644058c7e13b48d184d31061099e8cb9099080a09a41338ba6880b099420284ef03ce00448cb86c303720c0c93f9099184a09cc5cd519784ca10148cb827704ea42d45d3519b801a07f28cbc40504ca42d45e88273190910162a6827704e6101419a8c84880b15341398277190a1534134827304ca07a41598c250d9206f415786c3037216f4202511784e2445a163d03b0f161d6406c85af17fa13ac81d90e90f220b1c9195167805a009c5835163897212ec28483789877033c61d515f859e0b2448a50df838206f40d881b921bd2cae1bf8b2aa2bb142c29e5145a70e2e52899c17d254d446e25c84bb26a1442e58d837f18cd0436016810ca20b177c2629096a1fb09c498548d391a6260a87bc4e5005a0d4a874d03b005a48f286fcc55165605145dd50d3801a4cfa5c4c5a90b5a16bc8698c2e92c318f41c89104921b121c36186bb0d32243425b8abb1582122c5584141807600f40a0490d878e0f245c44697882a16ec32f869691a725844b74851921a234c18488d48c0f181c86f46b385ba1acc93882ad0d6a2142870c6e710a22f027b5c00f1ed5435e0738285023d42f62d784e70d06152c2ef87fd203a1d64650444584ee051422250af89d610941e386810df242ba223c44702661122849c4ed0c7e13da83ec6d50ab647ba83bc63f234541c60e4849b277d40262e881031a69401e2b880749f8f13b42fb4ad980a62b627b2c5350a621372748c09120e119be0b7866f24491d4e1c884548c2314dc3a940b98172007a223c44716e2184412f4e198a16142402b801e9c07198c34a4da58daa156c8e04d938d8e1ae43264d8b89ba202c29c4d7d820a0b2c0968e19066535ee1418d5ba3e649fa69fc50d260d004e009939c934b004c4d24d3780264d220b6c01302d92cbe0098b2e9a3b004c8cf4d1980264c02689c013262132e60099314996f004c8af4c8980264c82634c01322653056009916697e7004c999452f802614ba3f1c0130fc502b600980ac97c7004c8ed4bdd802642f25e7c01321f92df600990d696e7004c8494ab7802641f20cac013032927a6009907692f7004c803496d8026402200fc013003d137600984dc90f70e2c29e48798a4e4c3a43bc1cf247121d629b860d08a2496a3b0c1b70ec10b3636b82cc90e71b5c9d348718ae235f2431c33110c521be137935e8d9b1b3c366486d877e2fca299c1d10a6521ae16f93b48197144406548618b8646c242fc4eb16e521760988b7c8167004c059403f896200fa2c1c3251911049e0ef81268aff160c2bf415185b6054242cc4972235215e182897a90ab057c950484f877e2136015920e909307548cd484784660fba422d11d08ad2106294883f839e0b5403a483d83a2)) (q (ReplayFast.packedGroup 6 0x46f61208bd4a36316f492e4cd399a6017a8d7c6e10d3146b604483b2a3532c840fe4f69985e1a0c7b447578cb61d5a8cfc46b0945466e09591ae8397072c19d51998976468a8cbc66300bd462e08a8117003d45ce8b98d7504063b2a8b9c209040a34e28b3c4e925f615828b1c1e903f606f610081bca2c3447466791d0a11f11bc2514d7d839e35f2345c6d70d1645cc8e54915a11e245416b8928a28b06cc045897aa283104c9e8512b85f603bc131511b882a474288bc0ab0ead442e47281eb120943d604b811aa1df07ac62b50e98bae43a416482d1123d43a68748a088c2b185428b4cbb8c2a32ea874c2db05ae23a286fc32b0085436615782b104fa0bb2868c97b05d542ae26484d30bdd11160128444a15336a420f8d94a1370b6c16a8978a11f0b6c16a8a62a0ef47c448d50458c3204e48225073a0fe3032822c2af04fa4472574cd7707063eca567cecd1aee081c7d94a05894a380c25649fb9ebe0f2c6f7439d935228144fd839d08cd238642888e094ab015c68e47ad95d22b3c52a87ad138540ce56891eb138940c60e68894a057185c15645d393a2174a7ecc61705613f0621590e89f1b155426e4ea78cda19a47b24e99896e41ca749c6d90c4d3a166aa837f1e6938969e889369c1f1b1c35c864e9b671afc6d94db59ace0dfc7b34db38aaa185a09dc0150275362e29190c69b0712ec85549618dce25826b5ca5315ce1eb45664d5b807e0dda69fc01b017934c659081f891e323c44e84d298d6a0c02682d2d50706383a67ac60f05be214a676c6df0971339e0de81fe99c30a8402f4447a086111a553c427154d336e553842b1fb1334e8c5861509b933062158e2899770da428b4ca58026364a648cea9070634ca642c4210856388263fc52318d703b48634c679b7a107c6da4c63877e3a3262acdbb077a36ca629cc531a620dfc7424c5387060df469446178c2e184c26e4c498aa6017a622c62f0c76017a09dc01b0275310631a864700bd30d64f48bd0985f35641bf8f52984b343c1bf8df0983f3d647d386211f55306e1ea907e981f4a0c0884ba79f820e0c1be8d82803300645d345d58baa3892605d2d91bf5300e7ed841f1fe5110e065844307312ff65e886bf10a51cee289873a97f335c40a28e7897eb08f42524bd18bd62f3636f869497771afc35a864c976b0fec82284a2975710b422b4b7d8b8e03cc5be4ba79f1e0e0c6b54b9f88b646aa5cdc4bb09b922360088b7690ff039c00f487d9736223443f810710f92236081810511192e6e44288a50202224a47bc8f7049103d60da81bb01e914e693f825d026214e25cbc96d089d2e56075813a8a7315d415785070a712e3e132825e889325b42244b8984921c643804b778772097a5b9c59d24d111e623c876096cb152c6054b5f8cc605c25acc167003d2d366b8837f1f192d1e92f92909683018c0e682d522d220f2359c2510d652cee5ee8b27816608b2590c051009a010a58fc23705d52c6e11881f8962738b42094b0389d644aa57dc27117f92b662158789214a07ba559c01b023d2a9e5538419084a3a62553ce931d4d258630790d88c4b149c16d862492bb072c1658cda921b028c2b7919891e7075489148f1876a0ecc2a984809017183422886528faf0e241c9844c8b6f17bc3eb85b70b7211823ebd3030bdd00fe01f8ad88f8700fc8d44797807e34fa3a9c03f1b15135601f84d48da300fc55946c9807e4eb2361c03f26fd1aee01f8cf48c6300fc3184655807e257230fc03f2709161601f85848b8300fc60745bf807e4b022a6c03f154d148e01f85be897700fc99344b9807e4cba25bc03f16bd118601f90a887f700fc32a43c1807e49221dcc03f0b810cd601f91c881db00fc076422b807e426a0e1c03f0455070601f880a837b00fc86841b9807e2fd20d8c03f211d04fe01f8b7281cb00fc81940d7807e40c2054c03f2055025e01f80e480bf00fc3684043807e070a001c0090006025a020c0d702ea044201fc3c1007e0dec25d84b9027e4584648837d08c100fe09f81c1037a06c40dc83b907820e241ca8c91015200fc660804100860cd4085820518a9010e0218ce6808301045bb4043883e139425e87950f221c7c3f68042807f0ee409f83c1072a02a41c48c9115f6016402f84b9096e0fd4933926f2516339c5dd8c35005a10ac25e83fb0b5e1e2c3ca8791258a1d6438f87ed0c4200fc5fe87890256071c5718797029d010e215802d00be243402184b7207218749654461987602a21fdd2672516339c0a08c3487ef07ac23343c199da04fa1dcc4bb07da033c09f42e789a6133429e42678b6a093a0adc4cd0a7505062759116827f056c09f90b5172904fe25c81410ea604fc0ad805f21be23d20a0c15b028204fc02f86bb0d9202a43268b4d078228220adc141027e12e4133815b08ae437c25c845719ce2eec25b828d16d23304211893682b7099c0ad813f08c1099e0a086c9027e1aec326864f09721d4a0adc141027e017c25c84b71626318c0ad845508ae0dec30d802704ce2e7c96285a90b5a103c629426780be49bc1408c5317124b3a0adc13f038206f40d881b918a905060a080a912c2056c933813f1982099c84c90de84cf017c25c84b711de23cc1fb88f082b705040549267027e0a2c4b08bbb1982099c1bd842102b5099e09f81410152) (ReplayFast.packedGroup 6 0x3bca428c85111c2248418389128c2325ac3085115802e445250fd327143d24061628900a77f06f48d4437380aa0dca9ddc36b00ad4ede1c38056a5934a6c68491f1253b0f2c1038ec488f311e40214f3d896e137276dc617055d0dce716837106e6144415740538556014c1544d3ba5923cf476d8d3a9b97161c6e54f3d840a080c6cd4edb8412080c76d4dcb817608b2684cf3d1a1208241018dca945b28b449b4a278586289a712d3d1145a389292dc0631185445600a81711641434630b82aaa09713942748f86a08b009c0168d249fab2c4c5a44fc7a696159a7c6cef51a8a081c7574f3d9bf6343c1038dc098b3316436f85eb279d272692f91c7094923f603181cd209523a61628904857b23f44e488e9057a239a4e4c2d5058627226c5cb2122b12d668ac801717c1159e2f98567261924a631b862b16b10b462eb892905a223aa5acc13f09763f1a544c5090a79290607582609213175c168890893b744540c943ff82164eec06783fe92d325a49db85270c21260e4c98a73060e29324bcd2bd06764a4c576496f93b60c24505461192f229041878a8889b34a745ac82fc8307060c92d89e288ff260c532831712dd0ffe08590e707fe0bac17690d1208a099413e82870d6e1afc3638695188601dc1bd90db1b164f4461d8ab10c52331401683510f2a1c7c23f811102e612b47f1447f81b2036c79e43ff806201bc02280470096439c86d80770216310c9868c3b08fe3f5411683ff047e169c26c861107c612e4304828703c63e346c5839b27a20fda9ddc32d05d6033c365832f00ee08fc1c984d892e3183c4b84bdb8bd63f545e84b7986262b7a4b8cbdd12e12a4e5498a5d062a25f2530ca630a4e29824b2cbdb12ca2de453c498386260c444c153b9947a0c3454153b792d2149c4b551e1a3c224c25edcbdb12c94ed6468830911654eb653493a7948e0c24560539d816616029cac02f031606243e143f7945626fc1fb8ac4a69711445b849e188a24c32325c64b0a463d924b8d34b027d2366083810511b10fa61f489e1129e0c544fb43e987d229bc18b897087d30c441f453858daa2b7a4bcc96b12f13d0e74d8fe515b23d0a87ec1b321f936ce3638db29b7f36fc504537fa34e115a924c26124121532893c02d224d03ae0759248946f0b0c51b4cbb997627a266dc097023d2a9e5538cdaa6e3183c3254f6d879637226f9c6cb0d7a1932416cf6d105a0eec6f94dbf85b636fa62acc5518c70f2c631534b83ea0ffa48bc91726954d9627c85af0cfd4d7e62483b0a4a7494c8e8447988f2472a9a5c8ed05aa278286fd0030b7a03be07780eb21be09729a4cc49076d242615b890891fb0b3c16482b711f9154e2a88553036230da99fc6df0c9927b64f182d511dd25fe49289ed020225fa999c031214e451c2788650922f0b3c1648916a32f1b8c8cb532fa41212ea624c55118914a2e2a8855318814876234841093bf074c8914585a2be4a2c4ef41c38b0a40b40e14ced99da0b928bbc6911fa93fbe25c8ce69d770b3c49b4dbf858a239a64fcdbf07963aea542c52b0a522a1256acc9f15aa109c7f746a98d5245da604c3d5243a3022993c2d5057a242a990d281076a0ecc3358c449c47388c0bd8e9aa62f431c9e853158942064a516c2db058628b2163c42b058d4c462368414a61f115c64ad0512716474248ec91d19294c2e49f82c314614c1e26884cb0a7931d663a8a88a6073a742158fe8a3231a0c8c84fd58d7e1ad4325415b89a6056a51cc4191fa9265e4818a19058624da4b9c315147125964b28997061225ca89cc1af03193d4e7a9837d1eb944ae30b8c14a1b7004486d44df89ca137c1a850fd83560632163c271058d11162118444a17b09bc85e4da5879644e256cc02d15b101060148040891f123c6d24cb99a2632e23edc42b21f919a601587da8bf700cc2fd42598cd20962870c2e121c1424e13f909281971714895405380a6032a0dec1e903794c06289805ea37712cc8dd52fb8daa164a2cdc1c70b354b66013936485830c9c16051398a964f5a041c1dd0105436636c913894b329645b84cd78c32335a868c2eb1ed600c487390d121b14b5624b8495892a2682967c49713254b0616d88b8a57302f402152b782ce0c0a8b3c54b22cd49a67bf8f811eb23c7c85e8ef2a47339242158f1096d3497c5b446f58dea48e2933d26724d20c4c18a8952a54f4a8448d82cf13c94a8616482d511e94a2e16a88eaa5072a0c534849514e549c64bd82aca3af245c4f08a5d23ae25c2937c3b10766134400a81fca0ef41dc16a82db150149a64f2831712e9499e4d08a830622282a92dca79062e25ca929c5c720ae20aa2afd05d0abd49260778042a3930b5442891c884b30964898523da4a2463c8325239922e0af4480490385aa0af4481523398be0f2c5ad52258b7a4c92446c88d03cd485e372864ca3e30f2c6b351c985aa47244894819a3e220644f2830b1479206640c831113b547c64ba881912cd125e24b849b15bd47be12b82fca3c32b044c3819d1561290e56f8a4d061229ca4eac69b1c0612921a2c34513a9215e42b8a42948b0c1c5224f8d979e3e328edce0302e132de65b90f08eaf02ac3ab4d159b1a34541de8d1e9b1b0f2c1df8d8c93e325344ef831513e1475e0808c52a39703b436151c9860e23828e0d2b50325))) (q (q (ReplayFast.packedGroup 6 0x46ea002c4eb000915b6189868a8917122c4c9456b8ad615b43e9483b84aa185c1578bdd107538ee6cb8e19040a38ea0a6c2db02994ec60d981bb27614fc69f5818102fe36ba9f7cd2b041238629f6cd1d03214fae7328f5b02fa37ba967c0e3089d096e073825a8577414422b425b85764b3c12d53e9a28a0ab24e4c9c9154d29567fd900114aa0642944c4d30c264972922c01503fd3f0e35b8fc29e373d647c0826f1e3d08f60da823c9a7735a420f8d5e9a2f345c20f8d20917734ec78d48b584be4adc12e45918db21642054c0330151225e7c08f5904f239aa248d2890921223e45d888f116a0c1c44b408b82c2022a920c00f076d262e2f9869d1315096612c84d903ee137288ac0112482134c9224071802201c223cc43d087611e254cc32b04b52a5e54b852715313cce1bf8f3295d744540fe44919582124457553e7801a429a9f2c11712da2b0a957cc691489292e9f18fab1d4209b47a4496783aa2cba185c96706164aba4cfcadd133e126457849639496258a9f1d3e304f209c479453e39cb609bc73c53e1881e4f4269fc00f03cd20a641480a91a7e0482109c2f104254f7e56190d2a7b7144c22752b996420a7c95c536f80c62392960c183068a170c553526d884e3a02861d36f07dd42ee93690bb01c60ac2522c1b5035a06324b9c3dd07312526524811f12f6039c15848d3a4be430c1db486385360a7496087610085215e4698a4512e60bbc18788d2868b0d144a4886310ad262e66781f925ea01341f0434590c60d144a4496393160c344b14a6f85fa06cc5374a4b862e0c2c52540b9816a02e29e9c23705d903ae075865492fb2974188897ca3c7478c17553c9865208bc997473f8dfa1cfa9dcc46d00854ece1968225053e2b0e0c5818900852ace88e8fdd089529260078ab2931329244c4830f15854ec6045896c923f01f496c48df923e251418a88dea5df34ac71d82071c3127de4fb823e8eef1ddc18e4e7b9cf63e92967c5c5238d4b0602182fb14814aae4bd82b0924310e449050cf8cc64eca82bc17b1c5532ee3608cba9fa3372c11f4a65964e08fa52bc063126d293e29190ce947328e47e84a45948a29922fcc5f91f6128ee51d8a79060a293a51cc425147125be4b78925a7720c4c1828a568b2b165495e48bf924a018c45f4e7b884a3eaa5bccb7914e525be4b789e48b87497c948913105fa170c82b4c6d98da39ea94bca4715720c146be5227936a4aac5384b3b8a4e419a11ac0630469122e4d0848b1335032e91380ca84af096412b8b3aa3d304ac5a04b47968e0fba8dfd2cf15611b4633286d0a287018c84849f79b960fba4ebc39119f5032e0fd8d31019606f2062c0910189253e4fb894f061e275a2cad1430b293f76948925f10553f361c98a1297b3497c2554a1397b20ffa4d9c9b303d6284a4b3c9a1061a259a7e1c6bf0d8e1b2c66940ef81de097a5ecc23700ed2d1e6e585f30d3928c65a38b48909728c44e1884b17b13e361df83cb1f993e0e16b88de9df704e430c847923a129ae5348a6b130d39469ed856096bf07ec0de866503d208040fd81f91a6206f400a801716bd38667ee842b083e3a52656cfc3195934f610282091a79321669b848498cf32146334e17877a385a6dbd3b1158136d62a585491df5369e1d7801e9a7734ec13b826b1ca534ee74082691e6132961d484a498b727a434a4a6fa1860bf40da8e1892b30b0c4ac44458c42138c2224a298b7a3132506cba707963412470c32b23d24d7a433c4d1237d216e42d88668af7005c05e80ea8af334ec2d2857b0c1e3134372864d141a15e22bdc57b141a08e415e457b941a169469d857b0c1e3134372864d0af315d4098927f244a15e41fd473f87b2010a2bdc57b0b4a4b222bdcd3b0b4a28342c588e10af615e4537862d0bc642641fd825d0e7d15ee2d28d3b0dca28342cf858b14522b046d384f12132223439f45798af215ec6524a6f977643c2506c5a51a761b945068c4d0c1e0a0c3264a2984022c441038c5a86cf0d9c1b68454941b08e45068935a52e4bba15fca6f14520afc49a4a0d8b4a34ec5068bfd2592369c56045038a063e2c3428f829b4f4f4c960868325b9283611c82831b4e16946848d4107961bd247dc8fb05aa0b0c5064da78b4a162c84c873fa5824b749648d091f1a13a403e90630fc21f9c80e8707241a1cfc7284d439b4e08146a14b17962e2cf43418b3699830f544e84c1d87963072612ccc11b6d27c661283cb1b6911fe23f89f0a3e347c46874c1d80563072043c087076d34ee2d293c908b634ea9e4c23911c24f242d292c906f6162c9608d091f1a4f76274802b20c64f6e82e834ea28b06ec8a253d7883e35ba9ead3d507920f2c7c153d59bfa0f1c6fc53d39f123b1c1038d68a5ff43c470192fea79b430492f91aca7931fdc7168456a68700cc9a153c784de09e472853278d7e145a6dfc1c9110d24264848dbe9cd339a47bb48e191c2169499382332792333c11c93c719662452470d3270466333c2d2858b253e23829e5c01527054f26372939f217212e48b153c7a64e16941cc93c58466333a993c5a51a754b066b38ec5040e3e1a53bc9e921e125ae62682bc927324e449b82db14ed2486291840e9103220416a92c09103220416b88889227184416d88508abf13a42af835091c335847bf8df71b4a) (ReplayFast.packedGroup 6 0x1d9c48c890523aa24fa60dcab11a76230c031893093e34f0c423823e92cf062c0c484a1022a045c00e8bfd1a320f941d8803f08ae045c14593b1125d00fe1cc81f1007e022c00f406d88b60fac1f980cf00da245497c8cb307aa1e1a036cf451ef901ae0e9806d00d62cba497c69b15863ff49fd48478d3a211a45ac3f90675015e35b93ce803b13bc2d2801d019e44fc8e6931b00ed00762d28057125e007202bc9f10b4a429c006800f002222d402b892f8a12405245ac1b7262a4e8445a41b7836e44e245ac5a5143218fc9e185e30c56064c3488693183643f498a805f26922f748ac8575116a32c202bc0570dbe4f3c87e8a45262a1694497839105ce325a497c6df0c9e480c90d8bcd2692344c1f083ea80af43f498a85a5186e14ec0ad83b70a0e1054227845727a21e1c558401d93e243f498a85a50ce605cc13281e100ae0a0c948827d2786007461b853b21f63b6c28387f7089e115c0d7cf811ee224bc735401da62a015c94890fd17a24c6c62c86bf0039015e2d2805721f6142c61a4057832643f452285a500ae259c68e8b2f181a06bc646828d1de2478c29d4ef1a6360fca646c6930d2217ac25b853a93e316940b99099006642d49c3828127861a6c934915d0a7a0b9c2a0930721a2142494a8c5908aa191464689f111fe265c1a486f493e327c46b48f251f163d846ff93b91df127c64f8841f1eae34ec6fa8f771e3a3bc49dcc0270796255a4f8cab113e22a5298dcd1317a149a62d29099216a4e1c140869b27860994019839118b230dc87d815b21a24a543fb931b24d13cf6349869109763cf298fc23322b14c0686493e0a5734ae46984cb18f823dbc6588ab09737213c2788b9aa5af4fd402147cb8f960d4a92ac69b0d32213c27889e8a3a70a2c34d51cb8066047a8a4c07f073d447e88f884c96a719045a9513ba41e447e8c78210a23b35546a886831aad218e8638a3881df218c07740fb899a132407d492f805a13ac497500f819e00c45d64fe782ae44ea7a1c46b23953c3605093c09b3708ec03b4c0f8b5e03646074d6b85aa0cea039d025058601ca62ec12d25ad0b660e680650db60b6498f9148818f4b4c3c287130f5e31740634c07a23e07f25cbc3cb073d2c7e17083fe96270aac2de84dc948f344c5e649778a9608624b5ce2312a11f064b590e88f5b383c8dc439f80560e7c8c2473b94d2073c49846458c1a2e5a2d0c509070e403a1f6c6450b4215021f5c3eb04760fb22dbc63d072216da232c5a516550fd65898a3083ef09c4603415f96421cea0a9c45b24aa115a097c27d025e08dc1758c0d02ca054c87e8a450326121c4ef823103a607840f18b2f12ee07140af91d3199e07dc1f08c5b13d2155426e89a307ea119411d87ad0f8235ac4e047c18a4e3e32232c23b08c9057e0af907f07ca3c32232cabb157a4364523865d08ca1f043f84977a38204ba23dc3cb1401096622d8d9a825f09f406880cd046204bc58f82dd03c2096434d92e908f60e146678a05094a1adc158914508d24f444bb8983260111ee34d839908ae129409c93b923a10966097837b163e0b741598259070a12b471191e11e8509660f08b1f05ba0acc11d8259095a11ec8f08c6d1c0e2ac2097c23704620bac13e812f1e1b08ec22c8f451f4e3f9c9818f0c825f04bc667911ca80b35e41c18fb493471adc4d1540383a6064408a81170159474e6d982b09c47500c8e98e22a80739e4702817d1f491b4636f921b0da22f324b6c36b12d92e562238b9492db25b405753f5887a31aa4a7c963129d4c9e1e58d76a34734341e58d54a237486c9934c1b8c7a28660ad91a2815b02b45614977a5de2ac20afc16502be3ffc60d84d7223525962448c2904f231523b0c65112ee17da1bbc79706ed11ee34d89648113022423d87608cf319e416482b714312b563328bcc92fb191c31a83e1188202249fa496992fa27aa4b2c96915aa2592a00c54b1fd94ffe6a8837f1e4d2a5e5708a96a34f469c8284d8f8d261a443b04d879b1e107c6c34f579eae107c7b053fd9a7208146ac4f7581120ed223dc47b076d3b7e7c4841f1ee934f669e8da104063b7a427c4c9109d4fd623d9348a4a7494c82851dba486476a670c22719c13f0e7e1844ea35b09c47da505d9b5209e46994fed89ce159482e903a9f7714ac551447188e246b2614c32318511be627586f89c573eec71883c71c553eee1e583c91fd93e367dd8e179f1a385a86ccabf21b22aaa542c1b10a8129865428a609e8b14ac9fa8aec8a5714ac2938aa09e1b3c347f490bd1e893b267d38d71040e3b229fdc6c50d294fd62948aa289b30fe49fa81cd116d096617e81b5036640a40f184d904b2015a6dfc1c71b7d4fe69ca8118a7ef168c62453f587f2246a993c695264e316a980ca0107962b3a500ca011c11341e6ce8edd040e3f9a5bbc02b1a0d111e5b8844695332a645bb4eb99c7209c475c4e3784de09e471b4a019a22081c6e149f9940223f44fc48cf919e2352564c4b3096a2b225f1c5e51ec90a5e0958296892307dc5f1448b8922122a96ac1fb25ea19c498051e1a37e4a0c96a91e0a7e7017c28b8d36964f2144031888e81eb08b407a8b26a3eb29140454c09871230228ddc5a513ad465e19491968a7316f429c488da3ea2232601c4ef1805110e09b84428b6f13b42db468b864a)) (q (ReplayFast.packedGroup 6 0x4d41544edf9dbe3fe47c24edf9ff2107c7b94a379dbe0bf24a2d0fb186e4342485c90b146e2512485c2db058a242a775cf2f0d023caa281c5031ec23d6c3408f5e9dbf0cac0d481b502c602a23ddc02b0f753af60bf842706a700b408890a506a539ce22384129cd7444c905425b82c6096c17e4dd589d6177a1dcce011c1a38246ef93651ba903be1dc80ee9cd3152c83490629cc737741268df49c3b071c9314deda6d649fc92e4d6b84aa4a226abc4ef22b92a6610d81fc853b1adc14e8a9897671b9c1708bb29a7720248454d138bd6291c5fe4bdba6362f6a106c069039e1b74294820d1ad532c62f58c978dbe2752646d1451b660aba581c42b160530d6215837b1605306e20f8f06981713bc1c8915c97470a1c03c44118a82440c2bc4055870a015206bc50901d247f421c8411099a199c9a883db01ad2dde1c29380968f1d1c10b4b2f85be2f0255bc34f14ef026c3c74a3f81a604824d2d3e722b11c0e7a88ded07961c0c1bd84e9134a355c841878f004628fc7984703934a355c3818f2514ee08247a74a7789de26946ab87031e4a080c8a78ebc93ef13bc54447a78a121e9a4d2cb351e910476067811c8e071c0c6ab89a513ee3d3c1bf8f3712da3d224fbc9a50e060e0c6ab49a59ea226949c38f4f09c21c0c6ab802713ee420c3c78f311bda28fe04d8eea93ef0f2c6f649a59e62398c7a88ded079605ec274839f00fa3baa4b6c4ef0a120e2c92c47039f9a3d2204dc07d0e921c0c82d920501360c3c10848658a961524784484d87063fa2410c34f21062dda3bbce0d1bb634847198ded1c220bc43bb90548d8700b40158dbc8c3f38d49168f1887cf37ac3ed8dba832b4d2400d86c280d70ca40ea861e807f00fc036806b10420f9c9ea8f6f09421a443498c8109e248cc02f84d5234a06521f3c06d07ce37f40b988650f2a1c244268ef690cb01b400e83e71f0e01ac01f824723f2359a1f3c06d003a412c339817307ce37ec015913b1de90f9e036801d209601ac01f867323f221946878c0b07ce374a432c67302e600ac4328565083a1f9c1c18707109a3512432c1730a8a3b842a58d4507060e7c03d9099262a0eda410c06d1efe13a441041c187de07041da406b803a01b40358f7f198a208682c8df70ce605cc88f8ef284bb01fc5f3918f230901ae00e8057267e115c03586bd007e09740a981ab037604dc87e836900662ada12ec03f00da0974821882110ca225e45d8891a78e28fc7394865807e01ac370801d00da015c99f8a09003a27d48ee8a06904300cc8c6425d803a015c99f845b08ae414c1c291a680d7007402b933f00d61a5432f866500da00fc12e88651042116a432cf1b10ca225a410c457070a224212ec06b003a015c99f869b00da00fc4fa8f6f20b24c3c10ac38508b501ae34a8215278601b43309053007e074c1b483b71ede007402b933f0cca197c12e89f51e36116c22b8231224232ec0f293b100d646340a9406b80d625b21b4ca4921e5085634a866120a6486c036803f2786007410a836903ce49047b7436989923dbc1db83691ed644844fb42158d2a199432f825d0cc2015c99f921b13ea3c6c22d8457042a13244109121047e211e59a8578904308cc5a38369904249141db42158d2a198462d8cbb06d2079c8909241108d01b6036803f27860af20dcc3d5073106be86183f280db00fc9e190e9003a1b7c307864d00da1a4484c819280db007436f860f0c9a178c2f4906b065a00fc02f8bdd0fc64bdc0369195035e2f0493f8017259906be15193e9006643f2036c575189a43f401990d6807f4f0c00e8bfd007e01b425081af051a06e410a92f90fee24e482893050a3a0f2c70e84210c5108560dc803f035e05cc10a8f1f1efe39ac7ac802d1bee255c7794215a0b206e6036803f035e0a3434886930bce078c250801d17fa09949e1867302e6116c22b837b20a21fdc5978a77037a06e4673916309ba005c10d89a50a8a1b0c60d8c35174627ec178831d042a40743ba4c3595624eac73484e10aca1f843f3901d0f26406c1a74c1b9dee374c9708d4497473c8c1e58ddc965f00fc0db4a7780da00745fe8457007e06bc14686910d26078453b89a500be10ec07a4a77803a2ff49e1845708b600fc0f08b3512db15e411f81d321e625b459749f78af208fa0d7c06d09424a444fb8283007e00745fe805714ee00fc132867302e606ba53bd0fd02a527de03684a1252200fc00e8bfd27861fdc49c828327a2116c1c2937e80db064c01fd1d3007e1344265806d213229da1fbc0cf13e101b608b811507ee007c00e93c317fa062c036803f0312128433084cb09a20a2c90d8c5b0aaa3fd41d983e513ed0fde00e93c317fa01b41bd8117007e135c94a866109a205cc03d801505160a0490d80570aaa0e6c1d683ef019e08c40fe925d0fee34241fb904b1dbe0e7c94e8d3a807f062c0c48117003a2ff49e1803f04764624119929513e215e40f493c5040234c48e8845719660e6448a9059151d27c69ca8967966a07c201fc01d17fa4f0c036803f019e0e4c0f89394807f00749e18bfd031601b40c48115022e259c1f780b913e20e641ea803e93e3128400e93c317fa062c036838508ae469c08b811507de02e407b89f119020a2c5328ba3125e07a430f81250fee30d49798c1a986b0fe44bc87810e4a) (ReplayFast.packedGroup 6 0x130c9058db51fda418c03f87c505ea072408786010daa049c16047dfa0761e443f687950e121c7c3c58759005a1f746f287df1dd11f7627580d90b5e33a23cfc7031f563c447f58e2905e242b23add1ab0f0e00b4215939b184a48e497687028df3033c37c47498062012e02590468df30dec5d689dc893b35e456c8d5082cf059c537424f80ce223a035c6f903dd000e144828706be000c13e8e610b5e01ac17183ff1a66120c7548e7f0c360994648824b1ef2093c752841f0c6a191c74b8c911d52138c5e48e7f1cc2393417884331d1a31548588747104110ce2348c810329092e271849c8427086c0fd406b80060a1c6dd82870866120c0018c911a66008c144835f1d52138c13e8e610b5e39fc1328e4d00fa0bc4035828f04961f943af875b0f161e7c3a481ef069e084c85882072736318c233838120aa3a1a035c35f09c6008c3ee81ef069e217c9cd841f18c63a9474b8469094a4df403582ea8fbb0bac73f8e611c9a0bc41af878b0eb21f7474b901d21623a343ca877906620c6418d8173030219cc4e38ea48fcb1d644378e4c893b1a142128f4888672cd42194483a37610ce00182871d3d093e9cd8f7880070a24143835f04ca139c0018683049e127421983cb005642bc6918ca10ac61f9c3f287930fda0d3c2ed837b0c36120c277853f1856141c284845b1429120e144828706be139c21983cb0056000c3418ca10ac61f9c3c9834f049e120c59a838118a5120e144828706be139c21983cb0056000c3418ca10ac61f9c3c9834f06f6099424e8d23049e4c0c24182471a5a033c8208c0899430a24143835f04ca000c21983cb04fa32846d58381049d36ae6d58289050e0d7c13280030d061274219802b0796139c59a8c53083a0d3c2a587910fda176c2938e4a9b57162c144828706be09940018683093a10cc691802b215e0f2c12784e709de36ac1a787910fda176c30d815b0a76141c2848b2b142b0d7c50a8e9b08d24c026d5c37b0a8214f432491350a123a0a691c4e70bbe44644094433850e09f46d6824f05120d7c001868304ca36ac2a58403217a0bc406f83c718ce1dd46dc831d08d210ca24ec4c505120a1c1af84e700061a0c13e85af1b5a0f2c2b287e70f2616b472c85a9049e00ac42f834f1cba396c1bd922f197a10e400b8e55093a348a127c289050e0d7c001868309ce09f462a824f098a16a42d785ad0aca36b472b8e590fc21f9c03f802b20461e4c1d3834f08ba103c72d8439166a3954691c37f1a45093e1438c5500060a241af827d04ca093c72b84031c8d093e127828718aa000c144835f04fa09947e68ca19cb6100c724424f850e3154144835f09ce000c34185490aca1f9c3c9827d049e348c1238e5b2376397a127c26509ce1a0c62a85490aca1f943f685db0c361f9c3c981df080640f4279824e96cb13bc418424f98aa1a0c2738b651042093c1bd812896cb390472385af03be1a0c273854917ce40f43f287ed0a42176a201c68309ce152c10887e101bf40743ac80de849f397c7458e4b05e22d9206fc5af1941000e0019135050e000c1c98e7880070a1c6d88e451a4e008c144835f04fa394c2d78265215e000c179807d09ce0f2c12780df25b1093e1c18f5081bf030c03e84e70796152c0119083083a0e7c728878b0cf6061480e80dda2fa085a060c4030fa5000e1438db11a4e008c144835f04fa394c2d78ba1174a139c13283cb215e000c1238813104239f48d5837f12da39d2001c78b0f2a1d64384824f0012037400180df230a030406191b69ea339f48dd8e789e9f081c6914f498bbe44644084f37819e3daa798c29f1a613c960b2818c9d5b12b46d14eab84ca01e2750c2df0ae905d637089d481ab27a434c403980fa13a42a5817702ea008c20e8e5121064b6436a878b0182407410b85710b321fe40d380d500721c62747c0d90b5e4a12744c6930959300e2cf83f28d9712b43498691248e017a231c4e908c512362468fe682bf1b2c0af46138c264a8a14ec4f118050666363829c809b01340cc406d856601b205ac0b52625059e0b391ee860305ac180492989da24a25accb59204925c619689708a7313b429c4e5189d23942740c6e125fd39b619891c89c9f08e49e448d3a052234a71fc4511f8d37e621d922e815f04dc0574dbda7e24fac6fc817b1cd933d648b92f919ea1bd24aec1cf062244f44ae4db785c608fa69acaa30db6297a3abcdb7237d0d7e7508ead06be0f2c6de4381870a0f541f5435f86be2cd469a8ead09d20e0472787571c7e081c75584ef0a7a36f42848e8906fe1b0c7404757966a34d41c0835f1aae3aac123878b204607a43ab8e8900aa3a3c6de47579d5a13a41bf90830f1e416c3c59021203a152c27c9055240219fc3018dbd1e4a085c7dc858f0eae08421afcb351a6a3ab4274837b07220e148418eab1d121e2c3c784f9007a4074810905b06c20d7c1038dbd1c9e369433f82170b1e180c88b865704213a3e1e783d51d1e0efc9104f1f878a48f21c0cf371d5a3cc469a858b040e138471f93c51d120e0478f4f3184763cc403b4f378b4a3aaa2a9d3f70aa51b0e36183cb156d3cc61c98ea09e4b152c3618e509e3f393c6de86c30a960f2c72843c18afa0f0278ed17b24960f8435f934c97db10b45f64f1b8b764fd2783c1df246d02de05b82aa9de3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x189c27f88070eca1dac8e140a7808208ac10f82891af2000c0168265014a16bc857842b09d62c5458c80d903be0acc6a3854b06c240ec7e083530f161e443c781c7203a1d643e987ed20b62bec0fb85df241604ac17a82f30cf60ee40c3871920c6085c053856b0b050ee630287310e5a1d9c3ec84ff05290d8610f822b00820f2c688412f84761504097422b843e000c0528041051208ac1b083cb1a410d8602082890006029410f822b1a9a0d8401689571a410d86115817b1a4108ae13284e70d0610ac85e81271a15087e0208d4b051201046d48003085602946bb82650eb6347a0a1c02d085601aa093c02902f6303a052c041000609f41448265024e02946a884290e05029613e82890e06049c0a180a509de0dec1b0868307da08ac10f8f330a1214f462d823b00d2222a1b0c0a5008209f4794896d27fd08ae0338143800609f41448703024e029413282b3028608ac1b0896d1e510d866108c230856009427383510f16408428c8f27007a0d748ff857309821404962806b0cf619d43b9422b800609f414487030856009409384e706a21e2c0a1878f20b61e443f6902104ca1a0c03584c106c247fc6f083cb04550d86132800304fa0a2438181270d06178430d80a502ff13bc28483870a7d050e13e8003028605fc0bd8de5043f46ec052417f84fa3ca413e82890e06000c2158127014a377c1e583911515050e2168003004a049c052851904fa0a2438182650566050c79480a50c92115a0a1c4e7085604341a887950e3e40e434185e100d617fc8ef84c50f72201c749855e824f029428c827d05121c0c020800304ca0acc7978d55187a30fc0128f4712da3a1479a84eb08560d4401e878b2042050c1b0842d024d050e21584c10a0213f4962806b0da619dc3b9412784fa0acc132800305121c0c05285191e5e01046aa80251e8e25b47428f35007a050c7a588210856009427583510f2a1c7c7979039224e3cfc069921d024d050e21584eb06a21e543bc878b20421a140bf81430bc201ac086831f098216ac36d918706c1029613e82890082000c13280a5043e3d346aa8f470e06138c21588110f161ec43ca871f0f221fb41dc8f3f20420e0c447840701a6431c2d492612589101e8938173140a191c22b43b9804a036c20390392596117430e421f84fa0a24381821f0d06000c13283b908561f146f443b984fa0a24381821f0082000c13283b9085310ac3418d0d23461ef21f3c955025d0ee610f827d05121c0c001842b004a09941c184e706a21a0c7a4878f20b6178426285272669087e13e82890e0601040018f2f1e5a354410f83b90a4217342158383004a3cbc27383510f1619fc77243b984ca10ac1c1802509ce0d443c887ed0bba130426f82f98ab62ac210fc003008209f46a8802505121c0c79784e71e5a0994215838306a217843c5861b20423ca422d83851e4e2eac90040a584fa0a2438180030d3602947978eeb1e5610a41e38ab4814b09f41448703014a1a143418f4a814b09f400182890e060294143821f1e9605fc1e483e6843f0f1c1e58de6814b0a2434d827d0e06000c0528f4b0d0610ac55a40a584fa0a24381869b000610a43428ab48103487400d9346806f2b640a081c70eb207dc0aa8afb0b5e03640ef842b005a029417c854b0fa600dc1dc84f50b0500de01b80810dd902963008325025603640ef802d0ede1dc43b687671012069c3f58af92116029427a858d0a8e087c2bb433982aa1a3c40e833910361c6401b81a6911f10b421c92011e691f763ac81f68d030bc40428976813340ec3c887ed0f2a1c7c3c58759085603642d78afb03ee1f749058fc11baa3ecc36981c70d0202646638bb68fbb10ac3ee40958b5e378a02dc9571e25002e38f87090212002c02d809490df05ec70d8e331a42091c3c5878f203a416c5fb8dda90433cbc0bd8dea8fcb1f940bf817d1c111f9682b8fac8f3f35c46cf86831b391ce62158fa28d8713a436144c3845a08fa23bc1d503190ee639c880f21150c666308318876f10ac2138fe4858305fc0bd8e2e84571a0c27391048083010459a803105120a1c16080cf27a207c41ff806f1ed6436c19e822b08ee4dd41db42c189860b043cf827d1c16000c1448a130e9230ec1bd83b90f162c0a3cfc2c1166a3ea4001827d00b22cd426182c10f3e3bf400180d9000600a4409878b0e3200d4830479f80523cbc77283cb102619a485694010f161e540bb8bd5203a1c243b882171e1a0922160c4c3166a000c13e82650f3e139c34182c1217a3794014817b0fbf0f2c89d42c18d061f1c1608dd08f8f1a0c3e2c3cb0f7b348c2628fec8f3f2cd478784c3166a000c13e82650f3e37ac06c82f1271e1d7c3c98c3514251e7e7a3875b82f600a406c85af05e2425408844c384fa2cd401880030512099438181df01b2130c3ad8f191c6a0bc4014817b02221c5c80e8759272e3ee23adc0d90eb6376c016881302f61ef23adce2901b200a40bd920d236a0442261ce0d1f6e3c0c01483cb102601f43c587950dda1c2401a87c70491010659a800304fa0a2414382650eb60102160c5af005a01ac1bd8a12824f3cec6f5807f02f60efc3dd40418f0e00b43cf84eb20761e2c3ca87910f1e40743ac90230e3e1c243f6905b0fbe38147948fa91f2e3bf490783a50082494406c85af271e) (ReplayFast.packedGroup 6 0x347c6a58d7700b6368c59b806080b701f41e4842706b21eec38084bf09d6407410c8da905de0bc493f8d54808346ec0019203008218fc50c863f00b501060208e27014e4e1c9cd8fa91e8e292c7f5875b1e1d010606080032406037c0208fea81bf000c85380110332029c21584eb1c4e030400192030016429c010800f1dba3c3c7d481db007601f413c87bb16da3f8c3c380db0aa62ec47e940418006429c008819909de18fc020927f21264f4c961936d21820fec0da84c28183000c89f84ef214e003400580a701be495c7a38ad901822c1a06fcd01278a0202060c63f1fd5029e9c380a680174e1c00580a7a3763a7a005d1bb0015029676b8ecc813322f4033806911050186277863f00c244943668c371e790186001863f2406016e2ce85a3233101060cc85bd21261a4c348805f179e3a62005ce2702f63ea2001c00b00c2000c0538025014a0994275842b013201040348e8e8083099400180a5014e0094030800b013210ac06c80410ebe1c74034810e80830184005804100d613bc02d826500060294053802501320dec21584eb01b207dc18781110e3a2004905861b0a7e14248dd8d00813310ac2758cf281030dec29e85410a121924680405b80d613bc052800b0b5e01840ef800304ca139c341805b0b1602043fe88010f26050c81d837b0aae0302040c265014a018400584e70d0616bc2ef800b0856000a02dc00b00c2029413280810a96037c02d408184ca000c052800b09ce0184341806b0b5e10ac0a18dd5024e0dec3fe875915f60a3c6ec864905d608e42a0406b814a002c0308003014e0a241328cc500d602040bd80d90856449c3ad83831e2902062d7802501b238c421583830496449c1a8810902f21e2c33e881d0fb901ae052800b0b5e0184020800304ca1a0c03580810baa050a035c06100161a0c1448cc5014a01040018265056604a403586830b5e050c3ed80991a0904a6030800b0d0602942d780a700060994084c38302850206341806b82f61f6a02dc7e12669002e0308003014e029406c81df0512099402d806b01023fcc71a817b198a002c1c19127226610847f88bd71fbd002e71a80251f9e122403f800b0f2a091a035c05b051201ac14381930006018471a817b014e009405280d904ca02047f98cc50706449c2108fdf1e32187c1788489070211a47e284a3007a19cc38c8775063902068dd806a80b709f4084808100d6018400180a7004a029406c804105120a1c13291bb198a016c1c08cad02522e2c6ed8e331c220bc42a584f90e8248d42d48e2108d248bc65e84a5094610ec00d81730ce607041e7877682530e0406c817b07961b0c1a9839f2106305c78b8f05084201ec3c584f91e162ec481091ff25162eaa084c06b051246ec03080a7014a12240848e331c360e0c09e8dda82130a2403591bb198a018400180a7004a02940bd89571e2e3c241c19148810306dc144818700d601840018041010204241c08488821333141c0886e81030a2400180a5014e01840c381b7050e03640358265004a331402d81091c660e0c8938c67087202042448128821302fc01283cb00021c14384871b0f2a0424034908280b70364160817f1c5e0f2c02d41b783c60a240c38041195a01ac0308003014e009413e828705660f9c17182df0c8e18d40db83e5043e12241158193256a19cc432841c845728141608986843f41cc5028cb123c238bc3618f12836f034410f81b7181a05940b08a8f2692122210fc21f0912234c42b911b04622d7a10fca9315aa29aa0c3c23b13ae01aa0bfc3c71d7904f69ec87470d0101ae1448feb014e0104144806b06f621347de808f89de1e9a035c2870512018478886c31c51018614480611f5601841448fb700d60f2c706406b80c20a24706828900c2029c0358fb5048e1e2c02094050006009405280d9011e00f47c98129870a2a3a047c7191e0501ae144806123763eaa030c0a700060294132812909d6023c2d7802501b210ac1e588131a463f041a9878b0f2219ec0b987590fda2bec0fb920b00d60e0c030908b0e32432a047c129014e0294020800304ca3ea40478ad915d20dfc0bf408f9f521f3c63d8c7d09d616bc06c81df02e605dc09e808f1852061c1c086731f220dfc0a141879f5e00947d48381138e12a47c88fa108ba00f437b935c827b10ac2d7802501b240ec7e0878b0f2204f43ac87ed03ee482c2ef86d3067104a60948e0a82ff25b47c8412984ca000c0528187014e05fc0948103043e2d8c700837f006d087e4b68e0482ff061c27380a50006029c0128289050e0994115817f043d08ae06c861b0c9246ac735810e843f2c3c7004187800610ac0948173014a029c0018265030e0dec035c5af004a42bc03580370ce612b463941878252139c0528003014e010413282b3043e061c1c1928f013302641c08e16843f00640c3c5af258a00dc30d845b18dd00de27385af004a01ac58192c50cf619d43c580370f1904a60c3854b0251021604286fa8253139c05285af0006029c06c81df04ca10ac3c48ad906a61c5c38e837b07060dfc3e9880109e6482c30d81291f4e385c1c08f8e830f02942d78003014e009413282b3085644bc1928c0109ce16bc01280d903be10ac3ed878915b244bc1a9867b0cea1c5c38d871d070615643ac84c7100207dc302920b0ee6)) (q (ReplayFast.packedGroup 6 0x1a1603682b31a821af42ba86bb03761a1235ec23b123a4be42ad93af18e91aee2ba8c4d21fa1a3e14090868d0b074c15984cd03c613c43e090e91776471c27d4335866a13ea340c8511cda25620e0c1c1057119fe51d89e313b20c2450143d3907a49ac1e9467d89a6438a33bd197234d195611889be8c97469c22a4631926e4d644c9461f839e24da28bc20113090f9e02f8663098d04ce3068587143a0d9434e813307ce4d6a0e0ca190dc2070206ad1930a2e0352052c15505ed008601683cb014a3acc76a81dd00fa1084010443384720fca18cc5b5063101ae03584328c3b01ac798460580d61b2a097c06b025d010603580408c0701ac78d460180d624b21e0c06b078117fe0358cda8bbf01ac87a40d780d6035a2eec06b173517560358f428b9b01ac79e45bf80d64ae20cac06b032916de03594028b5b01ac2db45ab80d61b421bbc06b06ed03be03580ee815b01ac05645a980d625f22d0c06b27e902a603580a88b1301ac670457b80d64fe22bbc06b235115ce0358a848ac701ac9f9456180d64b5223cc06b08f1157e0358aea8ab301ac9f2455780d6293a2a9c06b27bd15360358efa8a8f01ac490453f80d62b0a291c06b105103ae03580ea8a4301ac39f44ff80d64efa27ec06b125113ee0358a4089eb01ac9a444f380d64a2a271c06b18d5137e035924889ab01ac62444c780d64d7a262c06b265d13060359320897f01ac7f744bb80d6192a25bc06b19a512460358d5a890701ac6c1446780d6339a230c06b188910fe0358c40886301ac698442d80d62c82214c06b0f85101e035879687f701ac3a943ed80d613521f3c06b0d910ee603586ba86db01ac318436180d619521acc06b0b7d0ce6035854c866f01ac291432f80d612ea196c06b096d03b603580ec836301ac0d8413f80d604fa072c06b01c9025e035809680bf01ac02f404380d6010a08cc0cf02310cae0358c7e865301ac96b41bf884e06fa192d0c7063b01ac904852285eb01ac924801b0af50b0650489f911490a260e6916e850f073c4af40c783a215bc05180c7107909f6289849084c7287c18788fa849f01ac91580bd19b5092e136826f06bd08ae2e581de84470cdc55e421f8bce17b426e421997824ca2100c173040224ac46c88ec8403040408189f283ef09e43e341f18b7610da0f6c00301f6079a0efc0030519072e0019146830f061c6938b351cf1061e02c81cb06f60dfc1c18e751cf239f44b693790af2061a0e5ce7f09d236c41e590830f1e416c3ca87090f16408c810802717422e940e58e770a9201fc1d2925108c62f9c1d3839f014615bc06186d50926055c32c81850e5a1ccc3d587bf0dfe1f643fa83d321f210c49008598839739fc2748db10796420c3c7905b0f2a1c243c59021203a009c1cd81cb1c72391410b90630492084410d80a10ae2119c36a8ccf044639d483d9055103d072e73f84e91b620f2c841878f20b61e2c810901d17422e940ed82071cfa080c7328483214e3914006854b042e418c90282110b4207b42b8865b0daa39d43e990270c061bba0e0c06b233106fe212835e836f0e441f9418786f60e0c1bf8e7d13ee39d20bfc3d707d505e611391588287299c53c855b14e904f62cf858882530e549db411188720e0406f8bbb267e4932087d085123102162a7808480e30d0c8f388ce80d7043c10081db00e2259c0358c7919ee2cc42748027007630b45bf93a9182230e403e8957013605cc0bd86f31786034c019828b024101ae4b3810f022201ac901411198a2050c588407180e22d0c35e86c50d2a0804195832d065e2d845aa8b8517162d3c34182f1136501c60878cc5022201c40948df32446317a094c32907fd01c601883cb00e230445868cfd18f2425c34187e1280240745e1920d189e30e2038c3cb00560cbc194807117fe305c34180cf047e162c2b187e70f260d3c1bd837d175a3012038c0cf0a96080427d83cb0056076c195832d065e0ca411f858b0ac239a472887e10b520dec1be901d00e22eb409e41118056043c66286bd0d8a1a5410081db022204a41e5817916622c2c59e8b1709f6152ca00841d207a2c140f887d50b5216b48fe8b2282f30f2c015832b0652050c6088b0d19fa31e4341913b083a05cc1274143840e0802094c20119ee081c59b4111998a080405f81290222081c67b4111805608041e58207182233f48c88c78821f08040f486c50d9e06fc35e832d0652044408781f10b4a481c2328391098618f497282e7017e1a54284812902f2050c5ff8bfb182e1a0c50f4179865a0ca462f8c9b06fe23fa0a1c3cb09d2080401d802b06560cb403e824917124b6438080d306fe407409ec26318ca4834613412980562c2c59b8b1709d24b7a088c32d06520444093c00305c904461008b5b04062bfa087d1bb03e1042690c8d8a81bf0e1422a838507d60f6c1c08439087e0db406f845b0212135434884a309e23212084c09d17ea1b1401f924c81bf363c92740c18d221a4c0de40a788721e82040c6dd03950186135920a80b7000c257801124fd01061ff833d0f85008606d8b6c8017029c0058003214e0084008800f270e13bc89f8041166e347c6a58d7700fa016c6d180611b524174275842b0eb61eec6aa8d8d03324e0c2a98461176202048948d9480c30104001913f214e0044010800b014e) (ReplayFast.packedGroup 6 0x2dac66e8469245e006c251843b0d2613d2024c02d00922c040478b6703de2e1a19bc37d05131b3c25e41ef89d20cdc5b580d706f60e541a886cf1701035e01a84b116ea0fac56b846f08b60f5c1f6404980922d9c047cb7501be00d2024c37f0d0a40845ba878b097a2a541c88b80806b012406b803503de023a024c04901ae009c1b141a587aa2b12024c08f09d6069406b8035170e2dec58083c7084a106c88483630f921f3401690210f220d2c1bd804916960a241c641a5834a00d437941a581ae00d4047836d034a07be2128b7a834b0f7c013808f066e0694657838119260dfc342906d03dd069627581a487bf009c047933d06c50db601a8b8686c7023c2758035170e2dec0d2c3c70f96442206bc03501ae2d145ba8035170e00b4047842b066e2dac258838116ce1b445c08391034a2dbc9ae87b50f660dfc3cc8b010512033c0248b4a866f0e843d1905e81af00d406b8b6f006a2d8c047841f08021ec43fe87b70f2200d45c384e70d064b2c132827504de2d745ab938701ce2e044088b931601035e01a833701ae2daa19bc03516c612c4234938b16a2170c5ab82f114a1035e01a8b870a920ef41d090230fc200d45c3808f212e2d8a01ac0d7006a0c8e1e58ab0834b12c42348ad681af023c06b933d01ae00d404783cb0056139c25a84b115764d3c65583a50f521c248098bef0ce648c208ec3ab0066191206bc6f70646035c047803509ce12d401583cb267210ac19b8363023a1bfc0d29013175d04761e58c8b151e0dfc1be8b25023a33221b1c4b5070210e48098ca6866f12cc55c4289896a12cc1b141a5811e10ac01a83cb0dee0c8c06b83eb08aa10e437f81a507c2486c56041a588b6066c0d181a5019a0f7c19b86df154a250414488d081af127c047803509ce1bdc366802b07964ce466180d7166a2cb206bc3cb01ae00ac436834f195e1e2c36990210d0a324a191c49f011e00d4341832318e5035e1bf8383192633ac2d280d68647023c01a86830ce61bdc1f584a3064611a41c083d708de11548e8845b248e10fc1b6805f0dce0f2c54786f51ea50c8e33984ad249e128c37b83eb006a12cc19183cb15723c748cf843d078218041f94323966a1bdc1f583dd0ce612b492784a3011e00d43418bdf249a0c8c33586670a1232a429f860107e614bc5cf43238dee0fac1ee8673095a023c01a868308aa110429f8d2b1c320c8c1c18a8e893f1094047403599be1bdc01a8c9d093e2f7c66646d388720f54564449f806a327404784eb083e1b4c1c08cb4806b1bdc38c8cf9006a0dfc59c80cf19c500d6015808f09d61bdc25a84b1096621b43da8cb5199a1bec677885f079210943c5879120421f34342835d093e2ce401a817d019e41345e546fb89621bea38cc02b011e13ac37b84b106fa1b4443687b5084a32d46668cef0df711a454f46f78df6337c1c886f719f11bee37d83870722323c1bd802b0d8a1e2c81086fb072a0e443428b288df70dec38c802b0df61b1464c878b20421a14599839319b11c661bd802b0df61b1437b93410f151c5e4f890dc8e0b1b3c36246f78df61bdc1bd808f09d621b40158705196a3274368842b084a2f2c67780e908d248749be84a3094a10f4497470589d621b401583cb0d8a1e2c3c890210f9a484464386ff2676324a37fc4b108d22aea37dc6f706f6023c275886d070a1bec04784b509624cf466f8cab08d20f2c1ea8aa88df7023c275886d005612d425881ef0f22337c65587cd079644241ea8cd508d22aa237bc37b011e00ac3da8ccd0d8a1e2c81086f719160e1465f46f786f648443428cc9072a2c92236c46d06510cde19b855721c610ec235805e8de7033c58046d3877e0e8c3d18bf08da30df40f786cfa0da4842366c42508562efa047c08f1a051b260ac80db0ded023e0478b8d00561b143c783cb09d2306404d8c82811f1b241bd808f19fe1b341c18b3e8d9b0dec80786c888c70e9480884628d93328c36486cd06fa33fa366cca30d9230ec1bf8b3e8d9700ac36246c98d922cfc59a8ce48d932e3425a84b3007a0d74810878b00461b16274923a8d0b12d4259803d06fe0d721d0c3bd074118a6117912085130194144916d029110be15e8bc121d1008661d800500ee1a1415986e9166a1b0c01087f721d235ac21782b30fee38b486d93911de22fac2fd93171271008615986e9000a436c03b93190ca221d43079099057a09943d09391006a18a4768820500423722361c2b325f21bd430793188213042416d89008d0b001411f82b303aa41d435b936900623dac60a8577a616102e16d88e88213289c4994005819e001411b8934800b08dc0e986850462001448b89a50d7604240f384c909963ffc2bb41098462074c006803303fa064c87e907309a21482002c685046201b40e9823b0566078c002810921f606cc5e082812381001683b81d31a32078415982311ad609943428ccf00da0a3c0b9861b0c1e102c1bd934b09c64704140828b24e2331403d86c3000a08247ed8ff3049a3d32002cd551b5242a400246c3851e2e5c36182091c6637a41268e1e8d87344468b8d211a1642f4686440b856634641188685199e01b420586510d7b42648e046bb9a2a08247c6440b83a611548d391d10816059419446858476074c34282b309de1aec8748c37128a078414090f32255))) (q (q (ReplayFast.packedGroup 6 0x8ec0378233056601b42bc840103fa1afc33882ad27d211bc8004401846615e42d38288816f41441bc8511016d0fee65b8057267d0f7e09690d4878f1a44349805e87770d9405d85870a990ede8e283a3834246820cac47503290e8636d9090820f040c08388ea871b34b42108d90834b040c082894c824300cc278828b273206940904371808a011c2a9436d887a11521b1c50504764b921aed35b0b7643221a8c64d1776183c8b1434d8b3e017a1a5d3c50af10cde36f8037221909fe0808311030d05ae11b827f05da09fc2f491f304fe16f42f4862f05ca0a643208ab30dbe00dc19b83ff24fe1994181925f00be05ac3f18b0903ce0034536929919661e1c03c8a8b23ae27ac54689691afa248a19bc63f05d90b4e276832d0a790a260de81fc847b0a9428981ff002e0d820dfc3db06e1069e1b7836b07d5069601b85f4831f003c0c74037a32a00dc01f41a38bd647e201bc62f0bc617a42f586df03462f74117805f027e0b9434881f5006d068e84c86410c7e18bc2f185e90bd6064c52290fd0d2211845f98bcf07de08dc0e980cf05ca0fac66b8a6d221e13ec15840378326400457e82b0800f001c01b4039800e00e20cdc007204d065e003858282b3001c0d340d7800e1f6204ec5e70bda1f8a048c87f24e10236212926c80930edc0df8e9a807b13b419784dc806b18f42084007807a00d42588007074500f6258803515ad001e2588007006a266c25a8acb00920f940488aba806b056400380350d5e12d40cd81a30d4612cc01e808d15722aac04e83e507c6230c55e80d70b7611a42358ab1095a3a240d28451087624c455f805f05a61f8c0cb89f4834b12cc55c84b515560d9434e89bb126212d455584b315724bc43858a2481af12cc55c84b515560d9401a85cb0d4647445128931034a4d6c06b41a589662ae425a8aab06ca24c48e88a25006a172c351845101af2ac43118abe813b00d40ac81a501be00f404e80d70091069619b84b5011a2aac0ac8007006a1abc0cd81a30d4608f42358ab1095a3a241448bf31806071455f81a513e90a2654784b5155612cc55c80490162017c1f9843b0b160a242318caa847b0cdc25a808d155612cc55c800722f608f41f04337811a2a3c25a8aab09662ae40ac80350d621a8c234846f07ae0f548e88a25066e2afc1a58abd0a4a4afc3f98d3b12610d2e55f84b31572474451280350b96066c296823914d10cde1f6935a851332741be85a519f10236024803d079602745e5817b18f900f600384b5130e263401e889507ca0cda01ec049000e261c1e584b5131a210c259899902b2027401580bf011a0d2c1f983a106f60d942348bcb199a327491f86c9051200f467c839516710d2e00384b5131a0f8c19b43498876017a19bc9810692264a0acc337000e0d440ac8986866f001c02483cb130e0cdc1a5817d18e50d2e04e8186866f0274024817b03022efa0acc09d00922f2c0be8cee800f02740c9836302e601240158035000e0eec250834b15620cdc1a680df07aa0564655434d813a01240158ba90842322c2348159190d0cde1b18007077612841b6834b15622a3c1a6833706fe0d7466c8c3b16510d761b6809d006a16b45e28b330842033c6648c0307e611ac21d85a700bd0d3604e8035179648fc2068cdf014e16b464e837d19f10d2e04e8049006a0efc1e58cb517960f542348c9d247e2a541be8cf90b5a337a003c363013a012401a84b10966001c5718abb07960e845e583d71826128c8ca86910d262b5c528805f18fa48fc21d82f11865001e1b183e306f6121c0b98049006a172c35886ab0966128400383a115722af45608365069632d497d84e510d90d2e024802b096a12cc27486c510da1e2c1cf834b190d001e250836307c60dec2438173013a012401584b509660f54234838d09d20f2c362878b20420e7c003835d17520d34645438d813a00d42e586b10d561a8c5e58c9d247e0a2456d859315bd0d8e04e8049096a12c4565838d15560f2c1b18469158a48fc5e5438d896a01241c68aaa877712c456b83a3953e0d2455d43a180920e361df83cb196901568e8805508950db62598a9d09662ae41a48ad286c70d4425a8aaa86a301241e583c919dd0d2e0039336866f0124015837d0e0907be4308376812302444654159874640d45f740d7977205ec637409da13200d2024cb75006a01245c0808f87224d9a024c03502b22dd45c383c716f6037c5b3809d16021a143ce87b700922d140478b6f01ae115c8e8900516ae16d4070840881af00d4320820916b9027601a815916ea2e1c1e38b7b01be0ef45b58393013a0fac06b845b08aa2d7464a83d7069218e447f85f10c0905665ba8159166a2c020accb75006a05642d68b81170e091c103878b16964084811868507422d9c5bb8b6a82b305640f784b1157507be5588035096a198c55581ef17e60fb20f7c9f50d5e066c0d186a3157e0696169893082b301245a2828b0069012601a804916f62dd40ac8b810b5a19cc5c384b1084e00b427483c7242505660248b7b02b22d9c213833682b32dd40248b7b0966109c0d290f70f161ec40ac8b6f08722ab20d2c4b5077606945b54049809200d42108b6f16ea16ec0478b81072213b42d6863d0d221a4c229832d08760fea047c0350b76037c5b3837d24221e6c3d28b870742) (ReplayFast.packedGroup 6 0x1bbc03941598cb60554096868b02b228ac3b891bd21c10a5624688c700f224dc4c989ff02020a5475d8246852b040415982e1145604ac419872120f61d9414a81568b530b8c2d4448d891a231a249d1791561123649b8adb045e4d5c4df845f8e1628aa0abc22f137d03fe32c86d7039e055c18a8493091a334422f80ff030916a61a081ab0dc617ac68985751766380c667864a8b4715c441f445f891a296c22f91748823191c2084547867a0762250c8f50586273201ec5a300790f766df903086df00dc00e909c86cf0fcc0f2c0370d3600dc36f859f0b4a1bec11c823321e2197c8bb8547006e0fac25086df08aa07942d4818d21c6474409341e586ce0f741b7844118b6010c0f28d1c8a8f01dc02b83eb0942167c0d581ad0316115438283d5199e151c37f470587c201ac22746ffa5de2ac43778d148df700dc1fd46f785aa24c2379c529200d1bbe45f806900ce2212329c6e70ca51aee35d8f6e8da3410c4158e2d16d11b3e278828324f91b367c188d48c130cf40774429836a06b421440ff81fe209c78f43ad875a0fba10cc1790431172630485c88a2f003400a81f3182903268b580c886bf2374487830f128106660188237045e0ff43a490db208e011c02286cf0da2072c00186a1067a133436687030332111c077833504be42ec3778a8707ae0d7c24485168d9b08dc03b86cf0d9a38a2377c11f262d1b363668f1105e23eaa366c37b0d9a3c442a58fb90e961e4c36546d18d9e1b3436886d3879638a2368c6cf04c608dc03b837b07fa1b341ca8cc50da208146e790c51d9e2adc75a46d19c663c5c7da802b156d1b3e11b8c428d9b2cd47f546c997f23d62362cb7913fd0d268cf834884ab064c12a41ed800607b400691148d831c4406246a789363a42286c50d1175125624a87568ca7322432946a1867e0ffa246cbc71b0a1a821efc48d0d4e0f7a35fc691094d1ac635880cf095a3f8c3ab8fe11b32081c76c46b18d561abe00182ec8d57001413146a98fee0bac131437f86fe43a2342d0a30d09106e20d810e8d470894667469587de4bc41f946859a360f2c6d14681849609c40c3426d84da0d7c0c3826f1cbd09b61368f2d04f21c0a136c26d2359100e1378402846b312c13141c385aa08d20afc15f038515862b091a48aab19b42aa423d8d6e08f2338c137277518760d9861c8bab1ad42ea420d85aa0832286c2731121022626a808888371b7420d41bf8a1a06fa2d0c1bb0b41199e21390cc8b8b471c0b185c505f9193e37191da8b5306d42d4463f866225e20e1c1c309fd18f6165895c84bb0ef412e45d58d8217522e6c4ed0b9916de15987c088f316dc606432b88f20caa301c1bb0c0516860d585a08c47188c75184191d29188e2138fd68c0b06ac0dd84fa8c031aa496d45b5a65a227a21ac423086908064c38079040116b636c8b3a8b3b4f0c37189d484030804123459b9c46261a24bc65b0b35125624b8495237d164e5ce86ee83eb132426881f521a1148e93c85228b0f1a54256403d8b3a00f22c1c0cf21b5158603c80371721157626484d30c161d8227ac07903a617fa09dc6fd09ea021c09d8042865b13bc196853a8a5f261c03c8201030d0de622882ec86eb0dd422883788a5b06044c3400784e2001a1e6c3cd130d14469cf87f68a0b36cc9f44371872600bc1b8904e871718e43498bd2809f47f4269838b23f6013c2a944fd806613f2090c0e90b76048227ec003231912f606090aa896b064c6978986896306ac0dd90010bbd0dfe2ba82bc869701e41238107820e25fa153c45b04c509d61b18c0284e709d4139835e84c7098c6b08c3b1efe098c6b087491bee4a7c27483cb00561b1477982a70f1d098e7bf8df7004601641318ef31eb241642748ab6854f026c7ac426386f635841bf826306963d8a131c55d06fe0e0c7b18a891ef907fe13186808383142c277853a82f3014498f817909620144817850b22b207fc151822f051a01448ac902f0962091c0e0812511ea27fc08182a721fa252a153ca07168208c4453417980a24ca4028817909da01441538637160d0a9e153850b007a13548a2832f09da142c153805f13d212ce0f0932489634264817805122b208cc27790fb0962142c0ff82a70c9e355c11880e30066007c8a282a30272089c1c383ef016a0eb426e9265134512c602891590466302a1c5c38b19510706285805103fe0a8c8ac8265205e089c0e08897093f099485a41c18a1613f40e0447584ca0ba2231c079030d10fe338832c88371b6c36b8af281e303c48c04411867e1baa042c1dd010909564168254880f33b41764029865a101c1cc402580520094688440d8006429a1bec43102ca1582123ce711b5e00ac1238d25187639bc1be840c848f399401580590822091c73784ef0b4a14f42848e6706fe1032123c3cb005613a4123878f0136390a1bec38306fa34943a48e6688230dec822840d9ce239946d78e4309d210341e58a76881b13a41a783cb1b5d0a560f588050d5a0a52204c50910f5100631584d5007906962d782712589041e0d2810711ad09566de898680df0acc423806f0bf6064c87e82b30dd2169403693c5054a10040f1828304aa2f3c90b85a700be054c235937e88030acc8749225242d01be15990510dd2100403781351782115a200c2b30066078487e842e80df)) (q (ReplayFast.packedGroup 6 0xf2c77b41319b820f2c762408f9d7627b2017c02f21a6411a01ec03d011e075c219403d8722023c0eb85370dce00d401e93691b12161c0aa408f846e00d409885370c660b8c1708649007a1b9c0f5813f2086023c105878713e9082e01e81ff8c9200d452541eb881a0044098803d05c21924171822f006a14dc52382b30a3207fc12f8a4b055607ac3a1874520f61fcc105820d13a626b438588f8841726ac4fe822918ad07ae105820f00c6239c0f588e2855722ac454889d1132228c10681eb0e9e315a114c9ab03d6273a106c6d5201a419c2b789a683ff1b9c18e813e82ab0124039413fa7a201ca098c23705c60b84324803d006a04c482193d1047201ca098c237226a0b8c324803d006a186c198823900e64e6c8d58a4b0b6a354c6cf84e70d0616bc2ed88030ef20c6c1788d48811f13541eb84ba807b13bc9c390870b4a1b9c83a81ab26d2075c0198035203201cc01e8c59095a28e201ec391081211549838fc2806b00d401e803509da169404791b9186e173484c8fe30326166a01ac5a50a3200d4098813f046e0cdc0aa89052216221c49e88e5056e15c425088050bd641ec4a087ef0daa419a0aac3370c6e04fc165907503524da411b81310b9607fc16182cf145e256c4e685eb17c628cc03991830daa28440aa830f092d07fe19b813f05964da40989135058628844ad8069011e426488041679282018c4684105a4ee040c0828952827f0b2c01a823f019e083401a813f026218ac31b82bd0dea17ac5f184d5047e274484c92b4827f04fc01a823f019e04c431b808f09da14f4169850902ce198c19b88ff169a00140ff41678c6e0b2c047843f0bd603d209fc63709da04fc29e82d30cca4dac276813f0a7a00d411f80cf045207840b3422989da04fc31b8b73026208a209fc1311d4e4adc8988283200504c601a862b0c6e0b2c09f853124ba16f47b282ab05ee08fc1f28131230606cc4d285748263137c5ac8131055d0bde31582cb0c6e1cf4315863705962d6483a81a923050aae31582cb027e00d4298828324b904fe16584ed22ba313414182cb09da457429e8c4d0c6e0b4c29c866526d500d631582cb09da00d4155813f22ba08c4157822f0376130a155cbdd044e28a209fc0350a620bdc09f84ed0b7a3d945ee85551af504fe165853105ee13b4315813f0c6e0aac5e08227228a0cbc25942f78c5618dc16584ed080213541138b12836b0b2c10640f5857a098a01ac6370596023c2769099046208bc17b80f525ce457429e84c30a1206d40dd8a4504520bf401a88ff06fe17ac0ff8b4c806b0b2c01a42298506223207ac08f045e4264165838d064e06ec11482630a6213b40728d370c6e0cbc315808f05960dfc14181e101ea103c1c3835c871b13b4298808f04620bdc11790990c6e4ca41138567002e039419784011a6e105c19b8997071a42640478337071e315437a438f828a1e1c49843378596023c13143278596023c276822d0b022f745f185bd0b6e098a17bc07707fa47e401890db273a2f8a121c987142e090c6de413f8bc62f7409f42cd8b4a30da165c003080900f627690ab188e00f429d42978d260ae214ac4cf048d09c62b7907922a5090e2348cdd00360eca115c5710db21662106c03503870e44131419f8cd2351201ac26309da00d20aec863147203a4024415784620fca099c07315b6231c5398157033e04cc4ff8937007e0b7c8f48a2a826704cc52681c315ae057432e8157033e0d9c1bd803702e62b6c0398a730dba231c0e88305229a1df43b582f704860904515893700da018c01f8b1f093a450a0e1c19f066e055a0cfc133149a01cc53988c715be0b343c28713126e067c0998a4d15be01cc5218a73118e0b343be876b23ca09040e187810e4a055c56d820d01ee08ac49b9001165e28ac481812b106508ae52682cd0efe1ffc2438492841b29cc46382cd0efa1dac8f282410efe1ffc32d8adb0326121c11590b6838724dc106807314e6231c56d80f7038508364ff807314e6231c0998a4d15be290c56d82cd0efa1dac3c287130cb6061c106827123ca067e0cf91a0841b0be42b6415795b6231c0398a731326055c4ff89370202070a0abc993026629340398a7315b6231c618815715be1e1439a90711561055e0398a7315b604cc52688c7132630c43c2873502aa260c36f85eb156247b4243883710b104ce0398133041a0a540ab8ade852b264c4638a7315b641bc558420d826624dc0398a7315b6055c56f86a51562156c36e87810f061d9c3fa907d23b24aec5de89bf158a1ab412082511b9628ac0f4829682af19945e8413380e608fc49b807314e604cc0ab812d15b62d044634157926e055c569820d02b31144978413382ae05645698451126e083439b813306ca06cc09b8b951a51083656d807314e61b744638ac5014620e20acc937145604ac56d807314e61b7446389ff059622d43bf87ff0f021d9c14981591326018c31e415984821d7456f86c502b2497c56b4159891e2ac20abca9515b601cc53986dd118e0744299890d137e2b146e581e9041a24da039c157091a264c14a82e3118e24dc1ee86e715b60c9c2b880a100e64e1456f90750356018c9848a9508be2934187815915a61cdc40589e108a20e3c6b8445f8d66117a039c21b052a16a4515821b05c624dc6898bfd00ee) (ReplayFast.packedGroup 6 0x5864988a6913ea4a5c558414b80f2091c07fc1050c6103ae22c8262815f00cc27a40ab85561154328855d23621d82040c23721d10006001800080a72ac44988103130d000604080ab0bd6014c22b938900022c6c00080ab010217ac0298457271202bc34886930462458a057c081015617ac0298457026e4b443fb921507ca0e14075919302960952000c081015617ac0298457242a0e1406780af010202ac0299215070a17ac22b823b1656071430a821f0bda4b449c487f703c20a0c1f280eb0002033c07f82550102464c96880ab0bd6014c22b93890fee48541f2838501d6052c0d58603052a4f54558414b81024b4405585eb0fee000422793d5048503fe65d8693094a158c0b68443087612140b48da680a7020496880eb0156179c2f585ed019e08ec14180530a82098c354891d122a24e482885291966454487f8ef10415014e055828301024b442f580cf07ca03fc1cc934500a61aa207fc035015503ae14580ab800602043398001019e02fc96880ab01d60dec1f2869b01fe070c662814b279a05848f8929b033e04c61038130833f0f94238823101a2033c9a28431261e0e620b0ca6b1dda356448f8dee8297033c05f8f6f02963bdc6fe891f1acd052e0678ee10aca1f9c3c981278d96420c68740ff810202ac968907681d702ac04092d1019e08ec2a080eb04c624743fb8915196614a41b983d51f1a33d2075c45b015702040758c58810308dc00080cf01fe049c541808107ca29a42ad891b14be01a4541897514d2126c7564081824e03fc54186d5123600044ba8081019e02fc1188161126a052c53889b5015615bc2cb92270ff21fbc0f48203040a41ec7508d1f04e20884092802b0a9e0efc70e88f682c329c44da80ab0daa033c001814b1ace37f4913820704e20efc534414b8ab629a2093c231024e03fc4a086a50f061fd43be907b0f0a1ebc0008fcb05aa033c4e286f310e22a941f28ad120662b0462b839b025f081c68a412781fe00047e58127025e0b5446e8931062a07aa097d2d30b2a15bc2b88529046226f41f289b8824f03fc0008fcb0ab624c416a812707ca2a3c37982311375049e07f80010ab624c4352877d20f60b540408fcb019e261c55583150ade01d411889bb21de315c5128207025d020607f80011f9641dc0408127123624fc29385950ab624c2093c0ff0002020436a812712ea2a04293814b07ca29c4534856f07a2156c24d8a7d0b221fc43ff93bd24be28f20a5ca810a4e033c11d854114be01a412c4127800203fc04090771f9608ec95e87830fea049c03a92d30a52156c7dd83e521b1049e7e59077257a15c409382311385049e83b8878810341dc4d08a8315e221e404040ff847629fc0008fcb047600044ce8aef127a0b547bd877f0ffe1df43b587850ef61cd43c08725017e03fc573814b1542049c0348c5d15ca0a1c517866f05be41448de8a52829708ec05f893d000226745778f7b0f0a1dec3bf87ff0e6a03fc57383e5157a052c92f8a528297126c7bd877f0ffe1e1439a83150bb221cc1e2823104cd04be16f8d58824f08ec49e8aa100d20b54000899d038e033c57685410a5622c41d08d650b9603dc09740ad9ace067c687404f943e0c2447d400185ee000c0028001015a033c06681731eba3564093804f0a7d049e6f780bf1eb64f54678932a809f02b46f780f7046e04947af83cb024d000605680cf019a05cc05f80050296000c6f7800127aa098c15b853e800300d400087090f2a3d846ac80231ebe139c027834f1eaa30bc1c08f58809f3d7c7b084e700fe09743dd839f0a063da47ab804f1eb103864e88ab0815b038406781e103a62154118828f08b60adc22a8479015a34741408b2f034e05843228a55141e03c2147c0030d55038611b80e1070a0e1c9a28003051600fc32886b081c303840a5c391270e1aaa070c0cf03c208dc0e98855046208ec1cc80e108ae000c140803f02962ef482886eb015a0df452a40e18c361144171831d03a6033c1188005064e0f940f080cd10aa05cc13280bf000617ec14586bb27aa47c409f907f243a14fc218828f12f601ec0708e631bfd038601180930e021d641e58f231eee0bc40704327819e000c964431d83a603ac85f925f094503ae00180ea863717846bc40eb8dbe17ac02b88530722115406680d1038a015c02f86650cc600740758e2d268a469a075c0eb03c2177c14642e385c60bde001803f23810b8e00280f71262114411b80030502344c5de82e3024a2cbc51142e3a75a049a169c0d1019a025c8e5414b8722114409c814b024a08dc3fb80f7046e4a6c169823b05c62a0401f841a85c708ec949810f258d0b4e11d893f0a4e24f20a5c12501ee08dc11d89310e76285c0a587250f0218fc53442b7822e03341f5811d09610abe1b18d9285570dcc09c92530085099e11d893d13822b3457781cf0fa247aa080c9310202261a12fc46d082908d611d8931136e29742d18a9084474f5471582090d09049e11d89310e76052c3928781044629a208ec53f08aa08dc09c811d0946049c01f411d8a7e1154220836d08b6047478e422982364064967845681c3038413340cb85320cf419f80ca841f364c9988556841b05cc51f41f7885607da105c5ef0d261a441bb41eb893618020ebc2631da208d431086d282ab0f2c8d9413f9ba6)))) (q (q (q (ReplayFast.packedGroup 6 0xf3202ec37b27020062025c04b06f642647da816d026235d470480231f6603dc780807d0a960f2c5f286cb1b4a00141cf841d0f16030c02e867b203a020c06e8184809704c47d991731c123c042a5807d03ba42647da816d1aea03dc63b83cb00963e7c2e185fb1e5a3e9c2d784db1f1e00643658da506ae1e2c2b5867b0cea1f4c280819a8097008c20f81550186017420f88130f1e416c3c583cb02da3c0403e8b990cd242b41088f071f3500b603b8f5d1f66061c81d878f20b61e54384878b0eb2407421584eb005a00c40b580031c122cd47cf804b0df205bc33d86751e0239cc1249205042e19a48318f2d05e602840bb8571034a2bec0cb814082df5004780407780ee061a079c0010e2d01de0b5903b058e3e7c3c58f2d2042171c079800107fa01dc3a48ecb06f6164c7c7416d89ce3eca0b5c4231c120c8c7d94131966a3e9a076cabf01da230a08ed0e9057a42e425c41138726098a083c107022308ec87341079b360e4c119802104c503b6958882e81a3426c36640c18182456a067c297019b46942ee40bf9492093a058cd7f07063efa057c45704c502ae00083a507e24192044cc4d10890206000823e805300a41258f4080eb2cd469540298e72061a009c5a519f500160158af4800303440668013000a493c02184ad000202bc87e4005802601d411d8005082208c406880cd046e000401480ed01020fac1bc8324810301d406880130476001420880cd00520cac2b480bf0c9208dc06783e507ae27444988abd151e2104034852925063682014c23700020014172801300ea08ec208823101a2033401483e508aa47448b083db01dd00a603a823700020014665802913a22ac41698aa680530fac05f8075000a18d411b8001002608ec20880d109e602ac470818f068a00a2002c0bf00ea08c406880cd046e000408382bd122e1704307808107ca114404780890c7202c45f08113082600144e88f750221001608380130009044e05f8001046e041c15e823100ea022431c8013122e020404783e5085e4a240d985a10222001600284ac822323c45248aa68163022435a807501020f9411b8001020e245c15e8231002602c4217935525120c040d985a1094623c2058c075017e02042288413011218e435a8237020e000404780cd015e2722044c075010202fc1c883e5000208dc08382bd0c1e08c4009823b0c9a13149924081817e000411b8107057a034406685c10462022404082af222212e409882fb0671020611b8001020e245c04089d107d602fc15e860f01a203342e080750462004c256811d13be37b2044c2370002041c48b808113a20fac05f82bd0c1e01d435c86430162044422a4081800208dc08383eb017e01d406783d50112190c040408987d60f5c05f8001046e041c15e860f00ea03440668089022504c603a8001046e041c15e80d1019a044e97e8042820f004c000810704020b4c8e04107a7aa03340098001015e4ad205fc0750462034400982370002033c11d86eb27a61194874810707ca02fc7b7929b23e24f54238937b09fe04c205fc10706f6000411b90e900ea11949e980cf047602fc55e903f1bf6359482592d900fa3bd2083c001046e43a403a846527a608c4067823b1e8a4a6c11a8d6500d224c203ac10700ea004c35e41078226000411b8013020e0d140b78075006a033c0b5847f19660fa41f584a9198105ae009823700020f940cf93a507d1041e03a8035019e3b2403a8035019e4a3c0009345073242640838186822701d401a823101a2033400982370002033c0218113268a18741cc8cb3124e11fc84c86c882270344066804300ea00d400982370002033c278811302d60d14764416b85fa0c0c27b829b2171044e06880cd00ea00d400982370002033c17290df057a0bf41a292dc80eb000406680af00ea012400992b480eb03440098237000208ec56d8655011e15c40b5861f02da044c03a416d8cfe448c0c141138226277c014411382d6044c014416b846e29ca089c51904762b6c32a8571046e00040478013019e044c93a87850f5e05ac1f2839915620d542ad8ff7158d05ae28c816b046203440668013046e0004067823b152e19441728cd709c60d642698165092232cc54d416b82d603440c98f250026128a0b5c23727a200040098183005105a6269850b24f503d61a2818681570f941da40818b0a283448b4029800205b2009c00101564f4c05580810c8218bc36f80cf01ea135400980290d32198c92084ae80531a441e3802902fd03d60408037000201e4055816b046e03d407f8c55030e12949aa8a6a81eb020401b80010dbe08dc34c866513a229ac29740ab800208dc05590e9007e00040a540ab8102178c2f480f517ba1b1c36f803f046e000411d80cd01a200d49cf814b057a17045f980ab08a205a426f92c3279a4d4c2524169857a1b1c92e850f0b6d03d604085e30dbe00fc11b8001019a034401a80f500be198c33286bf09f6052c15e905127460f9426389d1122d03d6307862d01e902060b4806d192e05a40008080833f0ec41d984cb1a7d05a60008169029608dc000816905da2b5440c816d81fe118a0b4c2370002033c0e99053003a08c401f80cd0d36486c1b493d305ca101c9c186df06de19942ea80ef22c211541f281611852122468a8f8d040e02bc62a82790739) (ReplayFast.packedGroup 6 0x93e113808081ab4b0c06a424d8b12119a124c0372349091603882e8800300047e8406580020192076c00101d902fe00080be82cf00040b3424380020eb211fc001085101ce000807282670004099423b8002151a11bc00106cd08d600086948463000429142218002455210ec00124b5083600086ee84170004160420180020bd20f7c00109850106000804083d700046db41e5800216fa0d7c001035d07760008a6483b7000445a41d9800213620e9c001164d0746000884a839300049da41c7800222020e2c00110f906de0008342834f000495441a5800243aa05ec0010179068600081d8833b0004452419b8002229a0cbc0011165063e000889a830b0004460417f8002224a0bac001119105be00088cc82db0004461416b800222b20a2c0011141050600088868263000444441218002225207cc001115d037e00088b681bb000445c40db80020fba06bc001118903263078948818b036c07c8f3f1dce19a46f140a7840e3b32052c00704120012035cc3700d501ee0f1806b83823b6a030cccf234d00b6145811e80133d7c3348dee800b34446bb8323000a00240c38b8309fa4f5c6bc4009800a10ac0168d78800b35c4002800900c201ec012800709ca34440528187085610846bc8d6f09e20e2c2dd80a700d635dc61493931ada01fc06440a58066402c6b7841f213235e2030c009000a35646b980611af202942138419030e04846b740a59ab2001400480611af242646888025000e13946b98be90f2a1c241e4802b1a5e483c6a340619ae6009400384e51a221884212885f0f221fb40308d512686061c697827712a100260028025000e13946888265014a0a0414181871af210ac06284ad1ae634bc1e4835300121eea062cd59004a001c6bc862104ca19cc5fe80c515c20c6a052c1e303c2001403d80a51ade406468880d71ada01fc1df80a51ade009400384e5030e077c2138d730716029c9c980c91aed035e0528d6f01ae061c0ef84270b7635cc1c5806a81af02946b7828b1af210945eb8d72814b107c2108d790516061a03dcd11264e2ac2002cd59000a061c03d80d70516029206bc005030e4d0c6a8807b006600fc6ac918d023e35bc07180d71af213c415c856120564da433c40d7804a001c310826b11de0b0c12640a5804a001c6bc8621030e00cc052901f1aa209ac4ff40a59a2200ac012800709ca09941408d510b5e482c70a87fd06f602943d8845517da35ba03dc005030e00cc01f8173004a001c2728d1101ae35e420f84251ade35cc8c680a50312062c9fe842d231601ec1cf83bf094611a46b640d78262001601f8d5901ee43f40028421085635bc6bc85bb01e213c436785ef08ee2f0449a400581ee064c01f81731ab2009400384e5000a35e43678d5101b209a406e9126800b03dc6ac827713fe356401280070c42172c0ef8add1ab23444012800726d2265c128806f15b6351c0028d7680d737e403540a786f600640538439002e07ba064c5490f161e3c811905b074e2f9c22e893a814b0dec5ef8018804b00042d281b71ae10016270854b03ba14a428f81410b1e163429484e10a962c5400285af0b6216cc6bc80d7102a42640c3802501b202941e5841d22661a32052c5af1af242640c38269048a356401690ac800b354429484e10a3201f42a580df03da34e423d802b0d9610741cf80050f16195c0e4901d042e481410e80c90149037e29484e100fa152c6ac8205079600ac06f86cb083a0e7c3a8878b0eda40745ea9204828343b43654131a132061a06fc3cb09c214a42c686cb000a20145a340cf8d0a12d2062c03f02e902ae30c867680ef1b841f183e680e308e452f8001066201dc15980ab00e22304493898100c60314388878306660cec1888d3505be27ba055c0011182249c031807705660cc406782ed03ca2a940558e12819f0004460892700c601dc15982df154620bc055c0a1046626e203bc3310156186c36d8915000223041fc8927116a018c03b8838818b26040628a8e81570004460800103a2033c551892703ca0b540318aa51c261b5c05540cf9546033c06f85a5124e26044f782d510a62a540ce8aa481bf0994198915f0695033e198860f122a186407540c3907202ae19d8077834245a2032c36708b5012e18182fd05062eea01dc92705b62a8a016c4211ade07c46b8400780ee3eb40258f5d1f6638241e580010006001c0858fb50af600b2003cfb31c120f2c0158d75000e4a3c00c83811f320264384806724a1001e7048d751f6631dc00380391e01001e704800700fa3c02003c187006638240258f5d1f661b2c3c580071d9600ec0ed8003079600ac274839f041a1bb2003c04b1eba000c03b8fad000e4224264804d205a14fc03c4007815635d47048f0100fa012c7ae81ed1e5a000c03b8fad1f6631dc0c380071f6a12bc006803906f64a3c00c864115ee033a01cc07d079613a401c839e800f061c06c83cb0b9610ac003868102aa01947e040ab80963d740018fb31c120f2c8fc9273005a3ed203bcfb31c1201dc7da8be51e0101de03b818700962e0c7ae4077890e03dc0c38e091f6601dc7d6409989d21e543d487e90d960dec055404b9f4e030c000804b07e6366c04c8d748097012c0c380c3072635d40a2893081bb037c00c40c39f660f2c704408380020fca03bc7e50326)) (q (ReplayFast.packedGroup 6 0x8e403780cf00e228340588019017a2e9a067c23905c901be11c82e500de009c00a857d0dca423c25c40c186661e143898877211a05b2037c003002a0f8c2d29135048a0f54975401b80e223fa00ac06f0006006c11980a7076a003c00a8c06814f13442658c70803708e40378003033e006c00783b50cd64a0417682e50dca06c426084f326e1006e03780030182067c2c584af214e079c26484cb099a0ed400a801b0472497c74082ed05ca0984372860f26e20ac41ba8a4921fa0d1400280070032029c1038eb11b4a370a060c0fb039501be03783b31e6e01bc119926f0af101be0608579278a169411c925f0466041c082806f0b4e41dc2bc8351004e12b484c80cf03a60292037c06f07320faa083c1fb10ce07e2082c0c10b4a497c11c81070af229a49e2885b020a29ac01f93a6820f03042d2823324be15e44fd929b27aa04fc9e285a726f611a41338289047a003400a83b50a8a132c0f38265209604441e58df11bea041c6ee41119ece3ddc791810789f2146a060c0590182026a082c58b1dda37bc7af89fb27b9030611c925f0466169408285a7226a0e4c01880c1020e2fac3fb811102273bc48234107a26a0dec0838e03183e267c256858b1cf6381c77f91671f5d03060838a6b0182380c0eb8610818300c45f591f709e2044c33191af01821fdc42e90d11de2369a089c1071225041689a8393020e01d425684951f4a3f8c53540fb89963cdc1da40f1a2c64f2c0fc40eb957e20bc0b640e586c20b7419c40d3849a08b205ec9310d0e29a40b68ac1004e0b6455f406580ca0fac8478270816f0a1459782ba815b02dc2f940ab800a001c7ad8fb1030e11147ce409d807a020204dc02b0133044c89a402b9ace343c27491f11a8a02746b481b5013202ac210842704c6357c6b1802b024e0dec42d843901d621840df83ec805700ac274809a815702646878d450a9602746b481b51aca01f427491f11026307485680ad02aa1e2c3c7858f02f605dc0be901d20b6085c10880a10cb640da04dc78f0136001204ccd0f013a35a40da84e923e202ac3c5812710b602f4131874d070202646ae40ab848e02746b48d0f1a8a01f480e80aa817b091c04e8d691a8a343c03e80ab92ee0bbc57e8d4f241a001204ecd4523e202ac04e82468157343c0fb8004813b4d0c6a784030009025606980ab05ba4144129813922ca02f41c2839123a208e406d8095013a03942568e2a81cb075407881e101720ca205ec239046902ae069813905ba459482893610c3202ac374931d03aa17c406d823502a61ae41b2929101e202d405e818c8157034c30c81390fae02ac16e823901b60274256868504124f52069c239010502ae11c8095926204e430c809502da036c04180630e6e4acc3eb80aa817b03c4216918a81572ac409c82dd22ca414435993890502001405581d501e20632055c673130e40244c4409582da2b0404a8083013b1b8c16e93c306ca275404e80aa812b24c455e8027157e23f45554077830e04640024075806e1942039c355226d017e29286d900be1fec4079323257d017e38a872b076d009e01b802700be0fec6898bfd007a055c040405f8006009e03b805f006e2f345238bbb067a258465c80570cc21a6c36f8e030276009c03b823900be00dc52380570de2486c34d809500e602f41fb8d1513e901ce01b805f00ae291c3788bcd1972433c03b823900e6025403c8074812b00dc64b8027006e017c523807712c216ac11c8bcd1972433c02b86f11776486c34d8673012a02f652281ae812b0cf44b0922b03120ee4915833d06d205cc662807312c20cc430d822f03f202f484483cf012a122449880630289025602c80e501a6280418f877910064ab404a85da81a7404c0698c1a81cb0a7420f82071da9034e01187de804f00dc02f8bcd148e01dc4b0869b1972433c2d5823900e600a403c8a49270605cc1fb8cc506f619cc06d83cf131600cc08f80d301ca009c2448085843a24c2013c5cf01f6107c0138085077e4522042cdc71bae021470f40fb883e3e541378f3881cb345c85490131b0d01de02f8037179a32e45238bbb00ae199490d83ff01ca01dc07d81051236037c53480631a29041608e81051a2a0582082c063043a04140cb411d9262243c082c305185103ee4fa819b023a3452072c03700be2f345238bbb07fe0b9465c90cf0d360204072810501b6000407d93b3026634ac01481a38336047603188f4820b00dc040805f179a291c5dd80570de20b9432f838512e1039601b8c9680bf00dc11b8c96806f00d42f485eb03ce1b7c02f85e3002200cc01b8641034608c434c8663082a0a543118209019d00de02f80371fc6166a02fc05f0bc617a45e787e301b5017e348846107da098c08e86df0d22017c30580e507da12e42f5803700f208c411781fb020a3a741028e3c823b17ac34886df01ca0fb4230811d04c5071603c81c5030d08c62f589ff04fe17ac01b823084ff08e4039423194e6264c03c827f126d06b60d68230852f4dbc0c7402d806600b2147c4ef1f1909261248b90847b1b1c11e42879076434213bc2b3085d09c61f183c084d74d0c51b42698c2e2c4a133c5a7069909769588e12811b023463642558c1a1a7a06cc5b90cda1372043c4692092499426b843d1762021c29f9016818b449c08680d90189) (ReplayFast.packedGroup 6 0x37c48d81cd00c61ca4389877b22ae279c159893514e243f44358ea122ca28f4099881714fa29a404080dd07560ea403a405f9506196c08886d514d24a0c2ad85970d121ab421a401d81be00740e6891a803b29cc54080df0222017c1bd814d1236018c1cb82db02ea026c53d836507fe001400e880d0e521c4c1d1814e803b246c06f806302a20b6c1cb88fd12ea051429386250c4e17442fe8a83063e00743ba835b1b01053648d8a731502037c0318103029a066639386c114d105d606f891b11fa29c206ec69d0712345202fc111226a05d48ce805f01ba298c033825880bf037c83b8a5f00be246a0cbc12d020605220bfc33f0c1105f60d680a8827f265446d817f036a0e5c4c841318006026a08dc0211a810466286811880df01bc4b0407180e20b6c0a0411983be025a089c1d52786276a085cec3060503e635387f91036452a06ac1630095033e225821523a1030e85c80351b11025e04b80c31415025e04b80f912a627d408c819b0a86033a061c0c3004e035204bc0c30566025a07cc0c305664da406ac5d711e9030e08c819b01aa030c47a822f01f1030e0cd811913ca1b7447a8063018503e64d480a10e1646844e6871305c21fe42d68a08812f279404b88f481ab02640d1802a819f08bc4d4409783364a84031809a810708bc09e4059812e00cc08d4041807a4672010c021226900c61ed929880430084020810b01310086020810b00b2008401883fd02250086205802080b32fac020402180822fac020810b00620e4c8fb805907fa20d40108bdb2615011604182c3027d008602c822f07fa0084256804480e304c416180f8808b0e4c0188041021613c484c91f700b200d41fe87491e6e011476c82051fc10116243819301aa122c243899f0bca194c85c8255008a01c202cc041072600c4085823f23ee13c41fe8081006a06342c082870a2101161d480ea80830e4c0188041047e01641fe804504fe383c0c6404580623cdc3a4839300820ff40be8045051a0fd422481e3047e01640678a2d015d033e646912b182a154435b8057031a17c42568e231325011679b874907fa05f41c98031008201640228447126e175c0574045836a143406788ef033a272c0cb870b1b9626fa020c05902fa00c41c981cb0006132c26683fd07fe1d2479b90470d42010449b8199067a09fc023804505d2075c95586c703ba07ac0c941dd84fe24dc1c981dd03d71bf41f08a4b032d07769f1896a83af13ec19a80ef24be490c25588230ba5073e13c81d680b305f4018839300924f4402c81cb099a160c988804080b305f41c993d10b8600c402c83fd1e6e3f540674059a356016404d827327a228c40ef913f26664c0c50481cf056905f69a1803107260ff43a4858301e600bc1e1904720023fec00181e31de205f49b485f11092075435b844d015e0d6451c8a2c82fb05dc0be939f0d51075e7308c551b5a439472041cf8c42066208ec0630239070610d80808187073c06140d79262018c06b4015802a093a035c01500d501ee00a807a8003005400041bf802a090a0dec015082106d600a8ada826700540994199802a06620d8c015046906be00a832c833f00540e04197802a082a0cac0150401063600a81ee831300540f5417d802a1eb20bbc01503b905d600a8a6082df005431f4161802a0b9a0adc015250d055e00a815a82ab00549714145802a4a4a0a1c0150dd504fe00a8942827700544ce4127802a24f208ec01502dd046600a8a068223005453f4107802a241a082c0151381036e00a8aec8107005451a4081802a020201bc4f10d2604141978691006e020c21b803f022212dc22b4083802a036c0838dcb010600d40828693006e03340018283051602040dc85f1106a3cdc0888bb104c604247688a2d040a3db428e4107820e0464001803e8233041c3498691037a087c088c015194a036a083c693006e0334082c01507ae036a06ac6e301a9031e00a8ab115b62b1c0a180c702e903ee00a92e70ae5027600a809c81e3005404140ed802a24c44a0855b127903ae00a80da819f25ec15440bd89e242cc2f7802709e202f414191068183005448e40bda16617d2058c3d50a0901d60f081e304fa1372038c47d091501961e583bf1da501766d983c680370cbc06680272649005602e8003047201741768239002a019402e89d1003618d42cf86e5176a30a4013800312dd006e00d8065847224c410e8a6903b224c402e82b300ca0bb406089f50626009c560406594d224c402e807505be019455f816d07c60b64038407580ba29a40ec893105660bac0138a2523362b0202ec23900b901be14190e080bb0174037893100ea0874015407580de1bdc534406f802a3dbc00a806f0b4a3e32037c20900ba005468a4065955605b455f80a305ae03aa02ec239226a0f8c1c9839500b208cc02e8a6900ca01d4361816d04ba2b02032c23900ba08cc89a83e300b229a497c80ec80bb44d41c9801b802a1e1a00ccdc5077a373200ac5a5002a00641f191350af201bc2d3801b196601741198065016203c42568c95004e114a058cd05016228342964065802a0f8c2be913500de32cc0328271248e11548008195089d006e11c80150b4e0f8c0388019226a15e4547801b27aa08cc078401b802a0f8c00d406f87aa005200cc003002a16941ea83e3226a))) (q (q (ReplayFast.packedGroup 6 0x9c9b4822f0dce41d40d4804b00be01bc04788dd012304ec090870b12b5023e13f86e720ea06a40378021011e0d7c4a080a5093212b47ad408f8042023c145820f0ca20d445dd800309020d1c69e8ede811f040c0c38247058628cc1878a10810f036c16d812680bf024401389c5137623940488081004e1b9c04e81050ab6017c0ea9369263a0b8404b808713620df41868021159d021e12d88f280bf0204048818f00c60414013894700be021c04780970d6606244d782c30135024604889c2813b024404e89c2813f4c7404b4091852e0242043c173138a021c02f4091820a1b64293808111ca0b6c04d809105ba025c0a889be812323940c789af039a048a047c9b1061e251a045c17d12e602a2043c9c5062e251a03fcd430412080c771407381421d5483d87130fde4684115893e80b300f40408087044a01fc03981a100b1021e01e80811b9603aa03fc07f00e600f401a83911c1e020485a92af031901fe1c3803d010214c471f8391072a08bc039803500fe009c07580010176021c03c821902f2154a043c22f00fe030c075869d00e600d40198e0f126a183c28b8091037e02d47b292650b9101fe03985350d1d01ce01a8073023207841c880c3070e01fc08c9141026501fe9ad934b13c204dc5be4073872200d408c8387088e450401e808f04c500fe283860502d1000e0048003056601cc01f828b0b3900fe03980030566027c1b884ad249e062c9b48457007e0424485822f086201fc022c04505b60b14083407f8ab63502039c003126a000c159800900e612b40c5924f010231a40218117094625ec04590992686078c04383af08de184c0fa84dc80e7009c83b403f8012414409c80b701ce167425681170a7e02e407540038012000c1b8800901ee00ac01f8027095a128c9b48081003a497c634853f02ce049436b810f1262243c18489fa807f002414080f106e2002403f8081213201cc01f805700660e141144073805612b4634853f015e059c09c807280ff027c1b880092132167425684a3249e062c057807f1ede03ac1ec83ab0ab101fe0579051014600ac75f807f040e3e247c38f2108063bd203fcec51d6e3abc2018ec680fb0e7c03e807f1ddd028e1178430813f0e44078409384ea4de41164089804e12b2004c0930011021616893690b0901e6015850327aa035a004c021210e132c2648033245601e49a1811f01c6002404081fd03aa295405f8521010a0acc9b48089121102160198079010207542ff809f210e132491581fd2686426404b80f700420214051828f1a2a12241378207193d028e498816d043a45c48d04085800a30a404240098066047c071826b268601e48c69099012e03dc1178277003a076400486af05ca009c09980c9124a4ecc19985f90f021d8c212827a801305cc01f89251eae00247764099862e0292049c38501e101a6145809680cf019c034814080ef0dec078407380da020410d817305d6026401580771ebe37bc7768023042e01f43a587070126018c039407780da0bac04c801d0626025c18482eb0dae01b40ed87810ece0204339802b034a07840f18075177a095c12081e9052205ac031890480eb243c03181c880e719cc076406d803e01b406081c7122a14a489a919d26c501b622d801f80e60074164809700da24e43fb801f056601d480091652132057203ac073003a0b2404b806d0fee007c15980f30102045c08a80b30a7e04d44bd808b2686078c0fa8831104901ce00e82c9012e007c22b406d803a0b2404b801f08ae007416480970fee0acc87e9165127201b400f81e30bde45040ef401f856601b43fb9051003e050c067934303c6064c1a4857f01d5007e828825308962dc41b5934303c2064c00f938b23e9011e0018096805b06e43c3401d81e200740398111003a00b402380df14e2028c03a81b71236018c8d091370e1e1c341aa87250e5e04cc24c819702063f2453d8a3d13c24d6c92f81b325220bf203ac1b701be114448d813314f6018c8d0916d032d011e016817301be011c48d886900c601d4933807680eb009c00e4073804e2a0a02fc6d50ab6126c07c404781be011c031891a808f007401681b701be04cc48d8103008e286c49a812b0332051a023c0271506011c0ac8a7a808f040c24c81b7032e1c8439187b90f7e1cbc1ef8fc914fa19bc51e402d81e200744ba802701be246c031802d254e026c1ff82e5000a25bc0b1804701020bf414c8dca808f037c0e6811114e2279c89b870f06aa1c949a5915714f500b606f891b039a018c088801d00be00b453889e7226e1c3c1aa87250292049409689e114f500b64ba8073022e045400e80b9005a0e4c1ff904724e642643288047025100b6039801d004e2a0c06f891b00c600b484c879e805b037c48d8063000a25d408a801d004e2a0c0888391000600b4140809b1776447449a9229147a29a4178855b1a9501ce00e891b01be018c099807301ba04c2039c05f003a25d406f891b00c6114487e8d2d0712278202fc01d12ea246c06f80630266073408880f700be43f439b89e100e629c202fc0f714f601d440d87f90ed2246c0968265003a009c06f81cd00c603f406e915701361c841ff82df0f72001450d805f05260c6430340dd803a25d406f891b00c624d487e8b2f082600841418d2a80eb00744ba80271506) (ReplayFast.packedGroup 6 0x4f6a027cd09044601e44c380a5030234f2026c11b014a242c022c68300fd010e1bd809b048e3afc0bd8091021900ce08d890b0ab60422016c0450066026a00fc08f0033007c00a802d0032002484c8650803300b400f8027002a010c00c85c5238e02a45dd4019803e00b40138015003a070400c804c808700b4010801f004e005402185c324be129c24580cf009e42cc054404f84e602aa021c0d101a500b6010801f004e005402e801d038200b403480750ca22eec001808909622f04026804f014900b60e0801d00ba01b400a801f0042009c01680d5018643f40218451009a0b54052804f126e014c30780810559014e059841327dd01361bd809b009a001a021c021002a19449cf808100460632016c1c1003a005400f8021004e0dec016925f013a129c1118052805b02d405c80a5000d007e016801f002a026c0ec8042812f06e435d402d805a006400a802100563f2c021c043003900b6016809680630994018402984ca00a205bc21b016d018604b821b00c1024e10d81d0807f099401f405f8126017a004c2650011027604e8096810b099404240d581aa025a037c06f012d025604a80968037099400d40d984ca47da03dc07b012d035e132834a81a7099407a40d184ca03fa067c2650295033613286d0819709f404b40c9812e095c02f40c780be0a1c04b40c380be4abc04b40c184ca3f7205fc265121102ce14680968163099416840ada6c2025a054c2652649029e10d92f48117086c132912081130bfc02f4083a142017a040c283012d01d6140809680db078c04b405d83c2025a02dc117012d015610d81f8805b008400e805500da00b202ac01503b200740158043808605ba026c167061201d2021c1a510f200ce08e8126805b03443fb82d505ae00b405240238732443c89680b10159001e6f780231bde3bb40038f5f13f6085c2708b1c805b0c1c46f92e912210066164801c802b03c4002c021008e099401680150066002447990fd0086001432084f10492016c7ec82e8800b010c016804704ca00cc004801508ee0cf4479833f000a20ac55792ef045e06541eb80191561010e016804704ca00cc004801508ee064c522833f067a18a49ab8457008607c400d908123a1010e021822707760cac02a4043999e153490d924e8067005419f802d008e09941cc80330492020c00d403384ca0cf4018839900860132018c033023e17fc1178030809b0e6419f833d04ca23cc52291cf000a13ec07284d70105010e1178cce805317d401385f6802b011c1328043001200b452290fd03260de404082e50d5e332c3238133002a45fc20992ee802b020400a81ed03e612fc430802880870e6402180eb12e60f6c0c64043873200b42f98ccf01524ecc84c908901d606c426681b902ba0382016c02d008e099402680430c8213c40f8822f05d22d4c8b08456808701340238265005a0024021800500ba0b8413f904325dd0176023804304ca00b4004800505d2115c7ee80ce809b011c132802d00121abc01380ff24ce061a024c265030500c64b98220805b013419e802d008e099402440199f1a04bc00c402d805a02241cc804d067e00b4021804704ca0ba404591f7001a0174559803080bb13c4241803700b9022e0238043005a0134132833f067a001404580a70166486c92180ef12e60652059cbd90615029e0238043030e2b3c23d8100811708bc026400584da0014125870304f23d3c71b4005800a081c75c8ece805b011c132804d067a00b4024c22f011500b61cc804704ca013419f8043014e0b84013822f1d9201248fb8011200600b4814813d003500b613280eb005a253a024c04904fd029e0238043009a0cfc13282e924aa0994764830b251a0124559808d9c4604fa026c01d0086011c13282b305da009c000839906aa3b24189831102b6069c1e9898e80870dec0238265011a02fc004823b00860cfc060804d0c520a7c11780a70186490c701855f0992079c00780110c9e079429080b30179030e13280430182002411d8629053e0b8411780a705420cfc06184a708d6054a061c15f22621bf418580bd830e30a408040b38496073c381404d81820cfc11d86410572213c348804d0166162422b81fd22c2005c2dd825e8167190417440438476099400a808105ca089414f81f300861abc01381bd094e11cc06940a9873242040f6804704ca1abc525863b00350236023826501520cfc31482e1011a47dc006822f259a0332046c0a9008e099431482e1053e0a8405f80090d36054c2e1830b000a023452b81c4815307b40238265017e00240548641004e4b0404681328153099400482b3018607c405e8819003a02a405940c384ca1a6c13692c1011a2b7429381b48183032c112822702fd02fe1cc8ccf045e0e642f9829f21021a8c28a81ed0d5e2e8c02382650476010c52591f709e21184007801101b234dc0b840ada21e02b205dc1b505f2031a05cc1d3016902de3738350816b0014736802a816706d47e5816f10f22b72030c08103aa4da400184570322059403040578682015c95240a98cce061a032c15700b2058200cc0650031014e534898700a6091c0c38315057d028e8cb86968097012c04b40a1812e00f4025406185ba018204ec25110d606cc17e408f845e017a030c06126c1018e89a8927030a018c16a802a8097)) (q (ReplayFast.packedGroup 5 0x91a002c005003a00040108003001200ac033806280130084001800100ee00248af82cf01620214013804111ae0264552400980ee000c0008009000a00ea004c063003900160508003800200540098041233a00d40e083ff270e011c07d937700be009c90f8509010606ec522930d2282012410680248003000c01a800b0002127c001400180120004002800b0006016428c808f033e01d441a800c8017002c000800300ca001402c811909de4dcc5b28011007e2e3c03581b30356042a006c08700e201cc2058092801700240028003000201640cf82cd02320e44005809500f6015c8a090fd095a0232005c19f02320fd471240098002070c0014005800a000c24f8003006a00140008059023213bc0cf806526e60554008818d171e06ec03540058006000402c8009001601b402e82cd02aa2d940e080c7031a05dc28487f7037603a4002400b8006000402c819e8013000c01a800100b20464036805d033e0b340aa8b650382031c0c6850901921fdc5a481bb000b3f0c05740018002000c01e80030722000c000804726e60044007819f067e06bc277938702ae0b34165847514b24c5c558896527063f8a000c003270e000c16582b3008e1abc3248a47001607fc0f680c100024f4405d40038042006400b81d5001a000c00480308007006400b81d5001a027c02d8005011e17c435b801b0006018422b900127da21247fd836b0ce2113c33e82128037006400b809f000a4f0c006805b00da01a403a8023073220d402680af06ca03aa00bc00d005e0034755800d00d2006400280170b3a12b40274017800a003400f805d21a6405c54c80cb00a9003600280190226008400b80050032003401684f10052134c26b90b304d200cc37380270036393c1eb86bb12c602f2019c0bf019d00b60028d09023200b4066809b048e365c75f817b04f23e2c3348ef8801b00640478017006613c406c800d1532134c014403380320014047938d002e046405b808b07320a8c15280c102a500b613980a4802f00840028019002e01b40258d090086020441a802d008a115c0198cbb213e00dc35d857706f6026c1238ebf02f6412c03e403381022f4c0198d0906f6026c1238ebf02f6412c06284212756081c7604045810220d413180eb012e0422021c019002e0014684804b011e02cc1fa8e3b198a010c02b80ad15be02bc22b8ec9008a341a021ca2d0085005e00c808f271a014c1cc801700de00640478053271a0e6400b809508ad005e0028019014e0154109801700a2012c28984d3099217bc25e81530dc6028a029c019011e4e3400280b3016e0e6422b8095271a01541098a3100a2) (ReplayFast.packedGroup 1 0x108003001200ac0008067054e009c0028aa5000e4da406b4007804200ac00e81c106420c4c6f78f5f1dda001c28c849f0072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29013 : (runProg 6 (evenMask 217) (s29013,get4 s29013 0) p29013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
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
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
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
  intro h20 h34 h44 h48 h76 h82 h84 h86 h88 h94 h102 h104 h106 h112
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u98 := (R u34 Z1712 34)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s29013 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3848,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z969 u81 81),(R Z5569 u106 106),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2104 u33 33),(R (R Z6307 u85 85) u94 94),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u63 Z3025 63),(R (R Z6983 u70 70) u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4740 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u82 Z1322 82),(R (R Z5748 u48 48) u112 112),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2344,(R Z6530 u94 94),Z2344,Z2344⟩,⟨Z3194,(R Z7127 u94 94),Z3194,Z3194⟩⟩,⟨⟨Z471,(R (R Z4982 u76 76) u102 102),Z471,Z471⟩,⟨(R Z1496 u94 94),(R Z5955 u70 70),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2608 49),Z6708,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3372,(R (R Z7441 u85 85) u94 94),Z3372,Z3372⟩⟩,⟨⟨Z691,(R (R Z5153 u48 48) u112 112),Z691,Z691⟩,⟨Z1828,(R Z6091 u70 70),Z1828,Z1828⟩,⟨(R u127 Z2847 127),Z6853,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3616,(R Z7681 u44 44),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨(R Z1153 u24 24),(R (R Z5613 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u34 Z2145 34),(R Z6405 u94 94),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3086,(R Z7026 u70 70),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z308 15),(R Z4817 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1376,(R (R Z5783 u48 48) u112 112),Z1376,Z1376⟩,⟨Z2384,Z6598,Z2384,Z2384⟩,⟨(R u63 Z3234 63),(R Z7166 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z510 u106 106),(R Z5011 u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6000,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u20 Z2656 20),(R Z6730 u70 70),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3432,Z7575,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5189 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1892 u33 33),(R Z6125 u94 94),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u104 Z2902 104),Z6878,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3651,(R (R Z7721 u94 94) u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4112 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1235,Z5661,Z1235,Z1235⟩,⟨Z2224,(R Z6444 u118 118),Z2224,Z2224⟩,⟨Z3113,(R Z7069 u85 85),Z3113,Z3113⟩⟩,⟨⟨Z354,(R (R Z4864 u48 48) u112 112),Z354,Z354⟩,⟨Z1401,(R (R (R Z5813 u48 48) u102 102) u112 112),Z1401,Z1401⟩,⟨(R u49 Z2515 49),(R Z6656 u44 44),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3254 127),Z7337,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z576,(R (R (R Z5053 u48 48) u76 76) u112 112),Z576,Z576⟩,⟨(R Z1655 u94 94),Z6028,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2698 u84 84),(R Z6777 u118 118),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3467,Z7622,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5503 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1932,Z6156,Z1932,Z1932⟩,⟨(R u113 Z2953 113),(R Z6920 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3735,(R Z7794 u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z150,Z4580,Z150,Z150⟩,⟨(R Z1286 u81 81),Z5714,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2303,Z6490,Z2303,Z2303⟩,⟨(R u127 Z3152 127),(R Z7105 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4920 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1427,(R Z5850 u106 106),Z1427,Z1427⟩,⟨(R u49 Z2542 49),(R (R Z6684 u44 44) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3292 127),(R Z7395 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z646 79),Z5128,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1789 u33 33),(R (R Z6058 u70 70) u94 94),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R Z2776 u22 22),(R Z6824 u44 44),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3561,(R Z7642 u94 94),Z3561,Z3561⟩⟩,⟨⟨(R u86 (R u82 Z907 82) 86),(R Z5533 u102 102),(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨Z2029,(R Z6252 u94 94),Z2029,Z2029⟩,⟨Z2991,(R Z6962 u70 70),Z2991,Z2991⟩,⟨Z3810,(R Z7843 u44 44),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3860,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z990 20),(R (R Z5582 u48 48) u112 112),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z2109 u33 33),(R Z6328 u85 85),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u127 Z3045 127),(R (R Z6989 u70 70) u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4749 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u82 Z1329 82),Z5752,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2353,Z6572,Z2353,Z2353⟩,⟨Z3198,Z7144,Z3198,Z3198⟩⟩,⟨⟨Z480,(R Z4989 u76 76),Z480,Z480⟩,⟨Z1504,Z5968,Z1504,Z1504⟩,⟨(R u113 Z2623 113),(R Z6715 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3380,(R Z7467 u85 85),Z3380,Z3380⟩⟩,⟨⟨Z704,(R Z5163 u102 102),Z704,Z704⟩,⟨(R u104 Z1851 104),(R (R Z6096 u70 70) u118 118),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2855,(R Z6858 u44 44),Z2855,Z2855⟩,⟨Z3620,Z7686,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1165 88),(R Z5624 u102 102),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2155,Z6416,Z2155,Z2155⟩,⟨(R Z3097 u44 44),(R (R Z7030 u44 44) u70 70),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z318 15),Z4823,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1388,(R Z5791 u102 102),Z1388,Z1388⟩,⟨(R (R Z2398 u102 102) u112 112),Z6608,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3238 63),(R Z7170 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z5019 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6011 u44 44),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u20 Z2666 20),Z6739,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3437,(R (R Z7583 u44 44) u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5427 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1911,Z6135,Z1911,Z1911⟩,⟨Z2912,(R Z6883 u118 118),Z2912,Z2912⟩,⟨Z3670,(R (R (R Z7725 u44 44) u94 94) u118 118),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4360,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1254,(R Z5678 u102 102),Z1254,Z1254⟩,⟨Z2237,(R Z6452 u94 94),Z2237,Z2237⟩,⟨Z3117,(R (R Z7077 u44 44) u85 85),Z3117,Z3117⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4888 u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u20 Z1405 20),(R (R Z5824 u48 48) u112 112),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u113 Z2525 113),Z6663,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3258 127),(R (R Z7348 u44 44) u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z587 u44 44),Z5103,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u34 Z1723 34),(R Z6038 u70 70),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u49 Z2706 49),(R (R Z6788 u44 44) u85 85),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3521,(R Z7626 u44 44),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z760 15),Z5510,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u34 Z1942 34),(R Z6162 u118 118),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2961,(R (R Z6927 u44 44) u70 70),Z2961,Z2961⟩,⟨Z3742,(R (R Z7810 u44 44) u118 118),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4601 u102 102),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1291,(R (R (R Z5721 u48 48) u102 102) u112 112),Z1291,Z1291⟩,⟨Z2326,(R Z6504 u94 94),Z2326,Z2326⟩,⟨(R u127 Z3163 127),Z7112,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4968 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5864 u48 48) u112 112),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6690,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u127 Z3299 127),(R (R Z7418 u44 44) u85 85),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z657 79),Z5135,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1799,(R Z6068 u70 70),Z1799,Z1799⟩,⟨Z2806,Z6828,Z2806,Z2806⟩,⟨Z3578,Z7659,Z3578,Z3578⟩⟩,⟨⟨Z917,Z5541,Z917,Z917⟩,⟨(R u104 Z2075 104),(R Z6276 u44 44),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3002,(R Z6968 u70 70),Z3002,Z3002⟩,⟨Z3817,(R Z7847 u44 44),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1038,(R (R Z5594 u48 48) u112 112),Z1038,Z1038⟩,⟨(R Z2131 u106 106),(R Z6338 u85 85),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3056 127),(R Z7008 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z262,Z4757,Z262,Z262⟩,⟨Z1363,(R Z5758 u102 102),Z1363,Z1363⟩,⟨Z2357,(R Z6584 u44 44),Z2357,Z2357⟩,⟨Z3209,(R Z7158 u44 44),Z3209,Z3209⟩⟩,⟨⟨Z484,(R Z5000 u76 76),Z484,Z484⟩,⟨Z1512,Z5982,Z1512,Z1512⟩,⟨(R u113 Z2634 113),(R (R Z6720 u70 70) u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3395,(R (R Z7482 u44 44) u85 85),Z3395,Z3395⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z5172 u106 106),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u104 Z1861 104),Z6106,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R Z2880 u40 40),(R Z6869 u44 44),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3637,(R (R Z7703 u94 94) u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4012,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5648 u48 48) u112 112),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2205,(R Z6430 u44 44),Z2205,Z2205⟩,⟨Z3105,(R (R Z7034 u70 70) u118 118),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z335 79),Z4838,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1393,(R (R (R (R Z5798 u48 48) u102 102) u106 106) u112 112),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6616,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3244 63),(R (R Z7296 u85 85) u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R (R Z5025 u48 48) u76 76) u102 102) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1606,Z6018,Z1606,Z1606⟩,⟨Z2681,Z6745,Z2681,Z2681⟩,⟨Z3454,(R Z7587 u94 94),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5450 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1918 u102 102),Z6140,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2927 49),(R (R Z6890 u70 70) u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3697,(R Z7729 u94 94),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4488 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1262,(R (R Z5698 u48 48) u112 112),Z1262,Z1262⟩,⟨Z2276,Z6470,Z2276,Z2276⟩,⟨Z3121,Z7095,Z3121,Z3121⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4900 u48 48) u112 112),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u20 Z1409 20),(R (R Z5834 u48 48) u112 112),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2530 113),Z6670,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3263 127),Z7367,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z5108 u106 106),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R (R Z6043 u70 70) u85 85),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u113 Z2738 113),(R Z6807 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3538,(R Z7632 u118 118),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z766 15),Z5519,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2001 u40 40),Z6168,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2977,(R (R Z6933 u70 70) u85 85),Z2977,Z2977⟩,⟨Z3763,(R Z7833 u44 44),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4672 u106 106),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1298,(R (R Z5728 u48 48) u112 112),Z1298,Z1298⟩,⟨Z2330,(R (R Z6516 u44 44) u94 94),Z2330,Z2330⟩,⟨Z3175,(R Z7116 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z450 65),(R Z4973 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1452,(R (R Z5871 u48 48) u112 112),Z1452,Z1452⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6696 u118 118),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3320,(R Z7428 u85 85),Z3320,Z3320⟩⟩,⟨⟨Z669,(R Z5139 u102 102),Z669,Z669⟩,⟨Z1812,(R Z6080 u70 70),Z1812,Z1812⟩,⟨(R u63 Z2815 63),(R (R Z6834 u44 44) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3595,(R Z7673 u44 44),Z3595,Z3595⟩⟩,⟨⟨Z936,Z5550,Z936,Z936⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z6288 u118 118),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨Z3013,(R Z6973 u70 70),Z3013,Z3013⟩,⟨Z3827,(R Z7851 u118 118),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1048 u22 22),(R Z5601 u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u34 Z2141 34),(R Z6347 u85 85),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u127 Z3063 127),(R (R Z7014 u70 70) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z271 u22 22),Z4799,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1369,(R Z5772 u106 106),Z1369,Z1369⟩,⟨Z2367,Z6591,Z2367,Z2367⟩,⟨(R (R Z3227 u94 94) u118 118),Z7162,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z5005 u76 76) u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1521 u22 22),(R Z5987 u94 94),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2647,(R (R Z6726 u44 44) u70 70),Z2647,Z2647⟩,⟨Z3415,(R (R Z7488 u85 85) u118 118),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5179 u48 48) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1868 u98 98),Z6118,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6874 u44 44),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3644,(R Z7709 u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4084 u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5653,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2217,Z6438,Z2217,Z2217⟩,⟨Z3109,(R Z7057 u94 94),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z344 79),Z4857,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1397,(R (R (R Z5803 u48 48) u102 102) u112 112),Z1397,Z1397⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6626,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7321 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5040 u76 76) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1630 u24 24),(R Z6023 u118 118),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2694,(R Z6768 u94 94),Z2694,Z2694⟩,⟨Z3460,Z7606,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5469 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1923,(R Z6151 u44 44),Z1923,Z1923⟩,⟨(R u113 Z2943 113),(R Z6897 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3716,(R Z7788 u44 44),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z141,Z4560,Z141,Z141⟩,⟨Z1268,Z5706,Z1268,Z1268⟩,⟨(R (R Z2293 u76 76) u112 112),Z6478,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u63 Z3127 63),Z7101,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4912 u76 76) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1413,(R Z5845 u106 106),Z1413,Z1413⟩,⟨(R u113 Z2535 113),(R Z6679 u44 44),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3269 63),(R Z7388 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z630 15),Z5116,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1783,(R Z6052 u70 70),Z1783,Z1783⟩,⟨Z2761,(R Z6818 u94 94),Z2761,Z2761⟩,⟨Z3553,(R (R Z7638 u44 44) u94 94),Z3553,Z3553⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5525 u106 106),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u104 Z2007 104),Z6244,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2986,(R (R (R Z6941 u44 44) u70 70) u85 85),Z2986,Z2986⟩,⟨Z3771,Z7839,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4716 u48 48) u112 112),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1307,(R Z5737 u106 106),Z1307,Z1307⟩,⟨Z2340,(R Z6522 u94 94),Z2340,Z2340⟩,⟨Z3185,(R (R Z7123 u44 44) u94 94),Z3185,Z3185⟩⟩,⟨⟨Z460,(R Z4978 u76 76),Z460,Z460⟩,⟨Z1471,Z5918,Z1471,Z1471⟩,⟨(R u49 Z2597 49),(R Z6703 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3324,(R Z7433 u85 85),Z3324,Z3324⟩⟩,⟨⟨Z683,Z5146,Z683,Z683⟩,⟨Z1817,(R Z6086 u70 70),Z1817,Z1817⟩,⟨(R u127 Z2834 127),(R Z6838 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3604,Z7677,Z3604,Z3604⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z5559 u106 106),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2086,(R Z6300 u85 85),Z2086,Z2086⟩,⟨(R Z3017 u106 106),(R Z6978 u70 70),(R Z3017 u106 106),(R Z3017 u106 106)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3849,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z978 20),(R Z5571 u106 106),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z2105 u33 33),(R (R Z6308 u85 85) u94 94),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u63 Z3030 63),(R (R Z6984 u70 70) u94 94),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4742 u76 76) u102 102),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u82 Z1323 82),(R (R Z5749 u48 48) u112 112),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2345,(R Z6531 u94 94),Z2345,Z2345⟩,⟨Z3195,(R Z7140 u44 44),Z3195,Z3195⟩⟩,⟨⟨Z472,(R (R Z4984 u76 76) u106 106),Z472,Z472⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5956 u70 70),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u49 Z2610 49),(R Z6711 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3375,(R (R Z7443 u85 85) u94 94),Z3375,Z3375⟩⟩,⟨⟨Z693,Z5156,Z693,Z693⟩,⟨(R u34 Z1834 34),(R Z6092 u70 70),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u127 Z2849 127),(R Z6854 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3617,(R Z7683 u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1154 u24 24),(R Z5619 u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2146,(R Z6407 u94 94),Z2146,Z2146⟩,⟨(R Z3094 u44 44),(R (R Z7027 u44 44) u70 70),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z309 15),Z4818,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1381,(R (R Z5784 u48 48) u112 112),Z1381,Z1381⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6599,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3235 63),Z7167,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5012 u76 76) u102 102),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6006,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u20 Z2657 20),Z6735,(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3433,(R Z7576 u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z737 15),Z5191,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1893 u33 33),(R Z6126 u94 94),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u88 Z2903 88),(R Z6879 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3661,(R Z7722 u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4173 u48 48) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1236,Z5662,Z1236,Z1236⟩,⟨Z2225,Z6446,Z2225,Z2225⟩,⟨Z3114,(R Z7070 u85 85),Z3114,Z3114⟩⟩,⟨⟨Z364,(R (R (R Z4872 u48 48) u102 102) u112 112),Z364,Z364⟩,⟨(R u20 Z1402 20),(R Z5816 u102 102),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u49 Z2517 49),Z6659,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3255 127),(R Z7338 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z577,(R Z5054 u76 76),Z577,Z577⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6030 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2699 u84 84),Z6778,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3508,(R Z7623 u44 44),Z3508,Z3508⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5504 u48 48) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1933,Z6158,Z1933,Z1933⟩,⟨(R u113 Z2955 113),(R (R Z6921 u70 70) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3737,Z7795,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4584,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1287 u81 81),Z5715,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2313,Z6492,Z2313,Z2313⟩,⟨(R u127 Z3153 127),Z7106,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4952 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1433,(R (R Z5853 u48 48) u112 112),Z1433,Z1433⟩,⟨(R u49 Z2543 49),(R Z6686 u44 44),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3294 127),Z7396,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z5129 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1791 u33 33),(R (R Z6059 u70 70) u94 94),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R Z2777 u22 22),Z6825,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3566,(R Z7655 u44 44),Z3566,Z3566⟩⟩,⟨⟨(R u86 (R u82 Z908 82) 86),(R Z5535 u106 106),(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨(R u104 Z2062 104),Z6260,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2992,(R Z6965 u70 70),Z2992,Z2992⟩,⟨Z3813,(R (R Z7844 u44 44) u118 118),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3861,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R Z5583 u48 48) u112 112),(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨Z2121,(R (R Z6330 u44 44) u85 85),Z2121,Z2121⟩,⟨(R u127 Z3049 127),(R (R (R Z6990 u70 70) u94 94) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R Z4750 u76 76),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u82 Z1334 82),(R (R Z5754 u102 102) u106 106),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2354,Z6579,Z2354,Z2354⟩,⟨Z3199,Z7149,Z3199,Z3199⟩⟩,⟨⟨Z481,(R Z4990 u76 76),Z481,Z481⟩,⟨Z1506,(R Z5970 u85 85),Z1506,Z1506⟩,⟨(R u113 Z2624 113),(R (R Z6716 u70 70) u85 85),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3392,(R Z7478 u85 85),Z3392,Z3392⟩⟩,⟨⟨Z710,(R Z5164 u102 102),Z710,Z710⟩,⟨Z1852,(R Z6098 u70 70),Z1852,Z1852⟩,⟨Z2859,Z6860,Z2859,Z2859⟩,⟨Z3632,(R Z7687 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3886,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1174,(R (R (R Z5634 u48 48) u106 106) u112 112),Z1174,Z1174⟩,⟨(R u34 Z2156 34),Z6418,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3099,(R Z7031 u70 70),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z320 15),Z4825,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1389,(R (R (R Z5792 u48 48) u102 102) u112 112),Z1389,Z1389⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6611 u44 44),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3239 63),Z7171,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5022 u76 76) u102 102) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6012 u44 44),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u20 Z2667 20),Z6742,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3439,(R Z7584 u94 94),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z743 79),Z5428,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1912,Z6136,Z1912,Z1912⟩,⟨(R u49 Z2914 49),(R (R Z6886 u70 70) u85 85),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3680,(R (R Z7726 u44 44) u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4396 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1257,(R Z5679 u102 102),Z1257,Z1257⟩,⟨Z2238,Z6458,Z2238,Z2238⟩,⟨Z3118,(R Z7079 u85 85),Z3118,Z3118⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4894 u48 48) u112 112),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1406,(R (R Z5828 u48 48) u112 112),Z1406,Z1406⟩,⟨(R u113 Z2526 113),Z6664,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3259 127),(R Z7350 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z588 u44 44),Z5104,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u34 (R Z1733 u33 33) 34),(R Z6039 u70 70),(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u49 Z2707 49),(R (R Z6791 u85 85) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3524,(R Z7628 u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z761 15),(R Z5514 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u34 Z1943 34),(R Z6163 u118 118),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2965,(R Z6929 u70 70),Z2965,Z2965⟩,⟨Z3745,(R Z7813 u118 118),Z3745,Z3745⟩⟩⟩,⟨⟨⟨Z174,(R (R (R Z4608 u48 48) u102 102) u112 112),Z174,Z174⟩,⟨Z1292,(R Z5722 u102 102),Z1292,Z1292⟩,⟨Z2327,(R Z6512 u94 94),Z2327,Z2327⟩,⟨(R u127 Z3164 127),(R Z7113 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4969 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5865 u48 48) u112 112),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6691,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R Z3316 u112 112),(R Z7422 u85 85),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z658 79),Z5136,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1800,(R Z6071 u70 70),Z1800,Z1800⟩,⟨(R u63 Z2808 63),(R Z6830 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3589,(R Z7662 u44 44),Z3589,Z3589⟩⟩,⟨⟨(R u20 Z922 20),(R Z5542 u102 102),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),Z6280,(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨Z3004,(R (R Z6969 u70 70) u118 118),Z3004,Z3004⟩,⟨Z3820,(R (R Z7848 u44 44) u118 118),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1044 u22 22),Z5597,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2133 u106 106),(R (R Z6343 u85 85) u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3057 127),(R (R Z7011 u44 44) u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4761 u106 106),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1364,(R Z5760 u102 102),Z1364,Z1364⟩,⟨Z2358,Z6587,Z2358,Z2358⟩,⟨Z3215,Z7159,Z3215,Z3215⟩⟩,⟨⟨Z485,(R Z5001 u76 76),Z485,Z485⟩,⟨Z1513,Z5984,Z1513,Z1513⟩,⟨(R u113 Z2635 113),(R Z6722 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3397,(R Z7485 u85 85),Z3397,Z3397⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R (R Z5174 u48 48) u106 106) u112 112),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u104 Z1862 104),Z6108,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2881 u24 24),Z6871,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3639,(R Z7704 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4036 u48 48) u112 112),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5649 u48 48) u112 112),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2210 u44 44),(R Z6431 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3106,(R Z7035 u70 70),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4845 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1394,(R (R Z5800 u102 102) u106 106),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6618,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),(R (R Z7305 u85 85) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5027 u76 76) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1627 u24 24),Z6019,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2684,(R Z6746 u118 118),Z2684,Z2684⟩,⟨Z3455,(R Z7600 u44 44),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z747 79),Z5453,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1919 u102 102),Z6146,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2930 49),(R Z6893 u70 70),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3699,(R (R Z7730 u94 94) u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4500 u48 48) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1264,(R (R Z5702 u48 48) u112 112),Z1264,Z1264⟩,⟨(R (R Z2289 u106 106) u112 112),Z6472,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3122,(R Z7096 u94 94),Z3122,Z3122⟩⟩,⟨⟨Z406,(R Z4909 u76 76),Z406,Z406⟩,⟨Z1410,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1410,Z1410⟩,⟨(R u113 Z2531 113),Z6672,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3265 63),(R Z7375 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z618,(R (R Z5111 u48 48) u112 112),Z618,Z618⟩,⟨(R u34 (R Z1737 u33 33) 34),(R (R Z6044 u70 70) u85 85),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u113 Z2743 113),(R Z6813 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3539,(R Z7634 u94 94),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z786 79),Z5520,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2002 u40 40),(R Z6234 u85 85),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2978,(R (R Z6934 u70 70) u85 85),Z2978,Z2978⟩,⟨Z3765,(R (R Z7835 u44 44) u118 118),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4680 u48 48) u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1300,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1300,Z1300⟩,⟨Z2331,(R Z6519 u94 94),Z2331,Z2331⟩,⟨Z3177,Z7117,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z452 65),(R Z4974 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1464,Z5872,Z1464,Z1464⟩,⟨Z2594,Z6698,Z2594,Z2594⟩,⟨Z3321,(R (R Z7429 u44 44) u85 85),Z3321,Z3321⟩⟩,⟨⟨Z671,(R Z5141 u106 106),Z671,Z671⟩,⟨Z1813,(R (R Z6082 u44 44) u70 70),Z1813,Z1813⟩,⟨(R u63 Z2823 63),(R Z6835 u94 94),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3596,Z7674,Z3596,Z3596⟩⟩,⟨⟨Z960,(R (R Z5552 u102 102) u106 106),Z960,Z960⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),Z6290,(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R Z3014 u106 106),(R Z6974 u70 70),(R Z3014 u106 106),(R Z3014 u106 106)⟩,⟨Z3828,(R Z7852 u118 118),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3878,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1129,(R (R Z5604 u48 48) u112 112),Z1129,Z1129⟩,⟨Z2142,(R Z6348 u85 85),Z2142,Z2142⟩,⟨Z3071,(R Z7015 u70 70),Z3071,Z3071⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4809 u48 48) u112 112),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1370,(R Z5773 u106 106),Z1370,Z1370⟩,⟨Z2368,(R Z6594 u118 118),Z2368,Z2368⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z7163 u44 44),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z5008 u48 48) u76 76) u112 112),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1522 u22 22),(R Z5988 u94 94),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2652,(R Z6727 u70 70),Z2652,Z2652⟩,⟨Z3417,(R Z7567 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5183 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1871,Z6120,Z1871,Z1871⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6875 u44 44),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3645,(R (R Z7710 u94 94) u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4092 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5656 u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2218,Z6440,Z2218,Z2218⟩,⟨Z3110,Z7062,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z346 79),Z4858,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1398,(R (R (R Z5807 u48 48) u102 102) u112 112),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6628,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7330 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5047 u48 48) u76 76) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1631 u24 24),(R Z6024 u118 118),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2695 u84 84),(R Z6774 u44 44),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3462,(R Z7610 u118 118),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5477 u48 48) u102 102) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u34 Z1929 34),(R Z6152 u44 44),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u113 Z2946 113),(R (R Z6899 u70 70) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3722,(R (R Z7789 u44 44) u118 118),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z146,(R Z4564 u106 106),Z146,Z146⟩,⟨(R Z1282 u81 81),Z5707,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6482,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3128 63),(R Z7102 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4914 u76 76) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u20 Z1414 20),(R (R (R Z5847 u48 48) u106 106) u112 112),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2537 113),(R Z6680 u44 44),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3271 63),(R Z7389 u44 44),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z5123 u48 48) u112 112),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1786 u33 33),(R Z6054 u70 70),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2767,Z6820,Z2767,Z2767⟩,⟨Z3557,(R Z7639 u94 94),Z3557,Z3557⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5528 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2009 104),Z6246,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2987,(R (R Z6945 u70 70) u85 85),Z2987,Z2987⟩,⟨Z3773,(R Z7840 u118 118),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4720 u48 48) u112 112),Z194,Z194⟩,⟨(R Z1314 u18 18),(R (R Z5739 u48 48) u112 112),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2341,(R (R Z6525 u94 94) u118 118),Z2341,Z2341⟩,⟨Z3188,(R Z7124 u94 94),Z3188,Z3188⟩⟩,⟨⟨Z462,(R Z4979 u76 76),Z462,Z462⟩,⟨Z1492,(R Z5934 u44 44),Z1492,Z1492⟩,⟨(R u49 Z2598 49),(R Z6704 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3325,(R (R Z7436 u85 85) u94 94),Z3325,Z3325⟩⟩,⟨⟨Z688,Z5147,Z688,Z688⟩,⟨Z1818,(R Z6087 u70 70),Z1818,Z1818⟩,⟨(R u127 Z2837 127),Z6850,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3613,(R Z7678 u44 44),Z3613,Z3613⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R (R Z5562 u48 48) u112 112),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2095,(R Z6302 u85 85),Z2095,Z2095⟩,⟨(R u63 Z3019 63),(R Z6979 u70 70),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z979 20),(R (R Z5577 u48 48) u112 112),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R Z2107 u33 33),(R Z6314 u85 85),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u63 Z3036 63),(R (R (R Z6987 u44 44) u70 70) u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4744 u76 76) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1324,Z5750,Z1324,Z1324⟩,⟨Z2347,(R Z6532 u94 94),Z2347,Z2347⟩,⟨Z3196,Z7142,Z3196,Z3196⟩⟩,⟨⟨Z475,(R (R (R Z4987 u48 48) u76 76) u112 112),Z475,Z475⟩,⟨Z1501,Z5958,Z1501,Z1501⟩,⟨(R u113 Z2621 113),(R Z6712 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3376,(R Z7460 u85 85),Z3376,Z3376⟩⟩,⟨⟨Z694,(R (R Z5158 u102 102) u106 106),Z694,Z694⟩,⟨(R u104 Z1849 104),(R (R Z6094 u70 70) u118 118),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u127 Z2850 127),Z6855,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3618,Z7684,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1161 88),(R (R (R Z5621 u48 48) u102 102) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u34 Z2153 34),(R Z6408 u94 94),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R Z3095 u44 44),(R (R Z7028 u44 44) u70 70),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4819 u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1382,(R (R Z5785 u48 48) u112 112),Z1382,Z1382⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z6600,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3236 63),(R Z7168 u118 118),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z512,(R (R Z5014 u76 76) u106 106),Z512,Z512⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6007,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2664,Z6736,Z2664,Z2664⟩,⟨Z3434,Z7577,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z739 15),Z5192,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1894 u33 33),(R Z6127 u94 94),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6881 u118 118),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3665,(R (R Z7723 u44 44) u94 94),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4176 u48 48) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1242,Z5671,Z1242,Z1242⟩,⟨Z2235,Z6448,Z2235,Z2235⟩,⟨Z3115,(R (R Z7071 u85 85) u94 94),Z3115,Z3115⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4875 u102 102),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u20 Z1403 20),(R (R (R Z5819 u48 48) u106 106) u112 112),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2518 49),Z6660,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3256 127),(R Z7341 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z579,(R Z5056 u76 76),Z579,Z579⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6031 u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,(R Z6781 u85 85),Z2700,Z2700⟩,⟨Z3510,(R Z7624 u44 44),Z3510,Z3510⟩⟩,⟨⟨Z758,(R (R Z5505 u48 48) u112 112),Z758,Z758⟩,⟨Z1934,Z6159,Z1934,Z1934⟩,⟨(R u113 Z2956 113),(R Z6924 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3739,(R Z7796 u118 118),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4593 u102 102) u106 106),Z159,Z159⟩,⟨Z1288,Z5716,Z1288,Z1288⟩,⟨Z2318,(R Z6498 u94 94),Z2318,Z2318⟩,⟨(R u127 Z3154 127),(R Z7107 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4962 u48 48) u76 76) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5857 u48 48) u112 112),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z6687 u44 44),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u127 Z3295 127),(R (R Z7412 u85 85) u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z5131 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1796,(R (R Z6060 u70 70) u94 94),Z1796,Z1796⟩,⟨(R Z2778 u22 22),Z6826,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3572,Z7657,Z3572,Z3572⟩⟩,⟨⟨(R u86 (R u82 Z909 82) 86),(R (R Z5538 u48 48) u112 112),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨(R u104 Z2063 104),Z6264,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2995,(R (R Z6966 u44 44) u70 70),Z2995,Z2995⟩,⟨Z3814,(R Z7845 u44 44),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u20 Z995 20) u24 24),Z5587,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2122,(R (R Z6332 u44 44) u85 85),Z2122,Z2122⟩,⟨(R u127 Z3050 127),(R (R Z6991 u70 70) u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z251,Z4754,Z251,Z251⟩,⟨(R Z1337 u94 94),(R Z5755 u102 102),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2355,Z6580,Z2355,Z2355⟩,⟨Z3200,(R Z7150 u118 118),Z3200,Z3200⟩⟩,⟨⟨Z482,(R Z4991 u76 76),Z482,Z482⟩,⟨Z1507,Z5978,Z1507,Z1507⟩,⟨(R u113 Z2632 113),(R Z6718 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3393,(R (R Z7480 u44 44) u85 85),Z3393,Z3393⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z5168 u48 48) u112 112),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1853,(R Z6099 u70 70),Z1853,Z1853⟩,⟨Z2860,(R Z6861 u118 118),Z2860,Z2860⟩,⟨Z3633,(R (R Z7700 u44 44) u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3934,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z1181 u85 85),(R Z5636 u106 106),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2189,Z6426,Z2189,Z2189⟩,⟨Z3100,(R (R Z7032 u70 70) u118 118),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4834 u48 48) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1390,(R (R Z5796 u102 102) u106 106),Z1390,Z1390⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R Z6612 u44 44),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3241 63),(R Z7172 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5023 u76 76) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6015,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2668,(R Z6743 u44 44),Z2668,Z2668⟩,⟨Z3451,(R Z7585 u94 94),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z744 79),Z5430,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1913,Z6138,Z1913,Z1913⟩,⟨(R u49 Z2920 49),(R Z6888 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3682,(R Z7727 u94 94),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4408 u48 48) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1259,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1259,Z1259⟩,⟨Z2240,Z6460,Z2240,Z2240⟩,⟨Z3119,(R (R Z7080 u85 85) u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4898 u48 48) u112 112),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1407,(R (R Z5832 u48 48) u112 112),Z1407,Z1407⟩,⟨(R u113 Z2527 113),(R Z6667 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3260 127),(R (R Z7351 u94 94) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z589 u44 44),Z5105,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R Z6040 u70 70),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u49 Z2712 49),(R Z6792 u85 85),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3525,(R Z7630 u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5517 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1944,(R Z6164 u118 118),Z1944,Z1944⟩,⟨Z2966,(R (R Z6930 u70 70) u118 118),Z2966,Z2966⟩,⟨Z3746,(R Z7815 u118 118),Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z180,(R (R Z4636 u48 48) u112 112),Z180,Z180⟩,⟨Z1294,(R Z5723 u102 102),Z1294,Z1294⟩,⟨Z2328,(R (R Z6514 u44 44) u94 94),Z2328,Z2328⟩,⟨(R u127 Z3165 127),Z7114,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4970 u76 76) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5869 u48 48) u112 112),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2569 113),Z6692,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3317,(R (R Z7423 u85 85) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z659 79),Z5137,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1808,(R Z6078 u70 70),Z1808,Z1808⟩,⟨(R u63 Z2811 63),(R Z6831 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3591,Z7663,Z3591,Z3591⟩⟩,⟨⟨(R u20 Z924 20),(R Z5544 u106 106),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),Z6282,(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨Z3009,(R Z6970 u70 70),Z3009,Z3009⟩,⟨Z3823,(R Z7849 u118 118),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1045 u22 22),Z5598,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2134 u106 106),(R (R Z6344 u85 85) u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3061 127),(R Z7012 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z269,(R (R Z4764 u48 48) u112 112),Z269,Z269⟩,⟨Z1366,(R (R (R Z5770 u48 48) u106 106) u112 112),Z1366,Z1366⟩,⟨Z2365,Z6588,Z2365,Z2365⟩,⟨(R (R Z3225 u94 94) u118 118),Z7160,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨Z491,(R Z5002 u76 76),Z491,Z491⟩,⟨Z1516,(R Z5985 u94 94),Z1516,Z1516⟩,⟨(R u113 Z2636 113),(R Z6723 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3399,(R (R Z7486 u85 85) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z5176 u106 106),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u104 Z1863 104),(R Z6110 u85 85),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6872 u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3641,(R Z7706 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,(R Z4064 u76 76),Z88,Z88⟩,⟨(R u88 Z1218 88),Z5650,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2212 u44 44),(R Z6432 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3107,(R (R Z7036 u70 70) u118 118),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z341 79),Z4848,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1395,(R (R Z5801 u102 102) u106 106),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6623 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),(R Z7306 u85 85),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5028 u76 76) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1628 u24 24),Z6020,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2687,Z6747,Z2687,Z2687⟩,⟨Z3456,(R Z7603 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5460 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1920 u102 102),Z6148,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2932 49),(R Z6895 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3701,(R Z7731 u94 94),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4512,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1265,(R (R Z5703 u48 48) u112 112),Z1265,Z1265⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6474 u44 44),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3123,Z7098,Z3123,Z3123⟩⟩,⟨⟨(R u1 Z408 1),(R Z4910 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1411 20),(R Z5841 u106 106),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u113 Z2532 113),(R Z6675 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3266 63),(R Z7386 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z621 15),Z5114,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1765,(R Z6050 u70 70),Z1765,Z1765⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6816 u118 118),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3542,(R Z7635 u94 94),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z787 79),Z5521,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z2004 104),(R Z6236 u85 85),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2981,(R (R (R Z6935 u70 70) u85 85) u94 94),Z2981,Z2981⟩,⟨Z3767,(R Z7836 u44 44),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4696 u48 48) u112 112),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1301,(R Z5735 u106 106),Z1301,Z1301⟩,⟨Z2338,(R Z6520 u94 94),Z2338,Z2338⟩,⟨Z3182,(R Z7119 u94 94),Z3182,Z3182⟩⟩,⟨⟨Z455,(R (R (R Z4975 u48 48) u76 76) u112 112),Z455,Z455⟩,⟨Z1465,Z5882,Z1465,Z1465⟩,⟨(R u49 Z2595 49),Z6700,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3322,(R Z7431 u85 85),Z3322,Z3322⟩⟩,⟨⟨Z676,(R (R Z5144 u48 48) u112 112),Z676,Z676⟩,⟨Z1814,(R (R Z6083 u44 44) u70 70),Z1814,Z1814⟩,⟨(R u63 Z2826 63),(R Z6836 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3598,Z7675,Z3598,Z3598⟩⟩,⟨⟨Z961,(R (R (R Z5555 u48 48) u102 102) u112 112),Z961,Z961⟩,⟨Z2083,Z6292,Z2083,Z2083⟩,⟨(R Z3015 u106 106),(R Z6976 u70 70),(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1141,Z5606,Z1141,Z1141⟩,⟨Z2143,Z6402,Z2143,Z2143⟩,⟨Z3073,(R (R Z7022 u44 44) u70 70),Z3073,Z3073⟩⟩,⟨⟨(R Z273 u22 22),Z4813,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1371,(R (R Z5775 u48 48) u112 112),Z1371,Z1371⟩,⟨(R Z2369 u48 48),(R Z6595 u118 118),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7164 u44 44),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5009 u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1525 u22 22),Z5994,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2653,(R Z6728 u70 70),Z2653,Z2653⟩,⟨Z3418,Z7572,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5187 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1873,Z6122,Z1873,Z1873⟩,⟨(R u88 Z2892 88),(R (R Z6876 u44 44) u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3647,(R Z7719 u94 94),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4100 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1228 88),(R (R Z5659 u48 48) u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2219,(R Z6441 u118 118),Z2219,Z2219⟩,⟨Z3111,(R Z7063 u44 44),Z3111,Z3111⟩⟩,⟨⟨Z349,(R Z4859 u102 102),Z349,Z349⟩,⟨(R u20 Z1399 20),(R (R (R Z5811 u48 48) u102 102) u112 112),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2509 49),(R Z6654 u44 44),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3252 127),Z7331,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z567,(R (R (R Z5051 u48 48) u76 76) u112 112),Z567,Z567⟩,⟨(R u88 Z1649 88),Z6026,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2696 u84 84),Z6775,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3464,(R Z7618 u44 44),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5484 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u34 Z1930 34),Z6154,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u113 Z2947 113),(R Z6900 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3724,(R Z7790 u44 44),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4568,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R Z1283 u81 81),(R Z5708 u102 102),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2295,Z6484,Z2295,Z2295⟩,⟨(R u63 Z3140 63),Z7103,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1421,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1421,Z1421⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6682 u44 44) u118 118),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3273 63),(R (R Z7390 u44 44) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z634 15),Z5126,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1787 u33 33),(R Z6055 u70 70),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2774,Z6821,Z2774,Z2774⟩,⟨Z3559,(R Z7640 u94 94),Z3559,Z3559⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5531,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2010 104),Z6248,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2989,(R Z6959 u70 70),Z2989,Z2989⟩,⟨Z3774,Z7841,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4733 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u82 Z1316 82),(R (R Z5743 u48 48) u112 112),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2342,(R (R Z6527 u94 94) u118 118),Z2342,Z2342⟩,⟨Z3190,(R Z7125 u94 94),Z3190,Z3190⟩⟩,⟨⟨Z463,(R Z4980 u76 76),Z463,Z463⟩,⟨(R (R Z1494 u85 85) u94 94),Z5942,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u49 Z2606 49),Z6706,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3326,(R (R (R Z7439 u44 44) u85 85) u94 94),Z3326,Z3326⟩⟩,⟨⟨Z689,(R Z5148 u102 102),Z689,Z689⟩,⟨(R u34 Z1821 34),(R Z6088 u70 70),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u127 Z2840 127),(R Z6851 u44 44),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3614,(R Z7679 u44 44),Z3614,Z3614⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z5563,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2096,(R Z6304 u85 85),Z2096,Z2096⟩,⟨(R u63 Z3023 63),(R (R Z6980 u70 70) u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3858,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z980 20),(R (R Z5581 u48 48) u112 112),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2108 u33 33),(R Z6320 u85 85),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u63 Z3037 63),(R (R Z6988 u70 70) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u82 Z1328 82),Z5751,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2348,Z6571,Z2348,Z2348⟩,⟨Z3197,(R Z7143 u118 118),Z3197,Z3197⟩⟩,⟨⟨Z478,(R Z4988 u76 76),Z478,Z478⟩,⟨Z1503,Z5960,Z1503,Z1503⟩,⟨(R u113 Z2622 113),(R Z6713 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3378,(R Z7462 u85 85),Z3378,Z3378⟩⟩,⟨⟨Z695,(R (R (R Z5161 u48 48) u102 102) u112 112),Z695,Z695⟩,⟨(R u104 Z1850 104),(R (R Z6095 u70 70) u118 118),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2852 127),Z6857,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3619,(R Z7685 u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3884,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u88 Z1162 88),(R Z5623 u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u34 Z2154 34),Z6414,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R Z3096 u44 44),(R (R (R Z7029 u44 44) u70 70) u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4822 u48 48) u112 112),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1387,(R (R Z5789 u102 102) u106 106),Z1387,Z1387⟩,⟨(R (R Z2397 u106 106) u112 112),Z6607,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3237 63),Z7169,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z5017 u48 48) u76 76) u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6008,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u20 Z2665 20),(R Z6737 u94 94),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3436,(R Z7579 u94 94),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z741 15),Z5423,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1896 u33 33),(R Z6128 u94 94),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6882,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3668,(R (R Z7724 u44 44) u94 94),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4356 u48 48) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1251,(R (R (R Z5676 u48 48) u102 102) u112 112),Z1251,Z1251⟩,⟨Z2236,(R Z6450 u94 94),Z2236,Z2236⟩,⟨Z3116,(R Z7074 u85 85),Z3116,Z3116⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z4885 u48 48) u106 106) u112 112),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1404,(R Z5822 u106 106),Z1404,Z1404⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6662,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u127 Z3257 127),Z7342,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z586,(R (R Z5098 u48 48) u112 112),Z586,Z586⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6032 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2701 49),(R (R Z6782 u85 85) u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3517,(R (R Z7625 u44 44) u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z759 15),Z5509,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u34 Z1941 34),Z6160,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R u113 Z2958 113),(R Z6926 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3741,(R Z7809 u44 44),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4596 u102 102) u106 106),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1289,(R (R Z5718 u102 102) u106 106),Z1289,Z1289⟩,⟨Z2319,(R Z6500 u94 94),Z2319,Z2319⟩,⟨(R u127 Z3162 127),Z7109,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4966 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1442 u84 84),(R (R Z5863 u48 48) u112 112),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2546 49),(R Z6688 u44 44),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3297 127),(R Z7417 u85 85),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5134 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1797,(R Z6067 u70 70),Z1797,Z1797⟩,⟨(R Z2779 u22 22),(R Z6827 u118 118),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3575,(R Z7658 u118 118),Z3575,Z3575⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z5540,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R u104 Z2066 104),Z6272,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2998,(R Z6967 u70 70),Z2998,Z2998⟩,⟨Z3816,(R (R Z7846 u44 44) u118 118),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u24 24),(R Z5589 u102 102),(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨(R Z2130 u106 106),(R Z6336 u85 85),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3051 127),(R Z7006 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z256,Z4756,Z256,Z256⟩,⟨Z1341,(R (R (R Z5757 u48 48) u102 102) u112 112),Z1341,Z1341⟩,⟨Z2356,(R Z6583 u44 44),Z2356,Z2356⟩,⟨Z3201,Z7151,Z3201,Z3201⟩⟩,⟨⟨Z483,(R (R (R Z4998 u48 48) u76 76) u112 112),Z483,Z483⟩,⟨Z1510,Z5980,Z1510,Z1510⟩,⟨(R u113 Z2633 113),(R Z6719 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3394,(R (R (R Z7481 u44 44) u85 85) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R Z719 u70 70),Z5171,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1854,(R Z6100 u70 70),Z1854,Z1854⟩,⟨Z2870,Z6862,Z2870,Z2870⟩,⟨Z3635,(R Z7702 u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3976 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5647 u48 48) u112 112),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2204,Z6428,Z2204,Z2204⟩,⟨Z3101,(R Z7033 u70 70),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z331 79),Z4836,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1392,(R (R Z5797 u102 102) u106 106),Z1392,Z1392⟩,⟨Z2401,Z6615,Z2401,Z2401⟩,⟨(R u63 Z3242 63),(R Z7295 u85 85),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5024 u76 76) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6016,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2678,Z6744,Z2678,Z2678⟩,⟨Z3452,(R (R Z7586 u94 94) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5439 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1917,Z6139,Z1917,Z1917⟩,⟨(R u49 Z2921 49),(R Z6889 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3686,(R (R Z7728 u94 94) u118 118),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4456 u48 48) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1260,(R Z5692 u106 106),Z1260,Z1260⟩,⟨Z2241,Z6462,Z2241,Z2241⟩,⟨Z3120,(R Z7081 u85 85),Z3120,Z3120⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4899 u48 48) u112 112),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u20 Z1408 20),(R (R Z5833 u48 48) u112 112),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u113 Z2528 113),(R Z6668 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3261 127),(R Z7352 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z5106 u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u34 (R Z1735 u33 33) 34),(R (R Z6042 u70 70) u85 85),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u49 Z2719 49),Z6806,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3536,Z7631,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z764 15),Z5518,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1977,Z6166,Z1977,Z1977⟩,⟨Z2975,(R Z6931 u70 70),Z2975,Z2975⟩,⟨Z3756,(R Z7817 u118 118),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4660 u48 48) u106 106) u112 112),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1295,(R Z5724 u102 102),Z1295,Z1295⟩,⟨Z2329,(R (R Z6515 u44 44) u94 94),Z2329,Z2329⟩,⟨(R u127 Z3166 127),Z7115,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4972 u76 76) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,(R (R Z5870 u48 48) u112 112),Z1447,Z1447⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6695 u118 118),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3318,(R Z7426 u85 85),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z660 79),Z5138,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1809,(R Z6079 u70 70),Z1809,Z1809⟩,⟨(R u63 Z2814 63),(R Z6833 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3593,(R Z7665 u118 118),Z3593,Z3593⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z5547 u48 48) u112 112),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z6286 u118 118),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R Z3012 u106 106),(R (R Z6971 u70 70) u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3826,Z7850,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1046 u22 22),(R Z5599 u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2135,(R Z6346 u85 85),Z2135,Z2135⟩,⟨(R u127 Z3062 127),(R Z7013 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z270 u22 22),Z4767,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1367,(R Z5771 u106 106),Z1367,Z1367⟩,⟨Z2366,Z6590,Z2366,Z2366⟩,⟨(R Z3226 u94 94),(R Z7161 u118 118),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z502,(R (R Z5003 u76 76) u102 102),Z502,Z502⟩,⟨Z1519,(R Z5986 u94 94),Z1519,Z1519⟩,⟨Z2645,(R Z6725 u70 70),Z2645,Z2645⟩,⟨Z3412,(R Z7487 u85 85),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z727 15),(R Z5177 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1864,(R Z6112 u85 85),Z1864,Z1864⟩,⟨(R (R Z2883 u24 24) u40 40),Z6873,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3642,(R (R Z7707 u44 44) u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4072 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5652,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2214 u44 44),Z6436,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3108,Z7055,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4855 u48 48) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u20 Z1396 20),(R Z5802 u102 102),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6624 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),Z7320,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1629,(R Z6022 u118 118),Z1629,Z1629⟩,⟨Z2690,Z6767,Z2690,Z2690⟩,⟨Z3458,Z7604,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z749 79),(R Z5464 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1922 u102 102),(R Z6150 u44 44),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2940 113),(R (R Z6896 u44 44) u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3703,(R (R Z7732 u94 94) u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4540 u48 48) u112 112),Z139,Z139⟩,⟨Z1267,(R (R Z5704 u48 48) u112 112),Z1267,Z1267⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6476 u44 44),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3125 63),Z7099,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4911 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u20 Z1412 20),(R (R (R Z5843 u48 48) u106 106) u112 112),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2534 113),(R Z6676 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3268 63),Z7387,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z622 15),Z5115,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1770,(R Z6051 u70 70),Z1770,Z1770⟩,⟨Z2756,Z6817,Z2756,Z2756⟩,⟨Z3543,(R Z7637 u94 94),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z792 79),(R Z5523 u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z2006 104),Z6242,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2984,(R (R Z6940 u70 70) u85 85),Z2984,Z2984⟩,⟨Z3769,Z7837,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4712 u48 48) u112 112),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1304,(R Z5736 u106 106),Z1304,Z1304⟩,⟨Z2339,(R Z6521 u94 94),Z2339,Z2339⟩,⟨Z3184,(R Z7120 u94 94),Z3184,Z3184⟩⟩,⟨⟨Z459,(R Z4977 u76 76),Z459,Z459⟩,⟨Z1470,Z5890,Z1470,Z1470⟩,⟨(R u49 Z2596 49),(R Z6702 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3323,(R (R Z7432 u85 85) u118 118),Z3323,Z3323⟩⟩,⟨⟨Z682,Z5145,Z682,Z682⟩,⟨Z1815,(R (R Z6084 u44 44) u70 70),Z1815,Z1815⟩,⟨Z2829,(R (R Z6837 u94 94) u118 118),Z2829,Z2829⟩,⟨Z3603,(R Z7676 u118 118),Z3603,Z3603⟩⟩,⟨⟨Z963,(R Z5558 u102 102),Z963,Z963⟩,⟨Z2084,(R Z6298 u85 85),Z2084,Z2084⟩,⟨(R Z3016 u106 106),(R (R Z6977 u44 44) u70 70),(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3880,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1148,Z5607,Z1148,Z1148⟩,⟨(R u34 Z2144 34),Z6404,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3082,(R Z7024 u70 70),Z3082,Z3082⟩⟩,⟨⟨Z300,Z4816,Z300,Z300⟩,⟨Z1375,(R (R Z5779 u48 48) u112 112),Z1375,Z1375⟩,⟨(R Z2370 u48 48),(R Z6596 u118 118),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u63 Z3233 63),(R (R Z7165 u44 44) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5010 u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1526 u22 22),Z5996,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u20 Z2654 20),(R (R Z6729 u70 70) u118 118),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3420,(R Z7573 u44 44),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5188 u48 48) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1885,Z6124,Z1885,Z1885⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6877 u44 44),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3649,(R Z7720 u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4108 u48 48) u76 76) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5660,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2223,(R Z6443 u118 118),Z2223,Z2223⟩,⟨Z3112,Z7067,Z3112,Z3112⟩⟩,⟨⟨Z353,(R Z4861 u106 106),Z353,Z353⟩,⟨Z1400,(R (R (R Z5812 u48 48) u102 102) u112 112),Z1400,Z1400⟩,⟨(R u49 Z2510 49),(R Z6655 u44 44),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3253 127),(R Z7332 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z568,(R (R (R Z5052 u48 48) u76 76) u112 112),Z568,Z568⟩,⟨(R u88 Z1650 88),Z6027,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2697 u84 84),Z6776,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3465,(R Z7621 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u34 Z1931 34),Z6155,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u113 Z2952 113),(R Z6919 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3733,Z7791,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),(R (R Z4576 u48 48) u112 112),(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R Z1285 u81 81),(R (R Z5713 u48 48) u112 112),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2300,(R Z6486 u118 118),Z2300,Z2300⟩,⟨(R u127 Z3151 127),Z7104,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4919 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1424,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1424,Z1424⟩,⟨Z2541,(R (R Z6683 u44 44) u118 118),Z2541,Z2541⟩,⟨(R u127 Z3291 127),Z7392,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z645 79),Z5127,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1788 u33 33),(R Z6056 u70 70),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R Z2775 u22 22),Z6823,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3560,(R (R Z7641 u94 94) u118 118),Z3560,Z3560⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5532,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2013 104),(R Z6250 u94 94),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2990,(R (R Z6960 u70 70) u94 94),Z2990,Z2990⟩,⟨Z3794,(R Z7842 u118 118),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4737 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1318,(R (R Z5747 u48 48) u112 112),Z1318,Z1318⟩,⟨Z2343,(R (R Z6528 u94 94) u118 118),Z2343,Z2343⟩,⟨Z3191,(R (R Z7126 u94 94) u118 118),Z3191,Z3191⟩⟩,⟨⟨Z470,(R Z4981 u76 76),Z470,Z470⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5954 u70 70),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u49 Z2607 49),Z6707,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3327,(R (R Z7440 u85 85) u94 94),Z3327,Z3327⟩⟩,⟨⟨Z690,(R Z5150 u106 106),Z690,Z690⟩,⟨(R u34 Z1822 34),(R Z6090 u70 70),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u127 Z2846 127),Z6852,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3615,(R (R Z7680 u44 44) u118 118),Z3615,Z3615⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R (R (R Z5568 u48 48) u106 106) u112 112),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2099,(R (R Z6306 u85 85) u94 94),Z2099,Z2099⟩,⟨(R u63 Z3024 63),(R Z6981 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3847⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29013 ok29013)
