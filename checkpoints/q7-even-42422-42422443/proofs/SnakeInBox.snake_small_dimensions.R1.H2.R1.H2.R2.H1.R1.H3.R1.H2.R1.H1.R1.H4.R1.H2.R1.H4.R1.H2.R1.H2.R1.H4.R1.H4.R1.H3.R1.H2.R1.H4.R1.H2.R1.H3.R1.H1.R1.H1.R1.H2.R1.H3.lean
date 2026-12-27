import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s26187 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506557) (lf 90117) (lf 90117)) (node (lf 1008894837687255184) (lf 1134990677303099416) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 59929625468997) (lf 860280996443275272) (lf 59929625468997) (lf 59929625468997)) (node (lf 7986667575) (lf 891787500258377736) (lf 7986667575) (lf 7986667575))) (node (node (lf 2885787659) (lf 1008913529384468508) (lf 2885787659) (lf 2885787659)) (node (lf 1433745) (lf 109962840309806) (lf 1433745) (lf 1433745)) (node (lf 15101255833) (lf 12818464804) (lf 15101255833) (lf 15101255833)) (node (lf 2105591) (lf 1044912087149379596) (lf 2105591) (lf 2105591))) (node (node (lf 10805715085) (lf 1116999922186387510) (lf 10805715085) (lf 10805715085)) (node (lf 66524816023605) (lf 131955220676686) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990885) (lf 101162318291000) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 7305712387385840779306) (lf 3490077) (lf 3490077))) (node (node (lf 6107144219) (lf 112159850332176) (lf 6107144219) (lf 6107144219)) (node (lf 1597507) (lf 1116994970222854202) (lf 1597507) (lf 1597507)) (node (lf 16040943787) (lf 14966161500) (lf 16040943787) (lf 16040943787)) (node (lf 3457359) (lf 8560199080687033729084) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1335435) (lf 878300893047848976) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 112160655638556) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893197967) (lf 74773166784520) (lf 13893197967) (lf 13893197967)) (node (lf 13872528070710259515448) (lf 76971988254732) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1155085) (lf 1597504) (lf 1155085) (lf 1155085)) (node (lf 133602945179827) (lf 131953475846196) (lf 133602945179827) (lf 133602945179827)) (node (lf 51133398278171) (lf 1004406082137194534) (lf 51133398278171) (lf 51133398278171)) (node (lf 8658067521) (lf 891813885987192868) (lf 8658067521) (lf 8658067521))) (node (node (lf 1253523) (lf 981894683016511560) (lf 1253523) (lf 1253523)) (node (lf 32439015923739) (lf 138554572243056) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047258149) (lf 122608834625604) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 828760195756130354) (lf 3326247) (lf 3326247))) (node (node (lf 51129505521677) (lf 8265042144118633463824) (lf 51129505521677) (lf 51129505521677)) (node (lf 98531217821735768159698950) (lf 1135019264605519936) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 7305541231908302716936) (lf 1957999) (lf 1957999)) (node (lf 3342685) (lf 7248429124) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1006706695) (lf 878287699444989976) (lf 1006706695) (lf 1006706695)) (node (lf 15637733513) (lf 819740898383806492) (lf 15637733513) (lf 15637733513)) (node (lf 13758963857) (lf 122604942295052) (lf 13758963857) (lf 13758963857)) (node (lf 16980599027) (lf 6936804511016068513804) (lf 16980599027) (lf 16980599027))) (node (node (lf 918820095555379338) (lf 16644333688) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 64325524332597) (lf 113262180548666) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725987057693) (lf 860290894329774122) (lf 68725987057693) (lf 68725987057693)) (node (lf 3195139) (lf 7248314404) (lf 3195139) (lf 3195139))) (node (node (lf 3691175955) (lf 981902379597906006) (lf 3691175955) (lf 3691175955)) (node (lf 35738222026805) (lf 9297978767246163886132) (lf 35738222026805) (lf 35738222026805)) (node (lf 6912794663) (lf 12818743364) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 97864320385074) (lf 3424567) (lf 3424567))) (node (node (lf 221207) (lf 10201071640) (lf 221207) (lf 221207)) (node (lf 15638012103) (lf 9298140907827865796680) (lf 15638012103) (lf 15638012103)) (node (lf 8855513644349823500462) (lf 747672309497905160) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3309929) (lf 111057922916426) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13745036271623) (lf 1008913529116033048) (lf 13745036271623) (lf 13745036271623)) (node (lf 1053944578863022218) (lf 8043681221830785957916) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12470512453668770955282) (lf 105014769303588) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727329235005) (lf 76971988516876) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 13892968591) (lf 981891933230809140) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669491) (lf 117661166649416) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843297) (lf 1004411580500721714) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 6936777503711955402790) (lf 3326221) (lf 3326221))) (node (node (lf 1261038684137005078) (lf 6715299469142098378768) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1135011022429913244) (lf 9298239976024551850036) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15638257865) (lf 1044946177043005514) (lf 15638257865) (lf 15638257865)) (node (lf 3260741) (lf 891813888537444408) (lf 3260741) (lf 3260741))) (node (node (lf 8191210140627507527822) (lf 9150395792063801491480) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129206509478091) (lf 9298167939321234718810) (lf 129206509478091) (lf 129206509478091)) (node (lf 8255332403) (lf 828737106011947016) (lf 8255332403) (lf 8255332403)) (lf 3195253)))) (node (node (node (node (lf 286739) (lf 3473791) (lf 286739) (lf 286739)) (node (lf 352291) (lf 8265060162915189489688) (lf 352291) (lf 352291)) (node (lf 12249052438445024641036) (lf 860288693024784392) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577880279) (lf 909801898767892488) (lf 16577880279) (lf 16577880279))) (node (node (lf 5033385995) (lf 11678277678) (lf 5033385995) (lf 5033385995)) (node (lf 1466419) (lf 123156980039726) (lf 1466419) (lf 1466419)) (node (lf 2040033) (lf 14966030372) (lf 2040033) (lf 2040033)) (node (lf 2056439) (lf 828755793682972708) (lf 2056439) (lf 2056439))) (node (node (lf 1319057) (lf 963877535123947578) (lf 1319057) (lf 1319057)) (node (lf 12416639157) (lf 123159664394326) (lf 12416639157) (lf 12416639157)) (node (lf 1990887) (lf 122608163520572) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 846770192997908522) (lf 3490079) (lf 3490079))) (node (node (lf 6107389979) (lf 123154966773776) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 9298167921729048674362) (lf 680003) (lf 680003)) (node (lf 1126030764498567338) (lf 127550597431359) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3195219) (lf 103361341521980) (lf 3195219) (lf 3195219)))) (node (node (node (lf 7158066364012550996100) (lf 89619861864464) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 123155772080156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893214409) (lf 105012488142856) (lf 13893214409) (lf 13893214409)) (node (lf 16712130793) (lf 6567788564747913576460) (lf 16712130793) (lf 16712130793))) (node (node (lf 9887797105876965343236) (lf 13691543628) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8929061901273753084066) (lf 12214337590) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 137453853434058) (lf 1004411579695415334) (lf 137453853434058) (lf 137453853434058)) (node (lf 8657969249) (lf 101162854842404) (lf 8657969249) (lf 8657969249))) (node (node (lf 1286297) (lf 963882483530252364) (lf 1286297) (lf 1286297)) (node (lf 103916399648923) (lf 918829986595995694) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852564549) (lf 12818464836) (lf 7852564549) (lf 7852564549)) (node (lf 3309867) (lf 846774594265645106) (lf 3309867) (lf 3309867))) (node (node (lf 10478164998020239958042) (lf 85772107743256) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 7896134315035445444742) (lf 1135039055815114816) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584210991) (lf 630578721870413832) (lf 7584210991) (lf 7584210991)) (node (lf 3440993) (lf 127550597431364) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4765048839) (lf 89620398735384) (lf 4765048839) (lf 4765048839)) (node (lf 127555698213000) (lf 9297978754052024352796) (lf 127555698213000) (lf 127555698213000)) (node (lf 15101141137) (lf 122604942491660) (lf 15101141137) (lf 15101141137)) (node (lf 16846315739) (lf 828739303424589836) (lf 16846315739) (lf 16846315739))) (node (node (lf 3154255887) (lf 878300895061114926) (lf 3154255887) (lf 3154255887)) (node (lf 12416622771) (lf 138550948364346) (lf 12416622771) (lf 12416622771)) (node (lf 12839492374438441861148) (lf 1004411579963850794) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3293443) (lf 1044946171204288548) (lf 3293443) (lf 3293443))) (node (node (lf 10268893319) (lf 1117010368419266646) (lf 10268893319) (lf 10268893319)) (node (lf 68723570860061) (lf 927840484519837748) (lf 68723570860061) (lf 68723570860061)) (node (lf 15503777959) (lf 108864469614662) (lf 15503777959) (lf 15503777959)) (node (lf 3277117) (lf 8560136028093227171896) (lf 3277117) (lf 3277117))) (node (node (lf 1319067) (lf 117657945423896) (lf 1319067) (lf 1319067)) (node (lf 1908937) (lf 8265069198701746569292) (lf 1908937) (lf 1908937)) (node (lf 1657386792662171752) (lf 765686708007419912) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3244397) (lf 127551134302300) (lf 3244397) (lf 3244397)))) (node (node (node (lf 40133852274697) (lf 1135014318682636312) (lf 40133852274697) (lf 40133852274697)) (node (lf 11142112669538808283150) (lf 8265060165114212745244) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12618104422856248672278) (lf 105015708942372) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17181942010) (lf 891789698207891468) (lf 17181942010) (lf 17181942010))) (node (node (lf 18143082815497) (lf 878304194132918326) (lf 18143082815497) (lf 18143082815497)) (node (lf 9076653869361651925158) (lf 136352864600136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12987084341976450695200) (lf 122607492825138) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490065) (lf 828753598149492774) (lf 3490065) (lf 3490065))) (node (node (lf 10268893321) (lf 8264825971336519286800) (lf 10268893321) (lf 10268893321)) (node (lf 532543) (lf 1008906378532094006) (lf 532543) (lf 532543)) (node (lf 16175145161) (lf 122609103372362) (lf 16175145161) (lf 16175145161)) (node (lf 3293511) (lf 101162318266424) (lf 3293511) (lf 3293511))) (node (node (lf 4362346525) (lf 7379517368183718068248) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478226456770) (lf 12818571300) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 137455464243378) (lf 8560136001704948105224) (lf 137455464243378) (lf 137455464243378)) (lf 3342709)))) (node (node (node (node (lf 1204357) (lf 107214463729699) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 9150593950447406153752) (lf 1466531) (lf 1466531)) (node (lf 13758972044) (lf 105012487815176) (lf 13758972044) (lf 13758972044)) (node (lf 16577650871) (lf 1044909887589253128) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476770955) (lf 13087703092) (lf 11476770955) (lf 11476770955)) (node (lf 32439150206995) (lf 102266661453876) (lf 32439150206995) (lf 32439150206995)) (node (lf 2039961) (lf 7248535588) (lf 2039961) (lf 2039961)) (node (lf 2023663) (lf 846774590507466788) (lf 2023663) (lf 2023663))) (node (node (lf 3422773267) (lf 123156241842240) (lf 3422773267) (lf 3422773267)) (node (lf 16711622839) (lf 123159932829786) (lf 16711622839) (lf 16711622839)) (node (lf 1925315) (lf 105015977672764) (lf 1925315) (lf 1925315)) (node (lf 3227941) (lf 93464662933546) (lf 3227941) (lf 3227941))) (node (node (lf 14698127515) (lf 6715425569931664982032) (lf 14698127515) (lf 14698127515)) (node (lf 11953832472922519257092) (lf 981894675969933376) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129722662989) (lf 127558315049064) (lf 62129722662989) (lf 62129722662989)) (node (lf 3359063) (lf 108857825738820) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630585349) (lf 927831143100301328) (lf 4630585349) (lf 4630585349)) (node (lf 12282290311) (lf 6715398554930970476572) (lf 12282290311) (lf 12282290311)) (node (lf 15101190345) (lf 105012755988492) (lf 15101190345) (lf 15101190345)) (node (lf 16712016057) (lf 747674511205515276) (lf 16712016057) (lf 16712016057))) (node (node (lf 86321394720907) (lf 14631067738) (lf 86321394720907) (lf 86321394720907)) (node (lf 1482805) (lf 117659958689846) (lf 1482805) (lf 1482805)) (node (lf 53332555817037) (lf 122606687322150) (lf 53332555817037) (lf 53332555817037)) (node (lf 17249050865) (lf 103360267517988) (lf 17249050865) (lf 17249050865))) (node (node (lf 1482909) (lf 1117004870861127756) (lf 1482909) (lf 1482909)) (node (lf 102816351084699) (lf 9150503890549486485550) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892455) (lf 6376095812) (lf 1892455) (lf 1892455)) (node (lf 3506479) (lf 97864320057394) (lf 3506479) (lf 3506479))) (node (node (lf 103914386186381) (lf 702645109048705048) (lf 103914386186381) (lf 103914386186381)) (node (lf 1646665) (lf 9150503904843137646664) (lf 1646665) (lf 1646665)) (node (lf 16175194343) (lf 846751500763168776) (lf 16175194343) (lf 16175194343)) (node (lf 3539297) (lf 8560199086184591867974) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13355786375) (lf 918823944382414872) (lf 13355786375) (lf 13355786375)) (node (lf 10994736874783047434250) (lf 9150422815860589019164) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1080977173958426768) (lf 105012756578316) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 16846119099) (lf 846753700323491852) (lf 16846119099) (lf 16846119099))) (node (node (lf 5301985295) (lf 963877534318641198) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 14362001472) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 1044957720505810986) (lf 794719) (lf 794719)) (node (lf 3211529) (lf 7248511012) (lf 3211529) (lf 3211529))) (node (node (lf 14429642887) (lf 1080987068958376032) (lf 14429642887) (lf 14429642887)) (node (lf 68723570810909) (lf 1116991671687970868) (lf 68723570810909) (lf 68723570810909)) (node (lf 66527500755017) (lf 1044957722384859206) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440961) (lf 909828284765208632) (lf 3440961) (lf 3440961))) (node (node (lf 1826977) (lf 136349643374616) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 9150593979034708475980) (lf 1663051) (lf 1663051)) (node (lf 16175194345) (lf 801715505026449416) (lf 16175194345) (lf 16175194345)) (lf 3375473))) (node (node (node (lf 10268778631) (lf 878297595318222876) (lf 10268778631) (lf 10268778631)) (node (lf 11745452199) (lf 9298140883638609985564) (lf 11745452199) (lf 11745452199)) (node (lf 135804116066455) (lf 12818350116) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980590780) (lf 909804096717406220) (lf 16980590780) (lf 16980590780))) (node (node (lf 1224996691971784712) (lf 918841538581725238) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1515577) (lf 119860458373196) (lf 1515577) (lf 1515577)) (node (lf 843877) (lf 105015709040696) (lf 843877) (lf 843877)) (node (lf 3424537) (lf 91265639677990) (lf 3424537) (lf 3424537))) (node (node (lf 12416458905) (lf 8264843985735028801552) (lf 12416458905) (lf 12416458905)) (node (lf 1564859) (lf 8265042165009354391606) (lf 1564859) (lf 1564859)) (node (lf 7449976939) (lf 12818677842) (lf 7449976939) (lf 7449976939)) (node (lf 3539273) (lf 891816085010546748) (lf 3539273) (lf 3539273))) (node (node (lf 6509830169) (lf 9150404799263056248856) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 14965948479) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 112434676557187077582389300) (lf 74772294172680) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3424633)))) (node (node (node (node (lf 1204359) (lf 10939924496) (lf 1204359) (lf 1204359)) (node (lf 10773348927598900822020) (lf 100066027552796) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12322920488879339945998) (lf 1004411577682149384) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 66528440295481) (lf 828739301008506892) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 11476885643) (lf 12483584058) (lf 11476885643) (lf 11476885643)) (node (lf 92487031319406406334308386) (lf 113261777895476) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16711753881) (lf 14966226980) (lf 16711753881) (lf 16711753881)) (node (lf 9445859000902036996286) (lf 97863783039012) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269907) (lf 918844288233209928) (lf 1269907) (lf 1269907)) (node (lf 1116994424628740248) (lf 131956428636256) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 8929278100447367282850) (lf 103361341546556) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 909820590465564714) (lf 3162407) (lf 3162407))) (node (node (lf 14698111115) (lf 7527091316375616405520) (lf 14698111115) (lf 14698111115)) (node (lf 1630279) (lf 981896874993221696) (lf 1630279) (lf 1630279)) (node (lf 13429734148749317144652) (lf 630578717038575624) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3539287) (lf 1044946171204288580) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9463472261) (lf 981891930814890000) (lf 9463472261) (lf 9463472261)) (node (lf 1515687) (lf 7527082315773431414812) (lf 1515687) (lf 1515687)) (node (lf 15101190289) (lf 860288693293219852) (lf 15101190289) (lf 15101190289)) (node (lf 8389615723) (lf 7305712370893166362636) (lf 8389615723) (lf 8389615723))) (node (node (lf 112710479093893) (lf 15033172035) (lf 112710479093893) (lf 112710479093893)) (node (lf 33538661834789) (lf 138550679928886) (lf 33538661834789) (lf 33538661834789)) (node (lf 51133398229021) (lf 105014501474342) (lf 51133398229021) (lf 51133398229021)) (node (lf 17248952545) (lf 108856349327396) (lf 17248952545) (lf 17248952545))) (node (node (lf 1677910035) (lf 1008919579315667022) (lf 1677910035) (lf 1677910035)) (node (lf 9224227824150620029082) (lf 7379517383576880857140) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047274535) (lf 7248314431) (lf 7047274535) (lf 7047274535)) (node (lf 3277107) (lf 97862709559346) (lf 3277107) (lf 3277107))) (node (node (lf 12684861581) (lf 95667712540696) (lf 12684861581) (lf 12684861581)) (node (lf 57729259970569) (lf 8265105225299742343240) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943791) (lf 74772964999176) (lf 16040943791) (lf 16040943791)) (node (lf 3342691) (lf 1044943972449714246) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13355901063) (lf 963859940656201752) (lf 13355901063) (lf 13355901063)) (node (lf 129205167022219) (lf 1008892084880932892) (lf 129205167022219) (lf 129205167022219)) (node (lf 50033618214931) (lf 122604942688268) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727732084829) (lf 846753703007846412) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 11745222795) (lf 900827139937992756) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407757334) (lf 16643981376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843423) (lf 860290894866645042) (lf 1843423) (lf 1843423)) (node (lf 3178765) (lf 7785512996) (lf 3178765) (lf 3178765))) (node (node (lf 31337759301641) (lf 1135039060579942512) (lf 31337759301641) (lf 31337759301641)) (node (lf 139100906021021) (lf 8265060178308352278580) (lf 139100906021021) (lf 139100906021021)) (node (lf 13282196222757368004680) (lf 122608835002438) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3547567) (lf 101162318069816) (lf 3547567) (lf 3547567))) (node (node (lf 1826971) (lf 7379508360984463310872) (lf 1826971) (lf 1826971)) (node (lf 99739700883462732043010058) (lf 9150566958536455831630) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1990771) (lf 7305739390291907379208) (lf 1990771) (lf 1990771)) (lf 3482023))) (node (node (node (lf 7379382255801213173892) (lf 918841536836894748) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040452263) (lf 98967723868206) (lf 16040452263) (lf 16040452263)) (node (lf 2040023) (lf 108858027065380) (lf 2040023) (lf 2040023)) (node (lf 1007727) (lf 1044912086343974924) (lf 1007727) (lf 1007727))) (node (node (lf 1187983) (lf 981891933365026870) (lf 1187983) (lf 1187983)) (node (lf 35737953558553) (lf 138552156323916) (lf 35737953558553) (lf 35737953558553)) (node (lf 942187) (lf 122607895199800) (lf 942187) (lf 942187)) (node (lf 3375389) (lf 891803991859052582) (lf 3375389) (lf 3375389))) (node (node (lf 10805780617) (lf 100065222246416) (lf 10805780617) (lf 10805780617)) (node (lf 11806492703664705601592) (lf 900822184887844922) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449960523) (lf 127556167467100) (lf 7449960523) (lf 7449960523)) (node (lf 3293515) (lf 103361341325372) (lf 3293515) (lf 3293515))) (node (node (lf 10805813393) (lf 918817891968090136) (lf 10805813393) (lf 10805813393)) (node (lf 42336231399437) (lf 105012487553032) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147507) (lf 74774575874056) (lf 8121147507) (lf 8121147507)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 8265042148516679974936) (lf 1335331) (lf 1335331)) (node (lf 51132458639373) (lf 1004396184519131144) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712130803) (lf 891787500795248648) (lf 16712130803) (lf 16712130803))) (node (node (lf 5033271307) (lf 1080971123422527516) (lf 5033271307) (lf 5033271307)) (node (lf 1974447) (lf 112161863598126) (lf 1974447) (lf 1974447)) (node (lf 14430052505) (lf 14965948452) (lf 14430052505) (lf 14430052505)) (node (lf 2105583) (lf 76973599457292) (lf 2105583) (lf 2105583))) (node (node (lf 10805715085) (lf 1135014320695902262) (lf 10805715085) (lf 10805715085)) (node (lf 66524279119897) (lf 136353267253326) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876163) (lf 122607895478328) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 801734199945347114) (lf 3522845) (lf 3522845))) (node (node (lf 3959644179) (lf 113259361976336) (lf 3959644179) (lf 3959644179)) (node (lf 565315) (lf 9298059835337991585850) (lf 565315) (lf 565315)) (node (lf 16846250187) (lf 12818743388) (lf 16846250187) (lf 16846250187)) (node (lf 3490127) (lf 909830486070214716) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1597579) (lf 819744752043212816) (lf 1597579) (lf 1597579)) (node (lf 10846928735012479320070) (lf 113260167282716) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040714439) (lf 122604674056200) (lf 16040714439) (lf 16040714439)) (node (lf 13872496543863466164280) (lf 1044912086343516172) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 42332338626565) (lf 13422362659) (lf 42332338626565) (lf 42332338626565)) (node (lf 133603213615283) (lf 136351522422836) (lf 133603213615283) (lf 133603213615283)) (node (lf 67626206978123) (lf 91264029024294) (lf 67626206978123) (lf 67626206978123)) (node (lf 8658034801) (lf 101161244229668) (lf 8658034801) (lf 8658034801))) (node (node (lf 1286291) (lf 1080973872671359048) (lf 1286291) (lf 1286291)) (node (lf 94905178124558541550665754) (lf 138555109113976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852630117) (lf 111063492804676) (lf 7852630117) (lf 7852630117)) (node (lf 3162411) (lf 846774591044419634) (lf 3162411) (lf 3162411))) (node (node (lf 51131384569869) (lf 7896125277042280857616) (lf 51131384569869) (lf 51131384569869)) (node (lf 118211393167559) (lf 1080987063388209216) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211051) (lf 7453115184498247565320) (lf 7584211051) (lf 7584211051)) (node (lf 3318163) (lf 127550328897604) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 10939990040) (lf 2617319431) (lf 2617319431)) (node (lf 1515657) (lf 7379517370382741323804) (lf 1515657) (lf 1515657)) (node (lf 16175079629) (lf 1004411577950584844) (lf 16175079629) (lf 16175079629)) (node (lf 16980599019) (lf 828739301813977100) (lf 16980599019) (lf 16980599019))) (node (node (lf 918820095354028164) (lf 16644595832) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64325255864357) (lf 123157785346106) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725718491165) (lf 105014769516586) (lf 68725718491165) (lf 68725718491165)) (node (lf 3219847) (lf 7785185316) (lf 3219847) (lf 3219847))) (node (node (lf 5838659603) (lf 1008923977362178134) (lf 5838659603) (lf 5838659603)) (node (lf 35738222026781) (lf 837768491032854580) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638257863) (lf 7785406532) (lf 15638257863) (lf 15638257863)) (node (lf 3506487) (lf 846777889579302968) (lf 3506487) (lf 3506487))) (node (node (lf 221199) (lf 109961363914776) (lf 221199) (lf 221199)) (node (lf 13490512009) (lf 8855446071655795523656) (lf 13490512009) (lf 13490512009)) (node (lf 1974385) (lf 747672310437429256) (lf 1974385) (lf 1974385)) (node (lf 3342697) (lf 1044946171472969802) (lf 3342697) (lf 3342697)))) (node (node (node (lf 40133315338247) (lf 1080953530968047640) (lf 40133315338247) (lf 40133315338247)) (node (lf 8633913991695749628042) (lf 8265042150715703230492) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1761367) (lf 122606955348004) (lf 1761367) (lf 1761367)) (node (lf 68726792364093) (lf 1044912086343778316) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7600842263877932630150) (lf 1008913530995081268) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101717107859607) (lf 119860189937736) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585337444088922204) (lf 909832140035276850) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3375377) (lf 801731997700866086) (lf 3375377) (lf 3375377))) (node (node (lf 1261038683667218440) (lf 684626312492679184) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 138551150198940) (lf 7527109351664846848054) (lf 138551150198940) (lf 138551150198940)) (node (lf 16712016101) (lf 1044957722653294666) (lf 16712016101) (lf 16712016101)) (node (lf 3293509) (lf 891813889074315320) (lf 3293509) (lf 3293509))) (node (node (lf 1318945) (lf 9297969744653746339864) (lf 1318945) (lf 1318945)) (node (lf 113813212455051) (lf 9150666047623862812768) (lf 113813212455051) (lf 113813212455051)) (node (lf 7718199347) (lf 846751501300236296) (lf 7718199347) (lf 7718199347)) (lf 3228021)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 417827) (lf 9150503878454858579992) (lf 417827) (lf 417827)) (node (lf 12249124504285601153036) (lf 1004403881100640264) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577880247) (lf 1044909887320637448) (lf 16577880247) (lf 16577880247))) (node (node (lf 5033517067) (lf 13087653934) (lf 5033517067) (lf 5033517067)) (node (lf 32439284441139) (lf 136351119769646) (lf 32439284441139) (lf 32439284441139)) (node (lf 1843353) (lf 127556167467044) (lf 1843353) (lf 1843353)) (node (lf 2056431) (lf 846770192460890148) (lf 2056431) (lf 2056431))) (node (node (lf 1204243) (lf 1080971125435793466) (lf 1204243) (lf 1204243)) (node (lf 101717107974297) (lf 131955757547606) (lf 101717107974297) (lf 101717107974297)) (node (lf 1892547) (lf 1004411581171810364) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 8560136020396645777450) (lf 3522847) (lf 3522847))) (node (node (lf 10537361555) (lf 131951059927056) (lf 10537361555) (lf 10537361555)) (node (lf 1630403) (lf 9298239979323086733370) (lf 1630403) (lf 1630403)) (node (lf 62129722712141) (lf 127556167499880) (lf 62129722712141) (lf 62129722712141)) (node (lf 3227987) (lf 103361878392892) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1089541) (lf 900809545336029200) (lf 1089541) (lf 1089541)) (node (lf 12282355879) (lf 131951865233436) (lf 12282355879) (lf 12282355879)) (node (lf 15101190349) (lf 74774039224328) (lf 15101190349) (lf 15101190349)) (node (lf 16712130745) (lf 6789149493632830849036) (lf 16712130745) (lf 16712130745))) (node (node (lf 9887797112474236461066) (lf 13825761358) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 8929043885775664726162) (lf 109963377180726) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 122060489179290) (lf 1004413778718703654) (lf 122060489179290) (lf 122060489179290)) (node (lf 8657969217) (lf 103358656905252) (lf 8657969217) (lf 8657969217))) (node (node (lf 1253509) (lf 981896882039767116) (lf 1253509) (lf 1253509)) (node (lf 138001394393267) (lf 7600959373956556062766) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852564517) (lf 6376013892) (lf 7852564517) (lf 7852564517)) (node (lf 3326251) (lf 891810587452407858) (lf 3326251) (lf 3326251))) (node (node (lf 85837127663781805736280076) (lf 6641530511643681980440) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486430125394151096454) (lf 1135043453861691456) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960527) (lf 630578722407284744) (lf 7449960527) (lf 7449960527)) (node (lf 3473761) (lf 127551134302276) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9597689991) (lf 107212584779800) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 7379535384781250838556) (lf 1400875) (lf 1400875)) (node (lf 16175079569) (lf 1044940126306500620) (lf 16175079569) (lf 16175079569)) (node (lf 16846315707) (lf 8560117989505461846028) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301739535) (lf 878301994572759086) (lf 5301739535) (lf 5301739535)) (node (lf 12685058227) (lf 13422362688) (lf 12685058227) (lf 12685058227)) (node (lf 12839492372788972978204) (lf 105014769713194) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3318163) (lf 111057922768932) (lf 3318163) (lf 3318163))) (node (node (lf 12282175639) (lf 1135024766928781398) (lf 12282175639) (lf 12282175639)) (node (lf 35738221977629) (lf 963869282075672628) (lf 35738221977629) (lf 35738221977629)) (node (lf 9076870068535266164902) (lf 122608834723910) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 846777892263657528) (lf 3350935) (lf 3350935))) (node (node (lf 1319063) (lf 119856968712216) (lf 1319063) (lf 1319063)) (node (lf 1646729) (lf 8265123241897275113548) (lf 1646729) (lf 1646729)) (node (lf 1657395039200723052) (lf 7305676339897124077576) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3309933) (lf 7785513052) (lf 3309933) (lf 3309933)))) (node (node (node (lf 9739988966106397196292) (lf 10469269532) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11142328850567594852390) (lf 9298077833243826683932) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12618104422856248573974) (lf 122607894986788) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140754468946108) (lf 8560181039900245147660) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 10035172900632860393480) (lf 107214598045750) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651925142) (lf 138551887888456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585337444088922144) (lf 860290895269298232) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3522833) (lf 828753598686363686) (lf 3522833) (lf 3522833))) (node (node (lf 12416393367) (lf 85771570872336) (lf 12416393367) (lf 12416393367)) (node (lf 516155) (lf 1080963973643763766) (lf 516155) (lf 516155)) (node (lf 16712016073) (lf 122609103437898) (lf 16712016073) (lf 16712016073)) (node (lf 3375433) (lf 101162855137336) (lf 3375433) (lf 3375433))) (node (node (lf 6509830173) (lf 7527091320773662916632) (lf 6509830173) (lf 6509830173)) (node (lf 8043708269824413548682) (lf 14965833791) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727597867123) (lf 846751503984590856) (lf 68727597867123) (lf 68727597867123)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 734170311808974864) (lf 1335429) (lf 1335429)) (node (lf 1315079680977813508) (lf 9298275989428408090648) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1695823) (lf 74773166587912) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 1044909888126124040) (lf 2039929) (lf 2039929))) (node (node (lf 13624254603) (lf 12215148598) (lf 13624254603) (lf 13624254603)) (node (lf 63225878454323) (lf 12080119860) (lf 63225878454323) (lf 63225878454323)) (node (lf 16711950537) (lf 14966161444) (lf 16711950537) (lf 16711950537)) (node (lf 2023647) (lf 97861098684452) (lf 2023647) (lf 2023647))) (node (node (lf 5570256915) (lf 131952334995520) (lf 5570256915) (lf 5570256915)) (node (lf 12416622745) (lf 131956025983066) (lf 12416622745) (lf 12416622745)) (node (lf 1925283) (lf 1044940129527726140) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 1044928579018194986) (lf 3260709) (lf 3260709))) (node (node (lf 12550627475) (lf 6862999522521609830416) (lf 12550627475) (lf 12550627475)) (node (lf 97926681079912863791333380) (lf 1135017065582231616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68727060930637) (lf 12818743404) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424599) (lf 108858899480644) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483134469) (lf 927848735286345744) (lf 2483134469) (lf 2483134469)) (node (lf 15503646887) (lf 9297942725255005323292) (lf 15503646887) (lf 15503646887)) (node (lf 16174932169) (lf 76972189581324) (lf 16174932169) (lf 16174932169)) (node (lf 1153058410315186360) (lf 765688907030675468) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 112710479093899) (lf 14631329882) (lf 112710479093899) (lf 112710479093899)) (node (lf 33538930286643) (lf 123157516910646) (lf 33538930286643) (lf 33538930286643)) (node (lf 68725987057755) (lf 1044957720237375526) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050849) (lf 1044938474622779428) (lf 17249050849) (lf 17249050849))) (node (node (lf 1482885) (lf 1135019269370642508) (lf 1482885) (lf 1482885)) (node (lf 138001260109995) (lf 8265069182209072152622) (lf 138001260109995) (lf 138001260109995)) (node (lf 7449944167) (lf 14966030404) (lf 7449944167) (lf 7449944167)) (node (lf 3522863) (lf 891810590002561074) (lf 3522863) (lf 3522863))) (node (node (lf 10805813389) (lf 8264843990133075312664) (lf 10805813389) (lf 10805813389)) (node (lf 57729259987013) (lf 9298077857433082495048) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194319) (lf 74771354386440) (lf 16175194319) (lf 16175194319)) (node (lf 3162467) (lf 1044943972181180486) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208351879) (lf 918841536568459288) (lf 11208351879) (lf 11208351879)) (node (lf 10994736881380117200906) (lf 9297996768450533867548) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1080987069697327248) (lf 76973062479884) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 9298289549712696230074) (lf 7453331359479384997900) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731956875) (lf 1008913530592428078) (lf 9731956875) (lf 9731956875)) (node (lf 31339772796967) (lf 14630469696) (lf 31339772796967) (lf 31339772796967)) (node (lf 778331) (lf 122606955954218) (lf 778331) (lf 778331)) (node (lf 3227913) (lf 7785381924) (lf 3227913) (lf 3227913))) (node (node (lf 14429905047) (lf 1117015865977405536) (lf 14429905047) (lf 14429905047)) (node (lf 11658900736126696718364) (lf 7527172400960118521908) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 66528037642313) (lf 108864469827654) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473729) (lf 101160573239352) (lf 3473729) (lf 3473729))) (node (node (lf 1269911) (lf 138548666662936) (lf 1269911) (lf 1269911)) (node (lf 50033081294923) (lf 9298167931624653324364) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974511) (lf 801715507710803976) (lf 1974511) (lf 1974511)) (lf 3408241))) (node (node (node (lf 13490004103) (lf 878300893853155356) (lf 13490004103) (lf 13490004103)) (node (lf 11745452175) (lf 9298167905236374257692) (lf 11745452175) (lf 11745452175)) (node (lf 1108007568553853078) (lf 6375899172) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17181941948) (lf 8560199054298754662412) (lf 17181941948) (lf 17181941948))) (node (node (lf 1224996691971768328) (lf 927841589735833654) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 35737953558581) (lf 123158993305676) (lf 35737953558581) (lf 35737953558581)) (node (lf 876645) (lf 122607895085112) (lf 876645) (lf 876645)) (node (lf 3473689) (lf 1044926379994939430) (lf 3473689) (lf 3473689))) (node (node (lf 1319065) (lf 9297861653864642740240) (lf 1319065) (lf 1319065)) (node (lf 1564855) (lf 7896125297933001785398) (lf 1564855) (lf 1564855)) (node (lf 8255283307) (lf 7248535634) (lf 8255283307) (lf 8255283307)) (node (lf 3162443) (lf 909830483788464188) (lf 3162443) (lf 3162443))) (node (node (lf 4362346513) (lf 837753097870065688) (lf 4362346513) (lf 4362346513)) (node (lf 1679437) (lf 127558314950719) (lf 1679437) (lf 1679437)) (node (lf 13724918087124272316468) (lf 74772965261320) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 9664225296) (lf 1335431) (lf 1335431)) (node (lf 10773348927598900822020) (lf 102265050841116) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12322920488879339913230) (lf 909832137216704520) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 70926621122665) (lf 846753699786424332) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13624369291) (lf 12482797626) (lf 13624369291) (lf 13624369291)) (node (lf 92487031301390908245950482) (lf 117659824472116) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1117015867253129368) (lf 860285396503117862) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8658067577) (lf 97864319909924) (lf 8658067577) (lf 8658067577))) (node (node (lf 1466515) (lf 927851485340483656) (lf 1466515) (lf 1466515)) (node (lf 1531963) (lf 136354475212896) (lf 1531963) (lf 1531963)) (node (lf 7315726437) (lf 105015977869372) (lf 7315726437) (lf 7315726437)) (node (lf 3211559) (lf 1044928579286925354) (lf 3211559) (lf 3211559))) (node (node (lf 14698373275) (lf 918813493921579024) (lf 14698373275) (lf 14698373275)) (node (lf 47834058006599) (lf 1008918473160097856) (lf 47834058006599) (lf 47834058006599)) (node (lf 13429788193594314408012) (lf 6789032397843495747592) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3178845) (lf 111057922768964) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1122437) (lf 1080953530431176720) (lf 1122437) (lf 1122437)) (node (lf 1368201) (lf 8043591149838238384156) (lf 1368201) (lf 1368201)) (node (lf 16174932113) (lf 1004403881369075724) (lf 16174932113) (lf 16174932113)) (node (lf 8389615707) (lf 801717705660317708) (lf 8389615707) (lf 8389615707))) (node (node (lf 702640716170477700) (lf 15033983072) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325524299827) (lf 12482773050) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725718605853) (lf 122606687518758) (lf 68725718605853) (lf 68725718605853)) (node (lf 1157563659344281824) (lf 111055641018404) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1677910023) (lf 1080977171206242382) (lf 1677910023) (lf 1677910023)) (node (lf 9224227824150619963546) (lf 8264961099116549947444) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7449927751) (lf 12818677828) (lf 7449927751) (lf 7449927751)) (node (lf 3309875) (lf 97864320254002) (lf 3309875) (lf 3309875))) (node (node (lf 846764701413228684) (lf 98966247473176) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1477237857281687620) (lf 9298122893429356281928) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16040911055) (lf 1044909887320260616) (lf 16040911055) (lf 16040911055)) (node (lf 3178857) (lf 1044943972986585158) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13356032135) (lf 963877532842246168) (lf 13356032135) (lf 13356032135)) (node (lf 837765199679471754) (lf 1080949679992602652) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 63227757748243) (lf 105014500835364) (lf 63227757748243) (lf 63227757748243)) (node (lf 70926889558109) (lf 846753703544717324) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 13892706443) (lf 918841538447507508) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730988573316399126) (lf 16912449600) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827035) (lf 105015306387506) (lf 1827035) (lf 1827035)) (node (lf 3195149) (lf 6936741474914936373286) (lf 3195149) (lf 3195149))) (node (node (lf 31338296188937) (lf 1135043458626453624) (lf 31338296188937) (lf 31338296188937)) (node (lf 139100905971869) (lf 9298077846437966217268) (lf 139100905971869) (lf 139100905971869)) (node (lf 13282196226605860044872) (lf 122609103159370) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3178821) (lf 101162854940728) (lf 3178821) (lf 3178821))) (node (node (lf 1237135) (lf 7527082313574408159256) (lf 1237135) (lf 1237135)) (node (lf 99740291179273090748661770) (lf 9150566962934502342742) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7852679251) (lf 828737104401334280) (lf 7852679251) (lf 7852679251)) (lf 3506545))) (node (node (node (lf 1138699) (lf 927848736091652124) (lf 1138699) (lf 1138699)) (node (lf 131403384971431) (lf 100067235512366) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761433) (lf 122608834625572) (lf 1761433) (lf 1761433)) (node (lf 974959) (lf 76973062455308) (lf 974959) (lf 974959))) (node (node (lf 88520417976457) (lf 1008913531129298998) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524816023607) (lf 117661569302606) (lf 66524816023607) (lf 66524816023607)) (node (lf 876579) (lf 122607895281720) (lf 876579) (lf 876579)) (node (lf 3391773) (lf 891803992932794406) (lf 3391773) (lf 3391773))) (node (node (lf 1269787) (lf 102264245534736) (lf 1269787) (lf 1269787)) (node (lf 96718788228421268288241696) (lf 918836583665762362) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8255266891) (lf 127558314950748) (lf 8255266891) (lf 8255266891)) (node (lf 3391821) (lf 103361878196284) (lf 3391821) (lf 3391821))) (node (node (lf 15100813469) (lf 1008889885857677336) (lf 15100813469) (lf 15100813469)) (node (lf 59929625469003) (lf 74773166325768) (lf 59929625469003) (lf 59929625469003)) (node (lf 8121147495) (lf 7453376393276635529224) (lf 8121147495) (lf 8121147495)) (lf 3219847))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 303139) (lf 9298059816646293913624) (lf 303139) (lf 303139)) (node (lf 59928551661581) (lf 860285394489851912) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712130791) (lf 909801897694150664) (lf 16712130791) (lf 16712130791))) (node (node (lf 2885804043) (lf 1116999920441557020) (lf 2885804043) (lf 2885804043)) (node (lf 1974417) (lf 113261375242286) (lf 1974417) (lf 1974417)) (node (lf 16711868569) (lf 12818546724) (lf 16711868569) (lf 16711868569)) (node (lf 2105567) (lf 846767993437601828) (lf 2105567) (lf 2105567))) (node (node (lf 1187981) (lf 900827140340645946) (lf 1187981) (lf 1187981)) (node (lf 66524816023577) (lf 138552290541646) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876131) (lf 105015977476156) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 828755794488393770) (lf 3359007) (lf 3359007))) (node (node (lf 6107127827) (lf 117657408552976) (lf 6107127827) (lf 6107127827)) (node (lf 581699) (lf 8265060181606887161914) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 7785406556) (lf 16846250155) (lf 16846250155)) (node (lf 3539279) (lf 1044938474622959676) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1335443) (lf 878301992559493136) (lf 1335443) (lf 1335443)) (node (lf 10847144907794593103878) (lf 117658213859356) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893165199) (lf 1044940126038065160) (lf 13893165199) (lf 13893165199)) (node (lf 13872528070710259417144) (lf 76973061996556) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 42333143965709) (lf 13423108168) (lf 42333143965709) (lf 42333143965709)) (node (lf 133603213631667) (lf 138550545711156) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398212635) (lf 105014501081126) (lf 51133398212635) (lf 51133398212635)) (node (lf 8658034785) (lf 1044936275599491108) (lf 8658034785) (lf 8658034785))) (node (node (lf 1482899) (lf 1135017070347386952) (lf 1482899) (lf 1482899)) (node (lf 94905178124558541550600218) (lf 6862999539014284247086) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693637) (lf 111057050353732) (lf 7315693637) (lf 7315693637)) (node (lf 3195179) (lf 846774592655032370) (lf 3195179) (lf 3195179))) (node (node (lf 10478020867438799962124) (lf 8265060158517142978576) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 118211393151111) (lf 1117015860944044096) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211047) (lf 630578720796672008) (lf 7584211047) (lf 7584211047)) (node (lf 3375457) (lf 7248511044) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4764803079) (lf 13087473688) (lf 4764803079) (lf 4764803079)) (node (lf 1908921) (lf 8855256896282189807644) (lf 1908921) (lf 1908921)) (node (lf 15101173905) (lf 105012756447244) (lf 15101173905) (lf 15101173905)) (node (lf 16980599003) (lf 7305739392490930634764) (lf 16980599003) (lf 16980599003))) (node (node (lf 918820095555379332) (lf 16912769148) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 64325524299813) (lf 131953878499386) (lf 64325524299813) (lf 64325524299813)) (node (lf 12839492374438441861196) (lf 122606955561002) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3260675) (lf 1044943972181000228) (lf 3260675) (lf 3260675))) (node (node (lf 5838921751) (lf 1080981569252753494) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311931) (lf 900818886352961588) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911047) (lf 14966227012) (lf 16040911047) (lf 16040911047)) (node (lf 3277113) (lf 7305757431078695960632) (lf 3277113) (lf 3277113))) (node (node (lf 188431) (lf 112160387203096) (lf 188431) (lf 188431)) (node (lf 15638012103) (lf 9150593976835685220424) (lf 15638012103) (lf 15638012103)) (node (lf 62129856946281) (lf 747672312719130632) (lf 62129856946281) (lf 62129856946281)) (node (lf 3178861) (lf 111058459918410) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13745036271621) (lf 1080971123154092056) (lf 13745036271621) (lf 13745036271621)) (node (lf 1433647) (lf 9298059818845317169180) (lf 1433647) (lf 1433647)) (node (lf 65426781003847) (lf 105015306240036) (lf 65426781003847) (lf 65426781003847)) (node (lf 114852675792889672658288700) (lf 76973062258700) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1187857) (lf 1080971125033140276) (lf 1187857) (lf 1187857)) (node (lf 135802102669463) (lf 123158724870216) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585320401457348640) (lf 1044940128856637490) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3440913) (lf 801732000385220646) (lf 3440913) (lf 3440913))) (node (node (lf 10330428900450345598984) (lf 7526956208386795044880) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138551150149788) (lf 900819985864589366) (lf 138551150149788) (lf 138551150149788)) (node (lf 15638241481) (lf 111063493083210) (lf 15638241481) (lf 15638241481)) (node (lf 3342661) (lf 909828285973217336) (lf 3342661) (lf 3342661))) (node (node (lf 2214830105) (lf 6863008534118911098904) (lf 2214830105) (lf 2214830105)) (node (lf 120410282221707) (lf 122604673818632) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577880243) (lf 7305757404690416893960) (lf 16577880243) (lf 16577880243)) (lf 3277173)))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 8043708241229526974488) (lf 1368227) (lf 1368227)) (node (lf 12249124504285601103884) (lf 860290892048072712) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16577781975) (lf 1044909887320719368) (lf 16577781975) (lf 16577781975))) (node (node (lf 9597722763) (lf 12080930868) (lf 9597722763) (lf 9597722763)) (node (lf 30240126951443) (lf 138550143057966) (lf 30240126951443) (lf 30240126951443)) (node (lf 2040009) (lf 127558314950692) (lf 2040009) (lf 2040009)) (node (lf 2056415) (lf 1044928579017981988) (lf 2056415) (lf 2056415))) (node (node (lf 3422740499) (lf 109962102112320) (lf 3422740499) (lf 3422740499)) (node (lf 136901614297269) (lf 136353804124246) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892515) (lf 909832140706365500) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 891806189405896746) (lf 3178789) (lf 3178789))) (node (node (lf 10537361547) (lf 136349106503696) (lf 10537361547) (lf 10537361547)) (node (lf 1663171) (lf 9298276008120105762874) (lf 1663171) (lf 1663171)) (node (lf 68726792478797) (lf 127558314983528) (lf 68726792478797) (lf 68726792478797)) (node (lf 3277139) (lf 1044938474891575356) (lf 3277139) (lf 3277139)))) (node (node (node (lf 872488965) (lf 900827137522073616) (lf 872488965) (lf 872488965)) (node (lf 11745419399) (lf 136349911810076) (lf 11745419399) (lf 11745419399)) (node (lf 16174932173) (lf 105012488208392) (lf 16174932173) (lf 16174932173)) (node (lf 17249018089) (lf 747674508521160716) (lf 17249018089) (lf 17249018089))) (node (node (lf 9887797112474035109892) (lf 14362632278) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8929061900174174208146) (lf 112162400469046) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 137453853434010) (lf 122606687240230) (lf 137453853434010) (lf 137453853434010)) (node (lf 8657838145) (lf 909830483788398628) (lf 8657838145) (lf 8657838145))) (node (node (lf 1482905) (lf 1008918473160097859) (lf 1482905) (lf 1482905)) (node (lf 103916399583387) (lf 7896125293534955274286) (lf 103916399583387) (lf 103916399583387)) (node (lf 6778560549) (lf 14965948484) (lf 6778560549) (lf 6778560549)) (node (lf 3359023) (lf 97862709444658) (lf 3359023) (lf 3359023))) (node (node (lf 10537361549) (lf 6715317487938654404632) (lf 10537361549) (lf 10537361549)) (node (lf 8486466154191170060422) (lf 7896125307828606435400) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449731119) (lf 747672307484622856) (lf 7449731119) (lf 7449731119)) (node (lf 3490145) (lf 7785513028) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10134560903) (lf 900809545872900120) (lf 10134560903) (lf 10134560903)) (node (lf 58827831894059) (lf 8264979100320919928860) (lf 58827831894059) (lf 58827831894059)) (node (lf 1080987069697327304) (lf 1044957718492545036) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 16846250203) (lf 828739304498331660) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301723147) (lf 878304193596047406) (lf 5301723147) (lf 5301723147)) (node (lf 12685090997) (lf 13690830912) (lf 12685090997) (lf 12685090997)) (node (lf 12839492374438441746460) (lf 122606955757610) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 3350935) (lf 7248429092) (lf 3350935) (lf 3350935))) (node (node (lf 12282159251) (lf 1008926176385433690) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311925) (lf 1008905279020466228) (lf 68723839311925) (lf 68723839311925)) (node (lf 1908841) (lf 122608834805830) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 846777892800528440) (lf 3375425) (lf 3375425))) (node (node (lf 1319055) (lf 123155503644696) (lf 1319055) (lf 1319055)) (node (lf 15638012041) (lf 9298140910026889052236) (lf 15638012041) (lf 15638012041)) (node (lf 1657395039200723048) (lf 8560054936911655288840) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3342701) (lf 127551134335080) (lf 3342701) (lf 3342701)))) (node (node (node (lf 9740205138888510980100) (lf 10940022812) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11142328850567594852366) (lf 8265123215508996046876) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16577650887) (lf 105015977410596) (lf 16577650887) (lf 16577650887)) (node (lf 140754468946108) (lf 891789699281633292) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1224988445433233416) (lf 900819991971561526) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653869361651826838) (lf 113263388508236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2105569) (lf 1004406083345154104) (lf 2105569) (lf 2105569)) (node (lf 3375385) (lf 846767993974652966) (lf 3375385) (lf 3375385))) (node (node (lf 1253527) (lf 6715317483540607893520) (lf 1253527) (lf 1253527)) (node (lf 516151) (lf 1116992771199598646) (lf 516151) (lf 516151)) (node (lf 9150666052579048063176) (lf 6376095826) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3457353) (lf 1044936275868319800) (lf 3457353) (lf 3457353))) (node (node (lf 2214797329) (lf 8264961083723387158552) (lf 2214797329) (lf 2214797329)) (node (lf 8634004080183119200394) (lf 12818571332) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727597867061) (lf 891787497708224520) (lf 68727597867061) (lf 68727597867061)) (lf 3375481)))) (node (node (node (node (lf 1597573) (lf 878285499884830736) (lf 1597573) (lf 1597573)) (node (lf 1315106070263537698) (lf 95667980976156) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 61028197556295) (lf 122604673859592) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528440393833) (lf 74774576201736) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11476787339) (lf 12214362166) (lf 11476787339) (lf 11476787339)) (node (lf 32439284424723) (lf 109963242962996) (lf 32439284424723) (lf 32439284424723)) (node (lf 15101141145) (lf 12818743332) (lf 15101141145) (lf 15101141145)) (node (lf 2023615) (lf 97862709297188) (lf 2023615) (lf 2023615))) (node (node (lf 5570453523) (lf 136352529055808) (lf 5570453523) (lf 5570453523)) (node (lf 16711622837) (lf 136354072559706) (lf 16711622837) (lf 16711622837)) (node (lf 1990851) (lf 1044957721713770556) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 93466273546282) (lf 3309861) (lf 3309861))) (node (node (lf 14698111123) (lf 7527082309176361648144) (lf 14698111123) (lf 14698111123)) (node (lf 11953940559313576148996) (lf 927853678659469376) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 110016824881924623630630988) (lf 7785513055) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3473751) (lf 108859436351556) (lf 3473751) (lf 3473751)))) (node (node (node (lf 4630618117) (lf 963859940119330832) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 6715425576528734748700) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893181585) (lf 122604942032908) (lf 13893181585) (lf 13893181585)) (node (lf 2056315) (lf 8560054939110678544396) (lf 2056315) (lf 2056315))) (node (node (lf 86321394720901) (lf 15033172003) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339638579237) (lf 131953610063926) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332555816989) (lf 105014501408806) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249018097) (lf 103361341259812) (lf 17249018097) (lf 17249018097))) (node (node (lf 810733705035399300) (lf 963883583041880142) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 7010609527555859234970) (lf 6863008549512073887796) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7986815079) (lf 127556167467076) (lf 7986815079) (lf 7986815079)) (node (lf 3162419) (lf 891810590539431986) (lf 3162419) (lf 3162419))) (node (node (lf 12684894365) (lf 9150287705672744402968) (lf 12684894365) (lf 12684894365)) (node (lf 40136939708425) (lf 8043708267617806041160) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194287) (lf 891787497707962376) (lf 16175194287) (lf 16175194287)) (node (lf 3195235) (lf 108858899660870) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13355835527) (lf 927831143637172248) (lf 13355835527) (lf 13355835527)) (node (lf 102816082649227) (lf 900805692213428252) (lf 102816082649227) (lf 102816082649227)) (node (lf 1080987069697294480) (lf 122604942622732) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 2072701) (lf 846753701934104588) (lf 2072701) (lf 2072701))) (node (node (lf 9731956871) (lf 1080971124630487086) (lf 9731956871) (lf 9731956871)) (node (lf 30239992635415) (lf 15033172032) (lf 30239992635415) (lf 30239992635415)) (node (lf 778327) (lf 860288695843356722) (lf 778327) (lf 778327)) (node (lf 3293449) (lf 127550597431332) (lf 3293449) (lf 3293449))) (node (node (lf 7896026202252887867526) (lf 1135030264486920288) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916399665309) (lf 8265042163909842763828) (lf 103916399665309) (lf 103916399665309)) (node (lf 13282196226605860044900) (lf 122608834936902) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506497) (lf 101161244327992) (lf 3506497) (lf 3506497))) (node (node (lf 1269903) (lf 6715425574329711493144) (lf 1269903) (lf 1269903)) (node (lf 58829174317131) (lf 9150666036628746534988) (lf 58829174317131) (lf 58829174317131)) (node (lf 1974505) (lf 801715508247674888) (lf 1974505) (lf 1974505)) (lf 3441009))) (node (node (node (lf 10268778629) (lf 878301993364799516) (lf 10268778629) (lf 10268778629)) (node (lf 16040452267) (lf 9298239962830412316700) (lf 16040452267) (lf 16040452267)) (node (lf 1843415) (lf 14965833764) (lf 1843415) (lf 1843415)) (node (lf 1056887) (lf 909804097791148044) (lf 1056887) (lf 1056887))) (node (node (lf 9731956877) (lf 927848737836482614) (lf 9731956877) (lf 9731956877)) (node (lf 31339772813337) (lf 131955086458956) (lf 31339772813337) (lf 31339772813337)) (node (lf 876647) (lf 891817741928415288) (lf 876647) (lf 876647)) (node (lf 3490073) (lf 91266713419814) (lf 3490073) (lf 3490073))) (node (node (lf 1253513) (lf 95667175669776) (lf 1253513) (lf 1253513)) (node (lf 1564847) (lf 8265060179407863906358) (lf 1564847) (lf 1564847)) (node (lf 7315742795) (lf 14966161490) (lf 7315742795) (lf 7315742795)) (node (lf 3244363) (lf 103360267583548) (lf 3244363) (lf 3244363))) (node (node (lf 6509830161) (lf 9297996766251510611992) (lf 6509830161) (lf 6509830161)) (node (lf 51132458688581) (lf 860264503768612872) (lf 51132458688581) (lf 51132458688581)) (node (lf 13724936101522781798452) (lf 1044909887320522760) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3506553)))) (node (node (node (node (lf 1597575) (lf 13087408144) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 10469507100) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 1004413776705437704) (lf 13893198023) (lf 13893198023)) (node (lf 70926621122617) (lf 76970377641996) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 13624500363) (lf 1335360) (lf 13624500363) (lf 13624500363)) (node (lf 92487031319405306755432466) (lf 119858847760436) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1794139) (lf 1004400584578973734) (lf 1794139) (lf 1794139)) (node (lf 8658067569) (lf 846777889042399268) (lf 8658067569) (lf 8658067569))) (node (node (lf 12013723795) (lf 927851487487967304) (lf 12013723795) (lf 12013723795)) (node (lf 33539064487979) (lf 138553498501216) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852597349) (lf 122608163913788) (lf 7852597349) (lf 7852597349)) (node (lf 3260711) (lf 6936804531906789441586) (lf 3260711) (lf 3260711))) (node (node (lf 8043618171440365453450) (lf 1008885487811166224) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217785703672605851654) (lf 1080976068271767616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429788191944845590604) (lf 6936606350433440595976) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3244381) (lf 111058459639876) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1155205) (lf 1116982327450206224) (lf 1155205) (lf 1155205)) (node (lf 1908903) (lf 8264952078723155656732) (lf 1908903) (lf 1908903)) (node (lf 15101173961) (lf 105012756250636) (lf 15101173961) (lf 15101173961)) (node (lf 8389615675) (lf 801717706734059532) (lf 8389615675) (lf 8389615675))) (node (node (lf 7526974222789667537028) (lf 16107462768) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64324987412517) (lf 109963645616186) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725987057741) (lf 860285396771553322) (lf 68725987057741) (lf 68725987057741)) (node (lf 3162371) (lf 6174572580) (lf 3162371) (lf 3162371))) (node (node (lf 3691192343) (lf 1080977173353726030) (lf 3691192343) (lf 3691192343)) (node (lf 9224227823600260169882) (lf 8855256909476329340980) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449927719) (lf 7248535620) (lf 7449927719) (lf 7449927719)) (node (lf 3326259) (lf 1044932977333436466) (lf 3326259) (lf 3326259))) (node (node (lf 270359) (lf 100065759117336) (lf 270359) (lf 270359)) (node (lf 1477237857281687560) (lf 8265123239698251857992) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040911023) (lf 74774038741000) (lf 16040911023) (lf 16040911023)) (node (lf 3211625) (lf 108859436662854) (lf 3211625) (lf 3211625)))) (node (node (node (lf 7305658333200028598407) (lf 981891931351760920) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053944579064422562) (lf 1116978477548437532) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12470512453668972421186) (lf 91265840758820) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 68727329366109) (lf 891789696731480076) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11745222791) (lf 927848737702264884) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957927) (lf 112163608428616) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827031) (lf 122607492431922) (lf 1827031) (lf 1827031)) (node (lf 3244301) (lf 765703200681836582) (lf 3244301) (lf 3244301))) (node (node (lf 10330428900450345598984) (lf 5756068777307456864272) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103916332548252) (lf 8265123228703135580212) (lf 103916332548252) (lf 103916332548252)) (node (lf 13282196226605860028488) (lf 111057050501194) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3195205) (lf 891813887463702584) (lf 3195205) (lf 3195205))) (node (node (lf 1826967) (lf 8264952076524132401176) (lf 1826967) (lf 1826967)) (node (lf 99740291233316286277107722) (lf 9298167937122211463254) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7852679219) (lf 8560117987306438590472) (lf 7852679219) (lf 7852679219)) (lf 3539313))) (node (node (node (lf 1006739467) (lf 963877533110681628) (lf 1006739467) (lf 1006739467)) (node (lf 131403384971407) (lf 102266258800686) (lf 131403384971407) (lf 131403384971407)) (node (lf 15101255881) (lf 111063492804644) (lf 15101255881) (lf 15101255881)) (node (lf 115457138689183988937637950) (lf 76973599326220) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 9731940489) (lf 1080963977066709046) (lf 9731940489) (lf 9731940489)) (node (lf 66524279136281) (lf 119860592590926) (lf 66524279136281) (lf 66524279136281)) (node (lf 106994141370981130044981282) (lf 1044940129259290680) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440925) (lf 891803993469665318) (lf 3440925) (lf 3440925))) (node (node (lf 1946378259) (lf 9664200720) (lf 1946378259) (lf 1946378259)) (node (lf 11806492703664705601568) (lf 1008908577555349562) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7181262891) (lf 12818677852) (lf 7181262891) (lf 7181262891)) (node (lf 3359055) (lf 8560181066288524214332) (lf 3359055) (lf 3359055))) (node (node (lf 10805780625) (lf 1080947480969347096) (lf 10805780625) (lf 10805780625)) (node (lf 51132458688525) (lf 122604673597448) (lf 51132458688525) (lf 51132458688525)) (node (lf 8121147479) (lf 891787498513547272) (lf 8121147479) (lf 8121147479)) (lf 3391869))))) (node (node (node (node (node (lf 155659) (lf 3441023) (lf 155659) (lf 155659)) (node (lf 319523) (lf 8043699234030272217112) (lf 319523) (lf 319523)) (node (lf 59929625468941) (lf 1004400582565707784) (lf 59929625468941) (lf 59929625468941)) (node (lf 16712130743) (lf 8560199052099731406856) (lf 16712130743) (lf 16712130743))) (node (node (lf 2885902347) (lf 1135014318951071772) (lf 2885902347) (lf 2885902347)) (node (lf 16107552912) (lf 117659421818926) (lf 16107552912) (lf 16107552912)) (node (lf 1843401) (lf 6376095780) (lf 1843401) (lf 1843401)) (node (lf 2105535) (lf 91264028819492) (lf 2105535) (lf 2105535))) (node (node (lf 1187977) (lf 927848738104918074) (lf 1187977) (lf 1187977)) (node (lf 11511308769138242404404) (lf 119861129461846) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1925351) (lf 103360468910140) (lf 1925351) (lf 1925351)) (node (lf 3473695) (lf 7305739408983605051434) (lf 3473695) (lf 3473695))) (node (node (lf 6107127819) (lf 119856431841296) (lf 6107127819) (lf 6107127819)) (node (lf 614467) (lf 9298140900131284402234) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 14966227036) (lf 15772246187) (lf 15772246187)) (node (lf 3162451) (lf 1044938474623041596) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1597587) (lf 878304191582781456) (lf 1597587) (lf 1597587)) (node (lf 10847144912192639614982) (lf 119857237147676) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8781650092016033906830) (lf 1044957718224109576) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872528070710125199416) (lf 76973598867468) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 81000833945388945089052676) (lf 13423370312) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6863008549520194945170) (lf 102266795671606) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 138003407790235) (lf 122606687125542) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658034753) (lf 101162317971492) (lf 8658034753) (lf 8658034753))) (node (node (lf 12147990681) (lf 927853686511222860) (lf 12147990681) (lf 12147990681)) (node (lf 103916399648939) (lf 810743594733699118) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315693605) (lf 122609103093828) (lf 7315693605) (lf 7315693605)) (node (lf 3244331) (lf 8560136024794692288562) (lf 3244331) (lf 3244331))) (node (node (lf 10478164982626875817996) (lf 9150503874056812068880) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8486466157489772093634) (lf 1135030259721961536) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584211023) (lf 8559919828922833928200) (lf 7584211023) (lf 7584211023)) (node (lf 3408225) (lf 7785381956) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4764852231) (lf 878301993096364056) (lf 4764852231) (lf 4764852231)) (node (lf 1908873) (lf 9150404801462079504412) (lf 1908873) (lf 1908873)) (node (lf 16175079625) (lf 76972190040076) (lf 16175079625) (lf 16175079625)) (node (lf 16980598971) (lf 7453313345080875483148) (lf 16980598971) (lf 16980598971))) (node (node (lf 1171471) (lf 16913031292) (lf 1171471) (lf 1171471)) (node (lf 103916265447603) (lf 136351925076026) (lf 103916265447603) (lf 103916265447603)) (node (lf 12839366271999406604316) (lf 891817740988891178) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3285391) (lf 111056849027108) (lf 3285391) (lf 3285391))) (node (node (lf 10268893331) (lf 1080981571400237142) (lf 10268893331) (lf 10268893331)) (node (lf 68723570860085) (lf 918833285130879028) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577781959) (lf 1004413780866187334) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 846777891189915704) (lf 3359035) (lf 3359035))) (node (node (lf 86441664369572614215221262) (lf 113259898847256) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13490512009) (lf 9298167929425630068808) (lf 13490512009) (lf 13490512009)) (node (lf 70926084186217) (lf 6936741458422261956616) (lf 70926084186217) (lf 70926084186217)) (node (lf 3195245) (lf 127550597431388) (lf 3195245) (lf 3195245)))) (node (node (node (lf 40133852209157) (lf 1116999920173121560) (lf 40133852209157) (lf 40133852209157)) (node (lf 25841409253391) (lf 8043699236229295472668) (lf 25841409253391) (lf 25841409253391)) (node (lf 47834326425623) (lf 122607492284452) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852675792889672121417788) (lf 76973599129612) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 9346855575561) (lf 1135014320561684532) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010591510958326464662) (lf 131954818023496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450695200) (lf 105015306715186) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3457297) (lf 828753595465138214) (lf 3457297) (lf 3457297))) (node (node (lf 1261038684137005064) (lf 8043465042451602014224) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 1564735) (lf 918834384642506806) (lf 1564735) (lf 1564735)) (node (lf 16712081641) (lf 111057922941002) (lf 16712081641) (lf 16712081641)) (node (lf 3162439) (lf 909828287046959160) (lf 3162439) (lf 3162439))) (node (node (lf 2214830097) (lf 819738699360550936) (lf 2214830097) (lf 2214830097)) (node (lf 129207314800843) (lf 14965792804) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315699) (lf 846751502910849032) (lf 16846315699) (lf 16846315699)) (lf 3309941)))) (node (node (node (node (lf 1138821) (lf 1335363) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 9150566928849641881624) (lf 1400995) (lf 1400995)) (node (lf 13758980237) (lf 1004406080123928584) (lf 13758980237) (lf 13758980237)) (node (lf 16577781943) (lf 74774039199752) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403029131) (lf 12080144436) (lf 10403029131) (lf 10403029131)) (node (lf 63225610018867) (lf 100067638165556) (lf 63225610018867) (lf 63225610018867)) (node (lf 1646745) (lf 12818677796) (lf 1646745) (lf 1646745)) (node (lf 2056383) (lf 828760191729549348) (lf 2056383) (lf 2056383))) (node (node (lf 5570224147) (lf 113260637044800) (lf 5570224147) (lf 5570224147)) (node (lf 12416639129) (lf 138552827412566) (lf 12416639129) (lf 12416639129)) (node (lf 1990891) (lf 105015977590844) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 909820588183814186) (lf 3195173) (lf 3195173))) (node (node (lf 12550643867) (lf 138548129792016) (lf 12550643867) (lf 12550643867)) (node (lf 11953940561512800755778) (lf 918844280247222336) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 68727060930661) (lf 127556167565416) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293523) (lf 909835981346619460) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2483101701) (lf 918841536031588368) (lf 2483101701) (lf 2483101701)) (node (lf 15503581351) (lf 138548935098396) (lf 15503581351) (lf 15503581351)) (node (lf 13893214353) (lf 122604674252808) (lf 13893214353) (lf 13893214353)) (node (lf 17249018041) (lf 747674510131773452) (lf 17249018041) (lf 17249018041))) (node (node (lf 9887797112474236461060) (lf 14362894422) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 8929061901273685835922) (lf 113261912113206) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1126021967331803290) (lf 105014501277734) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 17249050873) (lf 103359596429348) (lf 17249050873) (lf 17249050873))) (node (node (lf 1286277) (lf 1008918479804039244) (lf 1286277) (lf 1286277)) (node (lf 138001394393259) (lf 8265060175009817395246) (lf 138001394393259) (lf 138001394393259)) (node (lf 1900773) (lf 12818546756) (lf 1900773) (lf 1900773)) (node (lf 3457327) (lf 97863783186482) (lf 3457327) (lf 3457327))) (node (node (lf 12684861595) (lf 6862891440528599253016) (lf 12684861595) (lf 12684861595)) (node (lf 8486466157489704943750) (lf 8265060189303468556360) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194347) (lf 828737101985251336) (lf 16175194347) (lf 16175194347)) (node (lf 3514795) (lf 909835982554611782) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208302727) (lf 900827138058944536) (lf 11208302727) (lf 11208302727)) (node (lf 10994736881380318601250) (lf 8855274910680699322396) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1008919579920498832) (lf 76973062217740) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 16846250171) (lf 828739305035202572) (lf 16846250171) (lf 16846250171))) (node (node (lf 5301723143) (lf 927848737299611694) (lf 5301723143) (lf 5301723143)) (node (lf 103366442524850) (lf 13825065024) (lf 103366442524850) (lf 103366442524850)) (node (lf 1826911) (lf 1044940128319766570) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 127550328897572) (lf 3178761) (lf 3178761))) (node (node (lf 12282159239) (lf 1135026965952036954) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311901) (lf 1080962874132135988) (lf 68723839311901) (lf 68723839311901)) (node (lf 66528037642343) (lf 1044943978019749958) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408193) (lf 891813885987291192) (lf 3408193) (lf 3408193))) (node (node (lf 1564833) (lf 131951596797976) (lf 1564833) (lf 1564833)) (node (lf 15638012041) (lf 8855446073854818779212) (lf 15638012041) (lf 15638012041)) (node (lf 1657395039200706664) (lf 6936777487219280986120) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3285391))) (node (node (node (lf 9740205143286557491204) (lf 10469531676) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11142328850567594819598) (lf 9150566931048665137180) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430036119) (lf 122608163455012) (lf 14430036119) (lf 14430036119)) (node (lf 140754468946108) (lf 891789699818504204) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1224996691971784716) (lf 900827140072210486) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9076653868811560468630) (lf 117661435084876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843361) (lf 101159633674296) (lf 1843361) (lf 1843361)) (node (lf 3408153) (lf 891803990382641190) (lf 3408153) (lf 3408153))) (node (node (lf 10805780617) (lf 702640711002193936) (lf 10805780617) (lf 10805780617)) (node (lf 516143) (lf 7527172402059630149686) (lf 516143) (lf 516143)) (node (lf 1925227) (lf 127558314950738) (lf 1925227) (lf 1925227)) (node (lf 3490121) (lf 101162855268408) (lf 3490121) (lf 3490121))) (node (node (lf 4362346521) (lf 8855256894083166552088) (lf 4362346521) (lf 4362346521)) (node (lf 8634058123378647646346) (lf 122609103093823) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13724936103172250681444) (lf 909801896486141960) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3408249)))) (node (node (node (node (lf 1138823) (lf 878287698908119056) (lf 1138823) (lf 1138823)) (node (lf 1315106069256880132) (lf 98966515908636) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 43435743043599) (lf 891817738707189768) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528440393785) (lf 801717702841630732) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 13624270987) (lf 13087719478) (lf 13624270987) (lf 13624270987)) (node (lf 63225878470707) (lf 112162266251316) (lf 63225878470707) (lf 63225878470707)) (node (lf 16711950489) (lf 7785406500) (lf 16711950489) (lf 16711950489)) (node (lf 1958079) (lf 1044932977064558628) (lf 1958079) (lf 1958079))) (node (node (lf 1237139) (lf 138546787147840) (lf 1237139) (lf 1237139)) (node (lf 16711622809) (lf 138553095848026) (lf 16711622809) (lf 16711622809)) (node (lf 1990819) (lf 105015977803836) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 8560181056392919564330) (lf 3326245) (lf 3326245))) (node (node (lf 12550627467) (lf 9297969740255699828752) (lf 12550627467) (lf 12550627467)) (node (lf 11953940561512599404548) (lf 963882476215304256) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13429788193594314408036) (lf 14966227052) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490135) (lf 111056849027140) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630814725) (lf 963877532305375248) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 810733699129049116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16175079631) (lf 1004393985764278284) (lf 16175079631) (lf 16175079631)) (node (lf 8389615731) (lf 801717704049704972) (lf 8389615731) (lf 8389615731))) (node (node (lf 112710479126669) (lf 15033720928) (lf 112710479126669) (lf 112710479126669)) (node (lf 64325255864371) (lf 136351656640566) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725718605901) (lf 122606687453222) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249018081) (lf 103361878130724) (lf 17249018081) (lf 17249018081))) (node (node (lf 1237015) (lf 981897981551394894) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029098) (lf 819754092523339828) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047274567) (lf 127558314950724) (lf 7047274567) (lf 7047274567)) (node (lf 3227955) (lf 909824989048946738) (lf 3227955) (lf 3227955))) (node (node (lf 103914654638221) (lf 9297861658262689251352) (lf 103914654638221) (lf 103914654638221)) (node (lf 57729259986953) (lf 8265069196502723313736) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943823) (lf 74772293910536) (lf 16040943823) (lf 16040943823)) (node (lf 3309923) (lf 108859436531782) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208417415) (lf 927848735823216664) (lf 11208417415) (lf 11208417415)) (node (lf 129204361715851) (lf 918820090991345692) (lf 129204361715851) (lf 129204361715851)) (node (lf 1080987069563076752) (lf 105012756643852) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 68727732084845) (lf 8560136003903971360780) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13892722831) (lf 1135014320159031342) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407855638) (lf 16107044928) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778319) (lf 1004403883919212594) (lf 778319) (lf 778319)) (node (lf 3326217) (lf 127551134302244) (lf 3326217) (lf 3326217))) (node (node (lf 1253401) (lf 1117024659922944112) (lf 1253401) (lf 1253401)) (node (lf 139100906021045) (lf 9298059832039456702516) (lf 139100906021045) (lf 139100906021045)) (node (lf 13282160193960349040712) (lf 108864469893190) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522881) (lf 1044936275599589432) (lf 3522881) (lf 3522881))) (node (node (lf 1564827) (lf 810731500105793560) (lf 1564827) (lf 1564827)) (node (lf 99740291233317385855918146) (lf 8265123242996786741326) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 2105585) (lf 828737102790721544) (lf 2105585) (lf 2105585)) (lf 3457393))) (node (node (node (lf 13490135177) (lf 900827138327379996) (lf 13490135177) (lf 13490135177)) (node (lf 11745419407) (lf 9298275991627431346204) (lf 11745419407) (lf 11745419407)) (node (lf 1761481) (lf 108864469516324) (lf 1761481) (lf 1761481)) (node (lf 1056879) (lf 909804098328018956) (lf 1056879) (lf 1056879))) (node (node (lf 9731956877) (lf 963877534855512118) (lf 9731956877) (lf 9731956877)) (node (lf 66524279136309) (lf 136353133035596) (lf 66524279136309) (lf 66524279136309)) (node (lf 942183) (lf 1004411580903374904) (lf 942183) (lf 942183)) (node (lf 3522841) (lf 91267250290726) (lf 3522841) (lf 3522841))) (node (node (lf 1515673) (lf 98965710602256) (lf 1515673) (lf 1515673)) (node (lf 11806208975238779568160) (lf 9150503894947532996662) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742763) (lf 14966227026) (lf 7315742763) (lf 7315742763)) (node (lf 3260747) (lf 1044938474622844988) (lf 3260747) (lf 3260747))) (node (node (lf 6510092321) (lf 900803493190172696) (lf 6510092321) (lf 6510092321)) (node (lf 59928551710789) (lf 630578720997998600) (lf 59928551710789) (lf 59928551710789)) (node (lf 2023543) (lf 74774039003144) (lf 2023543) (lf 2023543)) (lf 3539321)))) (node (node (node (node (lf 1204363) (lf 878297594512916496) (lf 1204363) (lf 1204363)) (node (lf 30239724199943) (lf 109961632350236) (lf 30239724199943) (lf 30239724199943)) (node (lf 16040714443) (lf 122604673974280) (lf 16040714443) (lf 16040714443)) (node (lf 66528306077753) (lf 909804095509135372) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7453250302387237781643) (lf 548928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816619602099) (lf 123157382692916) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133398278219) (lf 1004403883113906214) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658067553) (lf 101159633616932) (lf 8658067553) (lf 8658067553))) (node (node (lf 12013756563) (lf 963880284506996808) (lf 12013756563) (lf 12013756563)) (node (lf 33539064422427) (lf 136355548954736) (lf 33539064422427) (lf 33539064422427)) (node (lf 7047258181) (lf 108864469516356) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 828760192534904882) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 7527172381168909221904) (lf 1286173) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 1117004865827602496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13429788193594314358860) (lf 630578719186059272) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3277149) (lf 6174687300) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1105927) (lf 1135014318145765392) (lf 1105927) (lf 1105927)) (node (lf 12416508041) (lf 6863008536317934354460) (lf 12416508041) (lf 12416508041)) (node (lf 16174915785) (lf 76972189843468) (lf 16174915785) (lf 16174915785)) (node (lf 8255266907) (lf 801717707270930444) (lf 8255266907) (lf 8255266907))) (node (node (lf 918813498284261508) (lf 16107724912) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538930286629) (lf 112162668904506) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332555702301) (lf 860288695306485802) (lf 53332555702301) (lf 53332555702301)) (node (lf 3187075) (lf 127550328700964) (lf 3187075) (lf 3187075))) (node (node (lf 5838675991) (lf 1135020368882270286) (lf 5838675991) (lf 5838675991)) (node (lf 1548349) (lf 9150404814656219037748) (lf 1548349) (lf 1548349)) (node (lf 7986798631) (lf 14966161476) (lf 7986798631) (lf 7986798631)) (node (lf 3359031) (lf 1044932977870307378) (lf 3359031) (lf 3359031))) (node (node (lf 270351) (lf 102264782405656) (lf 270351) (lf 270351)) (node (lf 1646791) (lf 9150566955237920948296) (lf 1646791) (lf 1646791)) (node (lf 16040714415) (lf 74774575611912) (lf 16040714415) (lf 16040714415)) (node (lf 3260777) (lf 1044946171204436042) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1122313) (lf 1008895936929988632) (lf 1122313) (lf 1122313)) (node (lf 1053937981793255562) (lf 1134992876326354972) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12470512451469747699730) (lf 122606686879780) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727329366077) (lf 909804095509397516) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 13892706439) (lf 963877534721294388) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957911) (lf 113263120072776) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827023) (lf 891817741525762098) (lf 1827023) (lf 1827023)) (node (lf 3293453) (lf 7305676356389798494246) (lf 3293453) (lf 3293453))) (node (node (lf 1261025489527685128) (lf 83572547584016) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 138551150198964) (lf 8855446060660679245876) (lf 138551150198964) (lf 138551150198964)) (node (lf 16712016103) (lf 122609103241290) (lf 16712016103) (lf 16712016103)) (node (lf 3227973) (lf 8560181064089500958776) (lf 3227973) (lf 3227973))) (node (node (lf 1564815) (lf 8855247886883911794712) (lf 1564815) (lf 1564815)) (node (lf 120410416455883) (lf 9150593986731289870426) (lf 120410416455883) (lf 120410416455883)) (node (lf 7986896947) (lf 828737105475076104) (lf 7986896947) (lf 7986896947)) (lf 3178869))) (node (node (node (lf 1812045835) (lf 981891931620196380) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959233624260750) (lf 11677466670) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16711950551) (lf 122609103093796) (lf 16711950551) (lf 16711950551)) (node (lf 2105595) (lf 1044912086612508684) (lf 2105595) (lf 2105595))) (node (node (lf 9731940489) (lf 1080971125167358006) (lf 9731940489) (lf 9731940489)) (node (lf 35737953542169) (lf 123159127523406) (lf 35737953542169) (lf 35737953542169)) (node (lf 1925349) (lf 105015709368376) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 6936777505910978658346) (lf 3473693) (lf 3473693))) (node (node (lf 3959660571) (lf 109960827043856) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705568800) (lf 1080966172667019322) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943819) (lf 7248535644) (lf 16040943819) (lf 16040943819)) (node (lf 3440975) (lf 909830484996472892) (lf 3440975) (lf 3440975))) (node (node (lf 15100813457) (lf 1116976278525181976) (lf 15100813457) (lf 15100813457)) (node (lf 59928551710733) (lf 1004393985495842824) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121147447) (lf 891787499184635912) (lf 8121147447) (lf 8121147447)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p26187 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19f23dbc8070cf91ed6401867c89fb1ed427e47b38f6613f2385c7b909f91c263db84fc838f1c240e347078e0e071a382c70b038d1b2638281c680171b2400546c58d8a002a360c6c100151af635e800aa12f10741f85029840a148c814432386d60c8a192c36b064911a626a846888d71354235441b89ae106a1ecc38707b10f761c383dc87af0e1c1eb446187121182273c4d109cd138e26884e289cb1344272508d83ee4232844c371211142061079080a0f70dc483d44e983ea13a281ac6ad206941b62be906ca09b0e34826504f871a413a81cc38d2071405e2939016a0830e348205031870a40c213fc37504fd109e26f842684b7083c12d425f841e097a12ec20f04b912a626d84a887e30e341f843eb871a0faa1f4c38d07d127fe10889fe85d30dcc17442ed86e60bb2177c37305dd0cf61b8833c866f0dc419b433586e20cd211bc20d046d09861078260854f084415342ab84220aaa1d6c38b075911ce26e847285cf0dcc17342eb86e60baa157c211055d0aa610882a8855b08441564263841e098a1d5c38b07550e9e1c583a687530e2c1d443ed871a0fb21f7c38d07dd12b626d84ac8957136c25544af89b612ba1d7c38b075d39ee1078e7aa00f0dcc80350958f521bc63f986f08f2f1ebc3cb47418fe61d02849c5f321231d8c3f343af80b615241d7508f81ba0364014439587060e52846c4d10d5a139a381c1eb0f6206a43ac8702a11707dc84150898c8e0cda275c4d109d5421e3d487f18fe61fc273bc3f7080a39da842c6810d1219a283fd07f1459420e26886ad09ce40dc1be5081871a161c28c507f95b20d0c563507d807a3fea19cc37106711cae3a5872a8537082c14d507b8c8e0ce283cc5770412406a7f9c7c10dab1e8c36a472d9fe61cb283bc0c904dd0cee1b8833aa0eb0dc4323833aa0e7063c0dd4e7b8b0e02741304e758d3617b43324e718a3e156272fc5bd0b72146259fc2090102094a4f8c9f1167e39841fb8e7a967f27c459f83f51cc92d461dc851f07292cfe1fd89f0883f107c1f849f19cea39c42008e5e93c327c44f08b51166e0c1459f4b5185f20bf45a849e193e227844ea82fb13ad41c61fe83f91f4941be01a8396a0db08240458252872f14941cb46bf880a14942bb83830412020401a86be8ec71e8c3b1506b8802100c6d450698a0e142432942358d1e1a2c344823505de076c13f50678b520dbc064826c8fa71a7431d8593096e199c2e587fd0ffe1f4a832c6a106f513a626886a909d140ae291802f2055418e291865f0b39418629385770412020480b825120bf3fbc386505d818a1abc34c505b8716137c26e83aea0b309fc04b80e107d9415e04582508e6b1fe439a505595e6164c58e5053a0a614ac2938faca0a73b042918ec285af0db416b46d18da21d7281ac369206941460188392a09f024c1f5504d832206341f5504b8e9a4126402872c834f134427481a7208f1e9c37dc7ff0df541162e690439fe61df2062c6430c821462060c0c1001e0312820c09307d940fe0e180eea07b1914337503b8b52173281cc09307dd40de3aa87ad8f5e1eb281ac1f706fd16be1b8864f0b5e1a62819c4db06e2194434c501b89fa406c2ce42198a420862818c54100920e7a817cf1d205b01b43fdc70f0da31fec368502b840a40a6162821aa04f191c34c502589e6408e3e48710a0431e4440286eca03f1974203859ca03b1d9c3ad438f87060e3a80dc7c50ff21eca80cc65d0be908561028214a02f0814019821aa02b15d42cc501387060e5a808c5770b31403e05d81ad03660782806c3930b3a402e3af87c98fd61f220dbc1b701f602ea804c2c50cbe17d2365c7630d961c8e38a8f1c8d8f1b1c3f285f48d7f094c39186bf0eb60e5a803c61102a60baa802c08f20091dce3b987f90eb5085e01a82090a5a085a802c017001e023407f807902df05bc0b481e0a00707ac0e384e70e0a20143d246d98ee61fe436c50018c4a3ffe37a87af0fe93fee04880ba8b3f18a431686988b370e347fd44f38b3e13cc2cd4ffd8aea0fec2ce4ffb8b0e02741f64ff989ea155a7fbc09104e2097a390c135003e046408080ba8233046408b81e08ce7137c2df84268ce319c433f86728d9b1b3439047698f461da23bcc7790e453fd633e85cd10063fce40287d09fe31fe43b947678d7e1d9a7f7c7f90e453fb6331859c9e1f15dc2ba8f0e8f1b1b1c3c64feb8a6e0e723dec5590d871b0c3de47398d8e1ce27f4c7750fd61e2a7f3c02d1c393f963b987798ff21f1238dc7fb0e351cde36587788e4b1c6c3fd87248e331fe438c47278e6e1fac3934fe38f561b9e3ec86e68293053c0a68028828f05240a380289fc319140c884ac96db0324078437d86d20df24ffc2c902360aaa4f8c9f113fe0c0c17b89e693ff27c45b682f513fd27c618082f305fe27c27efc3ad08520eba7eec1cb03a606ea7edcfdb1ece10147a84fdb87fe0fe47ac4fd9880a3dca7ebc51d0c3e17ba7eac1cd03aa06ea794cf6b058a3a8a72ace551cb2100c7c44e55880a100472a4f2185ba0c6278ec205042d3a3e7478f1d1e423adc15a8f289d1f3a3c16082b3057e3a6a7e9c6870cfe063c19c4f21856e0b0c7484f1d9e3a3a3e79082bb058a3a3a790cea905723c8278ece9d1e3a0af47a64fd180a6015c0f0439187060e427e7c1f706f5) (q (ReplayFast.packedGroup 6 0x316a8d8c31d0aee2cfa65cc6dd0e21326e8d68c9b23620af465c51b78122096a8dac3b70a6e01141cf51b1a36232928d9c3b30a6e39c28d8c52d006e086c38a8763196a404c2008caea35f150c1d64b398bc6045422f49d99672276417c8b44a35b0dc41b9914ea357086c2f991a98f9e1c4a8d3c34d0ff9434e35581f321a546963ab8802a34700dc365838e8bcb179c2f2511581a244528a9c1f50196454c27551a1816e467e0fc81ba8ff700bc29582c300de1fec10d4391808600c403786d10721467609f86a5233707c48ccc1610de21ea427551978336194425650b3a1660dfa8cac69f0966139a894c6ad0efa44a28c9c6ad224146460fa912ca31f04fc2fe8468a31b1c5c385518ba0aa2c62823c1eb030212d4823518185fa460216cc2fd027a17fc16c5189944e2c5c25a8a2e944f12cc2608a26a30f054c23951858bfa18828c1c13d027e2ac28c0c13d22f53f064f888091f2e10147e0517f8b262c8a538c4bd097e12c4538517d93a6164c4e74b73827a04fc5b9517b8d4a43ee0f890faa2f307bc1a686a105fe0dea8bbc371031e07828bac18f067545ce0349126a2e308ac13f516f8ada09228b6c1b5023144f689e8392a2470d6489150ab83ee42aa8b5c1fb20e545a60f990670d5641248b3c74d06fd407e0f386e90e02407a8b2cfe301dd458e090812b0051458638380eea1e707d487980f0a2bf00e405d46ff83ce1bfc0d2515d8086089a8adc06902c945662c28260a2af07940d4510783d6441a8aac03b00f105360a682e6a2a710648a8c7810f55453e08d82a6a0af1a7c82b514d871a12aa8a5c0792203006409a46ef8dde06923bfd1010efd45263828784a28f41c40785145807a02ea8a1c6e10ec94506129804300161ca289fc2f521f944f62ac913b8d861d7289cc03b205e00a289bc6f10ea20dfa89ac547075944ce3c987a8a217442c20c5131a16640d20d5c37d035644be3808754a25b032c077512ba1ea0e52894c7a509d5062e0c5818d0051449e09e8164a24b06440dd47078dce1c1a821d0430831448e0c79074a24307d4275511f8d021a24337511d8d66443288dc6a1068a434a88cc77d083118263048698a22f0f4c88ac5ad083117962f28698a22716b413651118ab2443e361870ea21b191c337500f819216a480750c7869e431a885d07101dd43761a490dca213032407751078982441634f84e6a2070d3c87346678d420df433387e50e9d431632290c48f6f1edc880c79308d543fe03480f08db71b0c36d509da13a172a87ec1f500d243ee275909502c943462d490d08f8f1b0c3e350d18d56434287cc6f10dc943de10d90f58e2e1d92879cfe309d543c683390efa0921b8a876c37b21360592875c14905d943a6068841aa1cf07a42609082a1cb194425750e38736438630090df828a11aa86ec17f09821c0a86dc14b05d54366065841b076e173286bc0c921a5435601e80bca1a70df485980eea1a342e4867d09f0b9543360a582eca197097c19e50c9827e0592863c6a106f943160c884aea187169c20c50c18a920eb285fd017217b408c2ce45cfa09209b22e4c5cf0cee172285dc1eb09cd42e60f490b78d560df285ac6670cf2172a859c6e90ea942c60fb90af8d5a0df4856c7550f5a13aa855c6ad06f942a63d68730a14f1b9c07850a58fae1732823c1ab208e139a851c645095d42862d3839b0835427e3ab87dc8ddf1bec377509da0ee13aa84dc6f50ea90ef61cd83bca133139c83bc7ad0fb5403680680f0a0e31df4371506f8b5a09ba832c0f1201a173237fc0f30dce1bfa82cc78d0ec1415e27386670fca1e9a828cfe301e140fe395870aa05f012c02681e0a03f40fc0d55019838e1ee2807c0ef0b96403637587dca013032c078432584960c92390c03d0e41400e01e900e883f0e3420f4ff789a2400a7f5c3832019069e0f581a69fbf0e3482c4fcf805e40ba5a8c5232031203629590089017148c80f480987fe41c2403c40520dd20160188b508fff0dbc83b47fd86d241921cbc383072d1fe61c190508fe715f482b47eb870a3faa10cc205043106de01c81b68fb31abc33647af841e3fda109c20504250dfe1b4837e84db0dbc136424f8412093a129c20904a5094610482508f4707cc5b6439f870a0e7a16cc36d05b1089e1038226844b081c1124223840e088a114c207045109be1b7826e84d30dbc13443db870e0f6a16dc36d05b509ae1b7826a8437081410d429d84160a7214cc20b05311e0e1b48fce86f70da41bd437986d20de21bbc36906ed1d661c58fde87270e0c1c9445f8712117a1cec38507390e861c283a088bb0e2422e441989ae1062382c7590e091d5e3ac87568e671d6439946f78eb21bda375c7590dd5071e3d781c68e031ebc380476f8f5e1e0a374c7af0dd11d2e3d7876e8deb1ebc37a47178e961c5a370c74b0dc11b5e3a586d68e7b1d2c39e400b8f46002a36fc7a30dbd1e3e3d1878e8faf1f643eb47818fb21e023b6c7d90ed91cbe3ec872e8f271fcc3c947e58ffe1ff23bdc7ff0ef51ed640287b48d9320143644791900a1e423bec8050ef91d1e40287468e7f201439f47cf8f9e1f923cfc7cf0f3d1d263e787488e8b1f3c3a2479d8fd61e723bac7eb0ee91b763f586dc8f671fe43d946bd8ff21af23c3c7f90f0d19f6404867c9007203433e47b99016) (ReplayFast.packedGroup 6 0x1e6465a852118b63294041922f19be339c9068cdaa45f0e1c60b8293005e017c65a8521040a316c652920b0562086438687150ece1d8c90d8d1f243e487469d8d290a6e0e7c35e857508b7116c3d9522d8aee202a915c49f07b948a638b8214a44f0854902d0230b3147be25d8ffca3cb0dd41434799a3de479460b8cb50a42081462d8ca506ce0a4c02f8f1d0e1a1c5438787670daa1d8c361921b17da347c61e921f243a0e1429b8b63240e0e7c036855903da04fc35e80e7022204543828799231d0a4e8f28c17196a148478e91e5182e32d429081df07e6316c65287150ec60a4c9028c5aa3df479462d91ef240a022665a8c5b194a347c29b8bed0142305c29081df07e60d9c1db80451e3a1c3438a87671fe21b541cf839d16c601b40f6813f0196103c69d8d231a5e45842ba84a501120f728f7d1e5182e32d42908f1d182e32d429081df07e6316c65287150ec60a4e1498392a3cb316c11d8c17005e00dc6084cb598b608ec8f28c25196a34d490d87650e2e47bc60b4cb5982e479465a522581060f6a90dcc17005e077c1f9921b072547be0178f1c9ac315dc2ba8ccf23ea358260bd1ef182e484c6385223a44600c40168c3ca447304401a8bf4a44314dc2ab4c17982e31c2027c04f1a91487e60880451a3d487660883b71a3d305e8f28c8b0a3e077c1f98c5b194a08ec60b83930eba1b0c11c8c7718d246cc30f8c94a437479462d8ca507720ed46a7521985f225e20efcc5b047a077a909c03700622fe2903c0810106330c8fa8d22a4070b0c10d520180620e54368806ca07f15f481f906ca3ff0bf41828aa8982f0ecc1dc8c1683bf077c8fcd1f90a42147c63851f99a6a14b464541df83be316a8f8cd65059d47be11d8c5a9fff045435e4d6586e20dcc9084d5381fe352601d8175079601e2604c13f230a3ffc0b04b63808a01ba147cc2d0c3e30220efc1df051e0ac49058b631a92322c15e8ce49a930ac49058ca5183631dc6478c650bba352260dc2b124160af4161823919a92d8e63882bd19b50a3e0ef8ca5051e347c69a8c710a6e08ec60883b7005e086c38786c30ab2187c11c8cf08b1b443c2aa428f83be32942c685dd240e359463b91ff194a354c1478b63183615dc8fa8cc69acb481c6b28c8f006e47e4614823f19fe086c30f870f0d8646ca6b2d2070bba48646a4c23b17f22fa429b820b07060d9c8f78c7d23ea31842bb91f10e1116360ef858d1916362c01b821b0e2a1d8c90083968b1b0e0c6528d6518ee354c10280371a92176c10d870d0e2a1c4c3b187cf100a0e5c2fa92030b1a1eca6b2cc0506e20dcc1ba92191902176c90983b307060dc41b98375007e005c00c804f055e2fe4287880504c61d6c63082091ac9486601b83b3242f44ac10d52158b161eca0efcca503be363c90782b1242a013c6a08d57185a32546c980312216086a90ad20f056230141b8837306ea484e11b85092423046c1574c05994a336c66f8c6519ce00dc6028218a41f32946ab8d412416319467380371e3a3016885823b180948368858f1ca4170dc41b9837505520a9c2848019046d0a4e1d983b90525077e0ef8d35240f322c6c5823b240e3092904c09104c5481e6528d4f076a00dc78e87150ec61fe4900c4011af1178604080a883bf077c90085e1240b08ec6084c1b8476306a2f0c037194a08ec60b83b30bc12d8e01b83832406082c902428f806e0e0c901820b07ee15d45b1828f240b47dc3855203994a0dcc1ba85310a6e08dc0278c1696c70fdc01b8ca504361c543b1839307660a4e11d8c16851f0dc41b98293051e2d8a900c1df04762fe20efcca503be347c63b91ff877247f601b85e1a2563c720efc36703be31c45f48c8f23de178463e51ef806214dc1db8045070a082c1fb857507261d6c3b2875d0ece1ecc36b91ee8bc300c45f48537076e01141c2820b06ce47d4630857723e21f0438485570ab2178c2f085df0d4617143dc879723f60e4c3ad87650ece1b5c1cf918f00dd47ee2008c84a3e300c41db87630729442e01883b70e2a1d8c3fc840507ee442a0efc537076e01141c28ca50d2e077c1b3802f23f22fb469d8f1d23e21c543878cc30daa1b0c8fa806d0aae109c07285c308a6121c22851f9805e0e143658804a3ef1c5c78e510b8a6e0edc022870d0e2a1c3c3b386d50d861fac037806d0aae07b406585c5221547d61b8837523e7161c04e8262a3e314dc022820b0aee3c7438687150e1e1d9c3d986d523df1b0c3f5839f0bc617842ef806f0aae15642d3918f0d4647b63cb87b8a3d700bc15e82189acb14dc1c287670f661fac2be857708260fb46b251e9a21e155a8f3c5770f65479611e8c5aa3c715f41ed51e19416459e8f08b768e7f1cfc8b351e185f20bf45cf51118a42444410c51df8a560af410d51dd89ae03440e351db882603942e18450996b14ac6c74caf80161c52652c37306ea326e2a4805b046d316e6528caf196a316c01b852d19360ac487bd0f72025476638b821aa3af020c38a86df0159475620e859aa3a701441d651d1811615f41ee51cf810602b265ac401196947361a48aba8e871d0c37a8160a3971c4c3e785f0a393041c03c51c78f92165a65cccb9015147161ba91c38baa0a1a8e0c733100546fe1b88375236d46f656c82f9156d46ee0dc835ca37302040564c9b9936))) (q (q (ReplayFast.packedGroup 6 0x34dc1c485770a4e201c35f87650ebe0c6c38b87c9202e1674158865506c1105e2338465082e105480c40cf802e02ea066c0cd019e1af2923c32706bd49166bd924509b2491c25989cca48f136c4e55245a47e274a921c4dd09b6137c1d383a90a0e005c1f846cb806e1b2a920c4032025444e0689112a47f1a343428668a47b0b0c646523b878e487a91cc1eb245e139a91bc037191948d66c686dd880e35ea369c6dd0da548ce35585a703e648c6852837ea45f41dc2e650a5a14a1d4a915c3b101ca1152621cc43075e30da90fc051075148762fe813f0d4e0c141bf87510de21e4c3f88165243711ac1db8624a41f19440cd833a93e70d3c1a489f2a183016c860507b86ae41ea813c6b1204d483618782eca41744ec2ab44cb8996131c32d90faa413012411251fb81060ff491551f58e1a3c72391c6df0e45476e2a183aa8f1f0c9c73d473b8f1e1cea8ecc45f000a0e7a254c645095146b62908f1ca30f161c1f7516b8aea0ffc671911b23b6166288dc08307fe02a281cc389022601fc35e4d9386360aba6c1c53900860892671c0830aea338a6abc537076e01141ce4d1f8a724572366c6cd0e1533d629b83b70ab11b0638d86c099c70ffc1ed4cdf8c22461a65ec01707d932061ac916a97d300cc0178d9e96873114296803716861f9a5c3d05920252d0e38a8763202610046284b358e361c3a592c52d14a700dc10d49d58dfe18824c9c7b50fda18924b0d0c70d921d320d5c1e903551fde08280c08443045411047e78a5a00dc78e46cb8d96404a110c5e308c101ee044820706e20dd4110821f0e161af42b7807b04c51f8e003829c8e7b0d1454946ff8eae1fda088c06b13aa31940888c6d0576325216acb87171212d4529411180d6319408885dd192904464ea8c6d00d631946388c310dfe31a43f191bf18c20c7412291f9070602241ba8371164a0dcc59a82d50442099c5a18c3117d2081c1b38105191e264c2bb81f322c2044439e47e398ca1f9c64a8529056231b44b0831d0bba0a7439a87df0fc51cf614e873d0e15305e0f7837e980b1a9c31087f7146b1d5c1bf49e78d4e0dfa4f2c34f159127560358c710dfe31a4618899186e20b348dd46ff980a319461889910dfe325464085dd02ae02241698373022a0a6c39d87350f1e1f7c23085f50be6184c18289e10262290425d8c8493230dc415882b3237631b237fc6ff12c3045464046ff81120b4c6188105182e320401885e305361cec3c7846106e20dcc4b089d5166a2cdc4c8812903121bfc51a496186e20dcc096813113ca279c4b089ad03121bfe1a186fe982f02241698c810bc60a6c39d8763182d32960f9911a982f404c8fd8c8e88b71b343b2406b80d6116c64a47e7a37e318222dc06b18e2305c61891ad1aca116c64747e38bea1984642445b8a1e116c63085010a1232042ed82b1070602241038577194a000c1658c6d0cbe17d43f387df0fc61d8c3d987c920260e542a0859707e60fdc1d88c770b8631f40828cb5883a1142652c50f08b631842bb85010a1232042ed82b1059631b432f85f50fce1f8c3c787c908c2418c24e83f319491f9e1c18089040e1f2c3f387090b2e17bc2a085390b86184c63b8c8b078215b2652c3f7207231f262dc68f0d0e19b262bc7190449305e0358c71180b1494647406b80d614b42938d3a851f005c05f41df87e6030205ec011003e02f2035c1df06e20dcc6b2914f0bb2143c15882c905960a3c69a8c3d1a5235046788d0508b60e2466182150e1a1c5438987110daa1f3c3e48247182200bc0358d051a820dd414385c3180a34ea035c08900861c641b8837301ca01ac60b8c5705f20c1455383450be1315e044820706e20dcc5548abb1837088412687b2982f02241ba822305f229fa602c65f101b15dc2cb428f86e60dc48a782b1006e0a3c3ccd1d90fd10a3e1b98371229e0b2c6b2828f0f3220341238d12901b176440682471b151e661238d8e88b70dc41ba9208851f0dcc1b8914f056235942ec828f006e086c38a8763202617cc6c984011b050a3e1b98371229e0ac401b821b0e2a1d8c1648d650a0214241ca83b10c26022410e8249042f17542b641df85120224103837106e614e410b8383006e35948a785d905620b2410c870d0e2a1c4c38787190f661d8c3e786c30f32116c14780430772089c0ef822488b7116c1ca428f985a0a3c2f9479998ae0b1c61c445b8766301422d861f0f3233d222dc0890a72116c2aa4c059aae1e660288d5288b7404c2f9858b1b250b1e30f85f2842f0dc41b982170562453a10bc37106e6453c10a8d3b011214e438786c30e261f3c61e82170aaa170c149c10523c9085e6a08d290c3e176c67882c7101a34120efc70f0d861c5436a806d00de156406481ed027a0bf42ff80ef05ae1d04372408998b6305c65a8521052600bc0ef821724160ac410c87150ec6486c0448c3c842f1e6460b8cb50a42316c60282b11836483a0efc2930f32305c65a852118b6329490681df23ea116c66f8ce719b632f4885821688b748340ef91f5182e0a4c017805f196a14841028c5b194a482c15882190e1a1c543b387632436347c90f921d240e34ec6948cc3070a14dc1cf800b0aee116a0efcc17052600bc3cc8cb50a42077c1f98c5b1a46338c1dc87f924161d9415887170431483660b8293005e) (ReplayFast.packedGroup 6 0x136c26f845d08c2001c08581430cb22f5c50681f102be0f2c37686f1176a1e443d483b309d619d4235403f8cde002420180350006147c809875b0f0e1c6427c84f501421a1426c84dd03a2076434980830afa127c110845d08c20014085803f19a633a464c8085185e00ec0ba83cb093618cc164823f026a32ec0dd8227064e0b4415340858eba1b0c3b287170dae100c01a851f07721c2410c8557010a01bc3518303181100fe27c866f0012100c01a80030a3e404c3ad8787093e1184089845d0286042c0028ff101060f64110857d0eba1b0c3b0879f0f9e1d94370856f09ea00fc32d867d0bde17cc33082c30da61c246038c0f180615ec193800f04c11c2628f87748da7000c342869309b605dc247863318160ee45df467d8a3e404c3b0879f0eca1c5c36b861f0cfa055c0bb8c0b077201ba33ec61b0c3e184c26c84dd093619f422086d3098a17b410c46d38762133c26d919d12ce032c0fa84eb00de1e945f286c88cfb136426d8bcb233a281a32dc0830cb3136426e805f007605d40ee857b8bde17cc32d82b1026a067c05384c7082f032c879403f89f219bc0048403006a000c28f90130eb61e1c24f8461022611740a1810b1fe2020c1ec87610f3e1f3c3b286e1099e00fc01d8175082e17bc2f9865b056204d40cf80a7098e032c0fa84eb0f4a2f9c364441782ea136426e81dd8c261b4a01fc66f0012100c01a80030a3e404c3ae86c309b2137401f8bfd0772105c309861f03ba126a20bc4f50ab100fe3378009080600d4001851f20261d6c3c3875d0d8613d41d8803f0ab107760bb8c6a807f000c30d861509f22f9c0ee8bfc8013000c26c84dd1a4e3514696851d0bb600fc309861f19e605dc24d83cb0af2002420b8c748013127c1c391fb0eee1cdc3c68709001211822bcc4dd09be14e429b845f994e0ebc6904417899e2fac2bc80030c2a186c2bd867d0fae15d427a80330762176c28e8c1503ba1e2436185cb0aad07762bc84cf0af61ee43cb87ad0762127c1fe808309b2136c26f845d08c200140a1811308d60214275841717ad02160d080e908be029a01fcd451a5a176c001851d17d6133c01f808519ba31d410281dd09ea15f466286590f7a1f8232cc5ef0be6195433082b1248e34220eec49f0bb614741c391fb0eee1cdc3e7878d0e1217bc22e84610a6614d429b86590cb6050c3db40858bb608843c387df0be60af463a403f9a8a34b424f85db0006147404186850d260ec40ee8633007e34841db8537182a08fc653820700921fd466e8085006631d23fac23f194e081c01d8177014207440ec811b059204d40dd87f506220a9a3fac38706360c9c81f8cc4807f34b404184dd09be0ebc1d383a9194e142401f8051040e3054016808519ba0c444ff4085870e088408a808483bb0ec426c84dd09b6137c5ec8bdb09360e6c096812102ee34845518cf303ba0adc66e46dd894a128c80c46c789ba137c65d83af1ab11b1608d82ac8cdf357c0018d870d8a34cc1fc851d20261d74361866f0d8e184c24686dd18461dd61dc85588dbb136426f86dd0b86041c22a46dd8cde1552363cd5f0006361c3628d3307f21474809875d0d86136426e86dd0c3e33ec0bb849b0796136426e8d5f0006361c3628d3307f21474809875d0d861b7430f8cfb02ee126c36383bf0006361c28e866f1abe34cc1fc90130eba1b0c61180a11a9a011420884d909be48042ab86f581ca170c22946dd800634cc363866f0a3a1562369c3cb09351b1e26c84dd07620ee424d817518451b1601a8d328cdf137426f85390a6e32c41d78d4c8bf71aa484e44cda0ee172a265c48d08a9088624f822088bf1b4c0364229809215041ce400380060fcc26d84df246a31348278d631b1a0fec6bd4003800634da042c78d0d89000e91b8002808f421c31240039b2235bc2ed852920261d843e780030cde17d2001c6c71b2235bc2ed84cb0a52404c3b0879f0eb61e1c38c87670706000c5f9868d0d0a136426e84cf060617b46bd849f0942358c9258cd1045213340f280470cd22f72023c209027e17f422c81610dda1e44364846b010a011c35e42298006467426c84dd0006055c309849b07621a940f88bf3099e137c22f8005021e058437686f50d921fd431285fb0bfe0e7c6a883af1966099c11446c79b2235bc2ed852920261d843e785ef0cdf35ec32e8d8c899735bc6bd80031b2214a480987610bb61d6c3c3845d08c2042c09f879f0eca1c5c0ab866f00be00ec36382b1247a04d40cf84ca8cdf14a480987650e2e19bc363c21b191919be613852920261d6c3c385db08c2044c08580070006117409f87610f3e1d943708bf309b2133c26d84df247a19bc32d86610bda3454363848d17be2f640f884c102c229bc37681b90d92313406580a68d8f0ac4001815709b2137426d84df2336131c5de819f076a04d46a8800d075119be3cf87cf0a5213148ce85ee800719bc6b18d8d0aea34dc1fb8d7b1ade127c3638d910bb61184003800307ba1dcc1cb46c787ee15d43c5878d0eea1d841ee8001072d1afe363876083bb077426e869309be0ebc1d382ed0a120aaa337cd6f09b6137c3378c4d081e413a337d245191a1afc68a8d8d0d1a1a140948d7b0cde198c0d18a2e8d7f363436e92450252492c35f8cd0a497136c26f9249813a161c1f846bf9b1a)) (q (ReplayFast.packedGroup 6 0x148c1ec4bdf8a4a442a5eec1ef22512f6e0f6917297b307cc86b4bd786ea3f7a274c1f509d12ee60198f1c976b0dc48134baf806a49025a1c36f23b929be0689116944f07cc8844a0d83ea420a42cc52d10b11dde0a78776940f052c9064967806e2fa24aec1e9218d07ee0fd9124900f0e0c4034805870620123f9c2090fe51e0e356878290b7136c7f0403f807e32ca42cc03707251fd61af8365031e0cf2087c51f021d1f86296863e8f7b02042bb825085af17fc16b47b9832212b23dbc50b0a0615b23c5c05907511e262a283aa8f0f01540f0477784620bb23bac37720961ffa39bcb4318791c262f282ac8e0f07bc0b046f790b2216c28c46f583d207cc0f7895c8dbb1e743c546d38da610041fb8f7e8da73dd41fd8f728cfb169c06587550ea61ba43b787d721b203c2337c5b70a3113a6064916509d1196606585a7083518fe01b90f68af7024413045318d061a2c33444a183ea4652230c5dd05350ebe0dc907c864f178c23041438d4a411a01fc54d000a30dc62f8cad0a42081401f8385008232ec2ed8ca70766050c1ca875b0f6619f465b42dd803e004405d4143806e317a01fc14309ba137c01f41438cde1534002857b028619640178521040a01041c486c70bb60c9c65483af0f661c3410d82c505ba142431f43af8ade12842988d46864f137426f83af0d8e176c1c4854d000a15ec0a18659005e14841028041196e0c9c33ec56f0aea1284655465b820a41f222fc4dd09be117a30dc02f2359050e0a1865a8af347a410d455183724512298c57d0f5e332216ec2bd058619f430a82dd13fd01062a882b10a6e14e4298854d0af21b1c002857b008205dc01e82bd058a19f408d81350372186c685467d89ba137c33e45798a6e14e430a86c70aa20b0c02045518af214dc29c84f1008200dc363921709e213dc2a891aa8cfb33841d78c9c8cdf137426f8cad075e352a32dc23b1951196626e84df18320ebc5ff463f800a15ec16186150c3608e4654461b807a137426f83af074e416c6508017037202ec22080c28c2b137426f8cf7075e327a2bdc4dd09be310a020c4dd09be010227dc09104bd133e0dc80848947137426f921e8943136c26f809307e1119e082845288cb14dc80d44618412146c8f3423f9b2e361c3318d1c83bb0bfc066c16121360dea002c1dd019a00149258c63191231d411f8c9888b344ec73843d98cba17ba11fc383245a402c40341dd99260336002800303ba033411f8d74819b137426f85390a6e033211fc4db09be0814290845907b215bc1f483f3047e00cc78e87150ec60e4c69f4459806614848fa4415803e04d21ecc3890f66176c6cb423f8762490c6aa83b31a7d08960218fce83bb077400280330006148426d84df044a0fac1f480170a0e416c11f8f1d0aee136426f87150e221b7c3e485e10dea166211fc405047d0c9e8c691ac847f00cc29082051a4215e4696838523ea15dc3d985db1a8908960ee8033000614841f98225033e08fa112c3f303ba00cc0018521044a08fe39191b8844b077400183f30aee00cc29084d909be08fc2cc859d0b8608946998f1d0e2a1b7c3b185e124560e4a11fc0330a4247dc3e6422589b2136c25d8a2716210776002924b000633340198521198a077438a87632481077601991ac83a3046c09a4113822a0a72087c3b90ff103366aa83af196d029e27b85f2810b0b341b240418a7214dc01fcc5f075e31ea004c1f70d5a0dfc81b908c800f1c1c07840058cde000c00483830a3e00d42018005000e356c6b585db20261d6c01f87b3040a31fa01fc4dd09be14e429b8cab075e351a003c403006a000c28f838309ba133c26f8083010a2fc46bb804107722014003875b0eca1d743b387191fe21b5c37086c307ba0f6c05384a3007e352c1d78cad0a72010c68f8225072215642ab85ff0b5204f430d86dc807f14dc0228415007d0216201803523f61dcc80940418006147c26c84dd183e05d40a190131a961d7436183cb0936184c8d94005800a356c2ba8d74807f0e7c2ac806f0c2a186c8f6918e800f0ee428f804103b9001627c866f0012100c01a80030a3e133c809875b0eca1d9c3c386e1007e2fbc6b58085183a0ee40668461000e0014087811303a216ac05381a103bb039c90041a1a2921062053c403006a068407480a683a3136c26f8d57064e2ed2066c3b917de100c01a851f20261d74361875b0e321d9c27a84dd099e137c31f84a1019a355c6a383af1956010c68f82250722156490085570bfe16a409e861b01ce03a480c40cd8c7e0ee45f78403006a147c809875b0f0e1d9c27d8383099e074411f8459019a077211fc4d909ba08fc5dc8327877e351a0eec5ab17de028426c84cf08222ebc2468bd10c2a186c1ec87b883a316ac31f8403006a147c80987610f9e13e425985ef0c2a186c3da87b90f4a0f640df84ea810b00fc6b58bef0cde002420180350006147c80987610f9e1d6c3c3876709f2028426c84dd00be05d4042863f0286351c1d981d10b5608fc232846708220c9c25981dd0bdd0f663b78418864f13642678baf141212345e8861f0c36058c37b8802847f13e427a91d883a3050c6a3822919560f2c0ba868509b21374349849b047e18ca0a1c4dd09be48ea042c17500be100c01a851f20261d843cf87cf0eca1b843ad878709b2) (ReplayFast.packedGroup 6 0x496e29085270a5a3ea292cc5dd0be9495e2ed85f4a4ab010c816427b84f647b2816c02f205a086a929c527043549462929052a413422c4e049b393664822841d0831381493e354922ea14b1aac85290b8a49b0f241245247a2a24452654c1e9247926b68418ca913a124064d68900a42f07bc1829242a413485c9044abf86862afa5c6cb8d145526b618289aca48b3dfc2a9922e995b154c2e6485f83ee07bc42f4867995a270a425c84b10cd490e355837e93d714b48d1491585f60c144f5484b922a0c14425406780ce0592856d0ad206949061da8e6a97132e245144fc1a13e42da5c6c34315892e261a18ac294a31aac2e549b3a42e07bc0f489b2949b29441a2834f149929465c4834314e5240652382f91369219e480886693e327c41a2834f14a127c653b8343171920264f88fc11012101c2018f9aa30b012411343bd80d2154c2fe813f07792cce06580c916651bfe37f918492df07bc0f2896e8f8f07dc27545978f8e165a6b7cd6f09cd37866f083b51eb5476614f91d9067148f62ff82fb19b90e8602483a0a47700e403c4ca18d4e328291bc3a500b932760f28c9c9aeb1a9403490fd038a35d291ac2a10bd1044e2ee8112935b26c417d89ac922b212c17d88469203245417c8900974f100c739437b8d560dea5beca5916fa0d245d34b99896a2e62525c345149548ae38c8d1ea0af164c82b4ba38d4a1a9c5d14cdd8d4e3372913c0d500b9486e2fe89d4a42f07dc0f581f1136106a635481a8a41b15141d3520b8036005c0068231029201725bfcfc307ea3ea252dcba914b60d245bf520993f6079452c4bcb898612ec5e54fc98a4a1b427dbcfa71f920ecc7db51fb8aa638347d9cfb3076a3e8a8fbc08f011a07828fac05507553dae2fe839b1ed611aa8f6c58104bd47a604c81e0a3cf41dc7b951dd835a030a83dc29f20f647660e982eaa38f1a6c8dec4bd09cd1ff618287fc9fef005c1d54623896a06047fb4347868e188a8d9c7970ea94656026815491d704f4662484b90960bf4475518d914e229428c5173873613ac8a890e89a8f032454245c18a12143c2e047fd827e17f40f786a7069e1ff46a387510f261fc490d514985fe2a8a89fc38b19be22ba152c68b0d220a9489dd13b05dd275618291790bda275289dc1d3067944a601e8134a10f063c1aa829f06711bee106821105d119be84386228353079427387a90f4e1bc437d81a902c116ee2dd866ea24b28ac1a78b20a12b42540af4c079f06301c7bc5117802a008c061510b85f22ae2066c2ff019944261a88a1c819b07bc06650d9861208ac86c50fb827a07c417a9198a1ef154c05550ed871622bc66f8896819b0d2c06650d985420ba286bc6830d220c5431950c795960be45555083a3fe46f27d8c843108a1462461c8c11186146245dc8b711761462055c2fb01553b1676283b51d7d189e06581448c47189c33a86229f1f37ec7d883b91f1d138e34f84e2a0b707ac4b744e3897a138a825c09504bd1dfe0688145828a1dfa60fc305183d1dfe1cd86010efd411e34f90faa07f40fc1828301137540fe4e08303152540c61a78a28994f0c54653501986124062813c6a509d540860528a1ea0330a7c803500182a60bba381c70309cd1dfe3bf841a9fd740840b24fe189820d3c6134fdf827e3f127e7c29f20f50b5e09e82d69f8b0e6c7dcc5fd08d51fbe3f287ee9eff1aa42754f738d52138a377c1e50dde05827b5c1c508353bee1dc83b71d713b2e29b91109d7700dc8094e718232055272cc4fb1e35394e35690fa9c8f3f6c7268e4307ee391a70fc6630cbe3daa709ce2d1ad639726cbca7f060a26e21d0c541074136461fb83969b1b054c1764c5798ae1c326c3c01900f11d2e3a587da9af738447d483b51f7135de8e387109aeb07d42758d6f9fc603aa6b5c5412411358e7e18e7f07f23ea26adc1e9069e1ff26aac0330e4617826a8c0330e4600020e0c6310a5d059e77a83b51df5058e0b381bd02c506a60e081a89a973b546de83b91d81351e0f790ec8363023c0d84d379d8238941fc8eca9a2b013423940478d4a011a685c4011c3933ee2ff900117b5338602186d099bb0dec37f862499a7380c70983b31bf1334602c846f075933260f88cc8999b04f489f4cc9827a1a948cc4cc58de2058265dc69b0bda188265bc6a5196707c427540cf801a033a17bc2f7156e0bcc56c4cab9d3e32ac6d741b1836202ea60cc03d183132c638f8769206110661ff841897e7003c5f943bd87360ef423587910ed532b65748305159532ae1da8ea099530bec4de4ca78d061a442b18632983f07bc60f42f785ee0c045544ca183ee011a64fc39b08d532760b081c1034932360fb8c1e989b046c1554c43823204d261bc3b707723e4a613d08d206e1e0a60fc6ad215a1e0a60ecff300d9132e24484ca983306e409a801f0175011e02384ea815f08ac17640ab8bfe1892000c0af000202aa368c03100da1b443fc43478fe21f521a0c347069a0d04564434795760d1c56d4c0f9ca60fdc7284c0998123aec1ff8e1c981310141fb8e1e980f0fe472c4c03812202fa5ffcaf9157e0d145664bf3802e01e25f8cfad1f8a0fe47414bef80a20eaa5f5d20b07251fb63f6862097d325ac4bd8349131d2f9e2939226883f15fc20f4be58a4a3faa163c51d058d1dd60f9877487b3)))) (q (q (q (ReplayFast.packedGroup 6 0x60425d81aa97db032c8694ac983e62a9e06591470cb1282e1df84268fa3010c28f83b92401173e0df85cf0fa126b612d809523d1264687780f090a716a4354922f2521214642988510051225644a914914152256180830513b5058e0b1888f83de44da3e9c115255d1cde29082148df3187c73746c18abe158c28c450f8e6e30c21b3ce7103c10c8628685050ad90bae4d690828003450c000429b8a5a14847ab4297867e1f4a14acacd15ee0c144e242918a0e13fc2b6428d841e4a0a086c60705d501ee638810d0066481c03d828d0112081c1b88373229e336c14b8295112a2a3c14882b519e209141218d351822010c3608d1e852b081c14a828b043e223c657429786e60dd453c828b14f5043603d828d06e230f403591bf19b6330c18e91bb1a0901ee158828d18e22fb4044836706e60dd42878cdb00f629ec5548297187a46fc661831d0642099c68281b91a82286429585dd03d208540d2870d0df21cd4364810d05350a5e1588c710066084c2878cdb052e045469442978e1a1cd403d850f19b60ac42308d4080f7143c66d82b101120b4c678807b059a341203dc28d052e0a54638837106ea0c746618e7b237e09746918d3b187a15bc1c38d810a4e405c01990bf0e1a1c5c1a2807b14fd143e158828d18e20224103837106ea01ac694803307120b241658d6519e234142ec850f1a820974295821319861c3438987cf13222a9c60d8a7e954f0d1417d85f093230ac41b98aa906860d1450c85f1024e47fc4de428d954e31c4044820706e20dcc1ba8a7d1136087c4c8920700662b248a78a9119b60a3415a86bd19e21c3412291f91e392b26553837115762b2417c82fb137e12445634ac9954e02241ba837114fa087c4c89207040e31c4019889b0562084c38686bd02822aec6788313062a26fc56381ef0d4e4a524c8c371154e02243478687187a01ac66d82d319e226446828d411a5e19b43308ac8954f0dc41b98aa6a347149c90292649b030dc473d91bf1a460ffc61e4d5f955a2b3417d8af69a9b14e42ab4d3386e20dcc16482a692d307bc0f989688eff16b43bf4c898aee1672624c38f21220b1a611c20901021af21e6cc891a66312429683cd18464afc8d184db09be0fcc8278d5f07ee36021e6c52d006e31241e6800300823c7438a870f0ec61b0c6a683930aae0fcc2e184d909be03fc2294d4d87620ecc2518d4c879b312426c84df01fe0f349604c499a663124019852d1e3a1c543b188071b014b062ea8454a57f0ec426e84df07720ed400181991a991e66295879924ad315e62b8f1ca06f4a4481b9242a2c303248b052bd86ea16f434c41998a860e9a0cac19903294aee0cd8651067106560ca802899f70bf467d5289a512146295cc1d5095d43960cd90e48c9319243268518a56314ac33082c524ad2ebe2948baea0570f5c95892b29a0f40ac68343c7878e4ade01d817500f14ad604980be88bb176c26984d508b91b7626984d50bb64acc36e845ca567134c26892b281f7023c8fb816f01f648ea82cc4d309aa176c82c8396a56719742625059a0b211721ebc4d709a615d41eb52b19fe21e6a043cfef010e094c0c186bca55f178c14d43dd8aea0f72899c02d00d911ae7bf913308d5499e0689266a55b0dcc3038698a30f02748c352a980b64aa2955c35b0ce14a9e0098021017d3f467e882369df73c3478983b71b913b169538efb1d894aa62a483aaa54f36ec6d983b31b694a965758a950bda2ba28acc32f22b14a8e2f282a8a35714ac8d552a18806043a37fc1f30d4e1bfc1bf529f8c8e0cf294ec123025e423a837c0d120dd42b635690aca5371aac85652998c0a180c28c529786fe07143a886f122b52f6e0f982f9226e2f6a94ad13702c142ce0f990b2a0cb07cc06586ab0b4e4192949c5fd0c491b6688d86d919c542ce85980f09f7304fc7dc515b83da456a84dd09b24854a463549120a51f1abc334528d8cf61732945c30520694a2601083eea50f0e9c90692858a8e1a626f0cde11ec54a0e106827ea50339ec13f43478aa60d1c656527f80aa0ea293ec5a9195949ee0f9837ca4f307cc355867d06f949de2d4826f0e5a32b63518caca4cf16b488a926704dd470626b836f0b5a47041374f6b8b4e1a8c2a985cd0faa1f6c3c98f6aa4eb42cc077516f841a1434282916e9ed71dbc7b552738aa61892938c27f050d49be54a8acb069a2baa453c5a724bd229645288a700511cf6548873d154949b62c183e8a48b1a8c922526b8d4e42b60fb90aca4d3444c88a92678ede1cc2867c6ab219e0de2657ccaf042548e6354923896fb0d1453a4a4d949a2df25d4c6a90d3e2ea292ec52d24b925be0f6896e97471a8c5d150d98c16436216bc2fd05ad43a62d690e8a4cb149c5dc4d8d8c2236320d0c4d70341493e7258e450766390a68ac0511a291e269278f7e8847108c3c4509583e2425255fcacd157e28825c8c4b5172142660b2909b06ed1e763ce875e9ee707a451a44cd8d5213347b94a518d5242642e54a3594a2490a3eec6ab03de28d43ee5089853e4222931c4f90be14986565800915c940b629083b7008a40b25c4cb8915a9497e52890b69b4336841d98da69f770ee41da8fbaa43b07bc90e4a51a13e29428f1c08b23c52e365c68ad6a2572c942968037225543d659290f510b14976292851f1da9) (ReplayFast.packedGroup 6 0x30c24d84a912820ec41c5838d086610fc1e48935125212c41e98faf1f2e38147df80450a6e0e7c80e88048897221406184a90a2a007428185110a1600541c6848b08ea2504243891f0dee1edc2258437106e01e4221893500d224a41e98e051bde100470447b78a22142c44280c30916140c28a84750dee121c48f84a91282251c3db855310c2007400a838d00f2111421c80ff125224d41e98fbf174e3e62430c0c30916121c23a891f0f6e12a44a0838d110e111421c8929126a0f4c4308e07076a3e62443c38d106e221c0348e06910b2214463848b0f29231e442812d1122228435287c70f621d5c0fb830106fd035e1c5838d01ad221644288c70de21d4496488a10d4e305a463c13f25921c1c450436b86d60dbc46648718196032443d90bf10e1221628a85030a22142c7d8487d8d62443243cc1ef0d4e0772061c0c3118d21de477855311fd1fbe2d485ad11ca10ec46e4361886e2392061c0c306c2228435085150a0614442858891108a230c87689d48ccb07c48e3436181860d8445083bd869a22421b0c8a1018614542458027071a0ef48729083055a0d8433281771d1d199647190e710e50ef606183bd0252449a1ded08b12a6238c4a683bd060217b433287ef1975030e09680c290d324848418876905f16b48b940c390d2030c3cac5150a06144428588ba877b0e2c2fe85ff1285030e06183bd105e1e5422487b70262221443b88830aa6220c1c6844510f2164c420cb7f1f8d205e1fa8fc28f2b121c06183bd105e007400a838d0f6e01e423a89490262210443b8817110621f43ca855300d221ec7068df51c0e10ac1fa88789293030c4ad40eb8dc603aa499c4d509a62502498c55319f524661c58dff093e37f2443c5150a061444285838b0dee252441b8947128201a42a98e0b23f521861c5838d1f1d20be1c5838d086e111c430844b102e20b44199083088611d441c882f110e20da430c447086e1454013801d0a06008c288850b002a0e2c1c688611082213c42b84752106110c37b885d10a2221e1cd83d3096e3eba430c0e5086e007400a807910c204c443d486185620e3443088772106110c490891907a612dc7cb912b1d8d21861c5838d00d221841cd87951bda37ec2218dff07ea24c2430c475071a21f48418443128224a41e984b71c091e5603480cb03da04fc7e290a70f290ef60618131110d030e434819f018625541de894b12650ef6222883f088610f421584750779030e43480c310c2254c8d888a1060a356c3a886f10e0d356e1828d5a8ffb032c06491568187067c01180150ffa030c22280ba8ffb445c23a8487071a1044013801d004600544988851123224a43fe88a0a22f067c4a5c3f3071a445c404486990d2252c260869f03d6139c3d8875712ba2282965c38b11ea337c49a51478716451a4a5c94b026221024a5c94b12b704c4442494b92961bc43d48cb692970e2c4a58cdf259204c40f8887d027e05824a5c84b03e204c40b0813d10e921a6434894b12b607c465b87a90de24b240b0494b871604fc09e894aa1db17f42ff90eca5930c14450492b896612f449552c78a9a48e2962c6ad0d4225520d5c34f035513a62748836a5870d3c84547278bc61c9a06bc0d7084d4afe35090b2a55f0e6c87452958d5617328abc939217e234a897c34f22ae44bc8bc528d84be0cd2941c0a509d1199631d86a10cc92e1e01b852d170d49ce24488e2970f0fd45c38220a45f181c1744727822a0c7414e872720d948a60c78334a40f0afc59252058a5a1b2a900c02f0a4e481478e51ff8aea0fdc2cc4c11853e0ba41738689182147f61c68410914b009c00e8023002a2292805c5250b32402c3fc51e9820a20228e9c49f23a146162a091849297240c66f894a924b13042598924a247008c288825f224546ee1c690a2a2cb07d4077514383ea45942735127a24e450c44351b1871604f409f894391f6337c4a15147904a337c41b4925902e420c41c43bd92b224fc4ad886912960ef4492514392aa12d44a751378b4e17ea893d127097613044a65127910212cc43f50df81421042869c6e70f564a42705c49f1c1512a61c684a8a17f16fc1c5838d01c2109a85cc38b071a16cc213508383224532813cfa31be63e461db8f90a0431a2c213467381c219ca086c29f021934de2c98a509813302469b5017860232327f5c2ed1717151c30891d28e0707ac25a870296fb362c2028c4a96d71abc3194b4f81360fc252dc52d23f9293e33f85e893df296c4f78a4f069e2e2a4f7c34316f91806300813f1fd6437a4efc9ef13be0be417a8b4e93fb496c92e8ec10a363afa4efc9df05e627f259ec37501b2026c0f049ef967a27bc17f8b6aa003097c12d8585067139c60dc912897d7020c05447e38a3e14e45f54253863a1f8c1294d8183ea409a6a0c611200111661dc8459021d08de2a48239200e08da69dc405080e3cb269ad02112fd34be00b800f239134a622782850899348e20e92a89a0b02742c3825e8a13025c21083ea8a031424280856c99e310741d54cdb8ece355a661c5fd24e532be1a190b88ef316743bc906c98e30be48934c3da4521fa2548c31d1521306e8d882b91fde1c3480b46098eca404a157c4dd0c1106fe2f282ae81db03b40df80f28c4b1a8c3a887530fe21f5c94686249823074c19c41ab8d42)) (q (ReplayFast.packedGroup 6 0x46146da436b818609ec30382f106d6030a311c7a321de1ffa254c8a500d22072227c3b91e2d10ee0c4817f10d10dae31982978d6a0a1a13dc8a100160dac17c81ef11d2113c41288cb10961e8c0c2c1ef01861b8c37387ab232623ec23f88f709aa04fc364818902fe23e484188748017228417c829700160614412827b1196018447d86ad06c2113c89083bd9fc61e8a1b0c48d018509ee85f88f504f60a0c47f427b904a07bc06186ab04f623ec89087ab0dce03c4246844e84f72094061847f11ee09ec564839b092623ba13dc0c30926113a0c2c8a105f2002c1c690e511f20c6c14088cb030a061e14288fe830b061447a81ef0186061c24488fa830f3dfc3d290490efa41bc88990e9222a4614392906c830b10ec06b842f087223fc2d0853111e223ec48184b10b261332005c29711420bfc0f78369071a43941c58cdf0016061441088e111be04fc0c3843b01ae10bc1b0843911ca168446d88e30962188c69b88730952239a0c3c821050223741c58cdf11be0e3487288e1104207bc464806111c61ab441788d9088213ac46d87a50efa29ba0c2c0c305e2228414b848901860a7c917822b021a074c303907b071a43940c2894f129a061c89392c310fd0616061860720f60a7c917822b021a074c09b838d21ca0e2c66f893303de06144aa8187107e22020c3c0230a22213a0c2c0c30c0e41ec96287c701860a7c917822b021a074c3d887570046144412f8335067e42aa005c0c3052e228417f81ef02ae0bc413d800b103e104c07280c30716337c00e801511be0a0c47287b70d5606143ed85cd0a9a061c02f807901e2124c37388e30f5644820c3c22b0491061606187ad0ede4a4485088e309262362005c27b052e228417f82f10016030c14f922f043a181c83d8061258a1e5489087a5209241bc44540618912030a005c0c31192002c35692728017030c1c690e50716337c49988df027e238430387ef030a061c00591130e621eb41de400b8636030c00587ab0779002e2d6881107021b9c3c0885111c6454c83687a30e520184032800a90a3030c35b86330926159c46c90a111c91fbe0f7836901861b243d283bda24249ca13dc29711420bfc17887ef071a43941c58cdf126607bc1b4827b1192237c46e813f06c20ef40bd86c90f4a1b8c42843bd86c2030c42e81db108e08741de88570ea90d8635686ab06c2238a1ded27b077a215c39843bd867e09a41259075077a239a42ec38b071a42e421388e50b421a2c355885d0e621d54136927b04960cfc19d485da172239435588578f5a1ba4428c7c70f46238c034843111b109ee061802307160e34086829f03a6076c917885104f6109a428c0c3053e04340e981370c0e41ec1c690e50716337c49981ef0046144449b893f107e21ec427c355251920fe1b4818112c11fbe06190bf107d0a5e45082ff03de0be417880c3052e42fc3f780cb11ea20fe40f88dc8fdf228417c81ef05fe0a5c3f7828110491f6632383570fb11fbe45082f903de0bfc14b82f101861fbc40fc29f045648ba3f7c8a105f207bc17f82970502208214bc38d21ca0bc4061884b0c0e207c14b907b1192208447087ef01a2237421d842f095210e447288db10e6238c5b584b1258d207e06380c3004614441c5838d0192032c46488cf021a0a7c42b42979096031c178883f052e42e4142881f01a220ca14bc84b018e0bc406180230a220e2c1c6884f052e207c410810d053e214442bc1d3084e1a2c86542978186212c14b88510912234a428c0c301a2122449c42978186181c1c690e501ae10bc21c85a10d1624bc4a688e312a20a5c8ec483f8186008c46b88e7107e0344086829f127e074c42b922e909f212c17880c30046214442788e511aa043414f80d103a648bc49e885781ae09ee345827b067921460618607018e0e2c1c6881f1042249484580d1067e20cc81091d8909f212c178888b071a439406885a9109e238446e84b3085e34dc46d484f8b520e3487280c3021a0a7c0e9922f043a213c21789370966423484587a5067e412419a824b04d5213e0618607071a43944958d372116249c19f80d70d164762425c8cb0192034441288f50876035c217843911fe168429888f1258a23ec84e85931205211e30382ec8c7318e431b84fc8c4317fc17d8620906f0e2c4848cdf11d120565f88e771f3a0ffc73347b791ca169c46e46d38da63e0c7bc83f51f111bde351893089d307bc92144a9a17e448a225cdf31bfe0ecc706439fa2a21392061c0c30a2a140c288850b1185030e061847b110a22ba061c44b0f2a0e2c1cf8cdf0186225c233c2fd1991113e47780691049030e1cf8477018612a4225879507160e7c66f8467050a007400a86f70f561b9c40a81f510ba009c011844f085a214425884e8889f20541c6844f0f6e215a233c46711411bde65b8d811029119e233838b073e337c225879510960e2c66f86a50f8e1ea43f886f7108e219487b884e8def07dc1c58cdf0d4a466409b813d08e621dc2fb8ca089d32284425800888cf11dc1cfc44b0f2a221406185150a06144428586f7073e126c0f884a9128232dc3d586e7106e24a42588947071a20240508467217e10d427488d088cf24a41c68467101120de1c68441085220dc49a87b78196437c077439f873e007400a83cb23910e7e2258795110a) (ReplayFast.packedGroup 6 0x18ca075c0cb027e01a411480ea8fdf12f469b46c183da01a42aed00d1959156e658918489e31574278855a8a8b15149424007800e1b023f4c007251119260038648832b001c0ca47e5800e4a720c5c00703151f7600392988f8f001c87547b7800e482a2ddc0070b751e8e00391628f2b001c72f4791800e44e23bac00720b9031600380c48293001c0a44147800e051a014c0070051146600385188ed304fc729474f8b5a1dd239cc211041a0c34917472983de4262392c0351c411c7e0f9837e8a2b1a8428a471d8b524a5211bc05b046d1c6e3518cc28c6b1914334410d861a043228bc6ad0f8d14360fb89688a0b1ab45d4436186ae4222191c11b1a650a2e003826500f2423a055c6a70155030e33880c2849b3cbc69d8e3681e71aa4079421f8d6640f2107c2bd0bba46aa101c07904ca0a1a0bdc8eb0ea1030e108889d118a030c10f886d02f6080c167888c8407227446280c3043e21b438d817b92ba1d3c3f2874d0e8e1d440f4851704221414289850d041e090c122824d111a080c44c8361066e0cd4458863502f612ec8978e751f621244461424d85e20c24189889311d6210a10fc8c501862274350871d11321c7c1788243048a0de43a8874d0e8e080c44683090626224c42181ef11d5080e31e86a1101e0844106820311263504366830f115a230490d8842840701e41088203041a083c1458eff1d223b8479383231b9e093410f861b005e021c386471f82621c6c446471d8422083c91440c3913a084410780c3069e0cd40c7886c8e37084474746cd84220834188922e8c03217c48881f11091030e061889c8acf1d543b79114851b00d48dc407980f222dc44482810ace227440c81f71efe1eac3548889206e0bc414687d70dce08342d390090b9a017c2a682488adb447c5b5456791120a0c45e428d851a22aa1cdd29f06b9051606590b281870d1444c40798ace11144448567088610f4245801b00264724366828d041a01e412482f1028a030c49d891310c6032c03482990912255a061c28d115622740f986ab018505162b3843d0a2e1414289850d231901e614682110a0a0834286854d0ada0914917847f00f2246c491890d109a23b417c923280f30a3403c893b1226218c47e894503e601a417c839b0c0101e61468145121e215403c88f2828b0a340a246cd851a08441068831107620ac40985a7105207bc366824922de1534917826305f2208a366c5a705e2098c92185530ea220f43c9831108fe208c87188348d93032c14c467d83e6490a0a2c0cb0b4e05122b3c8890ace22a233ac5a71ee519460ed827e8c0b07cc45345678502144c146802107da4a9c4044515868a49ea146c0e10b7e0a320a2c8ad0a2e1414289850d1156224c0a2918c89fb10b414344f788860a1a230cf8b1d620af4792441b897e422a1b0c19b06c10ef62dc827e85331a9c859422987361df43c8841b0cf6327a0d0c3bd2325060e11384f70531056e2ee83b50a8214a401883830086081c15b82d3230a1c7c38e871b0ed21b543b1873909fa08a45b1806d0726118414c85ab07aa032c0ad81590306068227dc339066a161427d451181264352285cd5301fe4014026804b2005140e5e38a6309762ef2254cb8b219910ee302854a871b2d540048b4487170d34535438180622f921b5c1eb03d2079c4ce43618422083c328833c84f707ac25f80a51add098e35592308397072c6f183b71eed072e1da83b31bd1030e33e9242800f001c06185150a0614442858489117506260f7909b0e0d061e3ee9294830b14a41ca40f383ea403a06bc6a9233501e63558bda80c30edc7a74007800e2282013c1752391001e00390ac803b37641d98ddc802b0ed41dc8f5e801710442284007800e030c2488844800f0184450800705fe2242003c00711420be444b400780160bc400383610186181c2e180150c661a0c06b844d020a47f200ac007001622840f7854d0b860a0400a400b85e2030c00e86070016008c4a8400b803a002c17888a103e2030c3038023121604c44418343215d008e35a85670c65007600388a105f2061a00ac5150a06144428588bb117e222c35685a909d641dc94a400786c2002c178802311420be425488a103de0da485f838b000e451c00a88372596337c00e4015a27e23da003c007114242fc00a8827120e0a0c1cd8ac91215005600388a103de0da485f801511ea209400ec0cb030a03c200ad0bf003a00540ab8079018608ac141884703a6072c013838b071a20cc1cd8dfb229a246441c4027827e135445081ef06d242fc013877d0f2203cc37387ab0ea6464c13186c9031209ec1be90b70cea327c49e427b868a09ec49f90a112b109ee8dd88b284c7030c24487fc81e722840f790bf01e203cc06580a1127a057c3788751195e42dc438833f0375009e45081ef0dda057a003c8a103de0da485f838b120a23bc416891d19be135c065891f087604fc003402389520e2c13d82d10046002c2888263003a00540ab807905e2030c1c0838d06d608f491780271b8237c46f68def1b9236cc6fc82070092150411385db0afa14ac36640278a2a002c01382ad05620e2c3928e031b7e371439491848e4b14540058027055a0ac40618613071614a439285f309ee176c6e18dfd1b6e01241138729966a2c92392c7df0fd21c6438b8a531b5a))) (q (q (ReplayFast.packedGroup 6 0xc21147fb8a5a3aea3efc28b04fd1efe1388d048d970adc365405780ae014c0f04799835a07823c8c3f523a51e1e68d82bd19b1026604c81e08eeb2b9c56e84ad8b262baa1f5c3ed07d6160c256475d83c2062c36b47218a4e0852001c0030f0d1c2600188108a8b000c2a2450b8006142a381c00325451b5e0018c428da3000c59e436780060d9a2cfc0030b3d1b1e00189ac837f000c0df469980064af207dc00301f51a4e00187088d0b000c8fb463f80064a1a30ac0031fa117ce00192ac82df000c0b745e580062ed22f1c0030bc916be001916c8a83000c8bb44df80061e4226ec003205d136e001900289b3000c3ba44cf800616ba08cc0030231128e001872088bf000c34c41e1800607821ecc0030f0e0eaa1e7ca7110910f3618290ac872300cc65c438f8a821eca163c70f0d86488214ec5e3053909860c08702847f00bc88841d9880a27aa020c035072900fe00f8260800b00348804003879a0f3c11f81d902ae000c41e83f309b2137441f849b0762001401f804118ea320c64c85db1891010601f800503b2055c26c83cf09ba126c1d8823f000620fc020883d07e618fc6a28d2d0c3e176c163403f800a08fc001883f007e20f41f98c6b0c7e33ca002c23f000a07640ab803f05620e3c6358c3b1a060af41628cd7106233b21c7c1d902ae13641e784dd09360ec411f8003107e010441e83f3060615643e08763071e31d41618d44858f156411f8003107e20f41f987c10f7e1d8c3e7838f058e35120ecc3d903b20e4411f800508be0ac416182bf056a30bc62c8ce91a3a05d4418445f847e000c0ec83d90d2600fc34286330a4220f41f984d909b618fc6a2861f154604b409889b5141e12d450843d9847e000c0ec8521072200fc41e83f319e6302c68180371d761d9438b83d91876117c8ef8cd688bf20f41f9823f0006148401f8cf31d761d843e78d0319f205d49588ced08b30b2c41843d9847e00120eccc75072208fc001883d07e6147c5fe83d9094631ec1d9838f212207621ecc23f0006147c41e83f307620f641c741d9807e31ac11f80030d0a136434984db0c66326430f81d9177e2f142598fd687b300fc63583b10eba1b0c11f80030a3e01042ac861f19310e461ec8c7500620e421ecc4cf07b20ec4017839108be010c22c445f88be011422cc7fb1a890e4611f8003099e0f641d88041107a0fcc402845907221d9430f84de899f20f41ec83b1047e000c01f83f3099e33ca1ecc23f000600fc41e83f307b233cc1dc84cf900a00c41c88765099e18521ecc23f09b20f3c26e849b025a000c020883d07e60f642f9861f0586116463a45f3847e000c41e83f31a8a0ee4402803107221d9426fc6c7099f1b5c5b143d9847e000c551861f1a8a32641dc912a879f08fc01f86850d2618ca120c21d049108fe123823f1a8a00fc6798241058631d2120c241047e30546a28d2d0bb6136426e8c75005e14ac10d87130f9e17cc309884c848308fc60a8d451a5a00fc67984d909b604a40968c75005e0b0c3cc882d098212cc51d423f89be090442884df1932076426c817509ba0f3c24d8613099e317c11f83d9192508fe2a0820703b214a41c287df0f6608fc64944df90a221545fe8529099e20f41f984d909be01141da86d101ca0f2496048559932214641e87c587e64812267c4cf18f6133c690803f19ee20f41f9852d0c7e0b0c6ac46cb85a61f4a346c2d3230919b617a8b688bdf00ec09a403f847200fa2caca9d153e12cc55244cf89ba137c1e2819885ab14ac15e9258847f15d42bb8c7f2496318a01fc245000620fc428803f047e1a343428669099e215c684423f867e08fc16a41d1858a074216ac83d07e60b543658d4485ab20f41f982c50c7e34fc0e8c2150e261c443e787c90bea13e4831403f807e21441038003107e010441e83f3193231d41c181d903a206e46378661192641e4631924b18fe15d43d9875b0f8a1f7c1c785950aa617ba0e8c003007e2144103883f00821a3434281d110aa31ba0e8cc9910ba1a34342833f0cda07420ecc5db1905074601e8c7507063264641817703b2319c16481d083b3176c637868d09b2076426d828905760ce492b82d50fbe0c743d98c630ade15ea42ec6550cc20214637485190a20014620485190a2000c41f8857907a0fcc36548558cd20212428c005186920de41b8a64847f198411f484f8bba2d42426c3c9093513de0f784f690872e6452b483d907a136c91f884309b22bca425c13f233521264228a6b0966299a422c4b509822f32421caf109662be2147c00d051d20fe28e8521193120f641e883f1ad20fd469f483f88020fec693483d89b6137c827883d1a7e101c620483d8802100c62a40eb83da03aa41dc4bd001120e634f90fc906f292c52a483593e626bc1a289b0906712f46134831823639c21cbc5290802197435f8396905b28f425d8b5c8a27417c93244f7827e0772101c20309ee10dc289482b8d521732414c5931469209e25f9282904b32247f291d0904704f409f855a89ef13dc289c8b701860cfc858889c89ef13dc289802107da4a9c40488a889ef01e413284f68f0f01643c348218d5242ea40fc0a5203d207635786349033037c01448138a560b0c61e82c690230c241878c42901f2c9c5a28b49166e1dfc5a547fd811e4772341c6910d06) (ReplayFast.packedGroup 6 0x468a12bc25704fd29862df867301c24a02529c1b901811e2e6c683a70f16151c17644718b7e294a174c2e908e20b9a529c0e104fd292e20780be820322b417440f581ea040408c473b82661cea251c0f5094509d613a91ec947b0d346464a3b8b52252251cc5a715fd283e3738b6c93e716a42fd49ed95ca2b8c57584b324c127a6921837f17462f8a4dfc9bf17020d245d549e5a15a2b5a46ac8d5075927565cd8b85068a2f4a2bcc5210a7215e2446c53111190d461a88b4714720d3c5ad432985be0ca40f0438b87160b1415c8f3087173b0c15d8e9286a30e2c5d0835114ad0e2e1a5838a937f27c452e48d5a0d215120a6c373023a0532156c69111a9047e15685c10d25047608e811e937b198c76949b79ef23dec32e8f748ebb19847e345b18b62152a171c20d05c61d724d7c6950d0e18ca4d6c57f07d11826370860891570fbc2bfc57f115525a661c840519fd25867148d3b1dc9199e33c866691f323e45654903920627024a9c95323e5256e57b8959938a2b341e68af292af197c81249558d221a2c2f485ba92a74aec9244951869e2de24a7cf451e920ecc7a148d982ea2362285c3cb0a15252e202894a81f7023407d494d8a4e3222422c4bf1089188635386208c9b16dc326494b8aee402a07dc01701f5021e104808683bb07bc0ee4949897e48e24a3caf3215a2b324a2c2c505763a524a1cba10982295a4a0c2e705da084445647c78df61f1a05ac199016924fe7aa8f5d076a376a336c66d05e724fc4ee82f313d924fe17c82ff167524f64ec82f305fe27a249dc3f71ec9047e08f81e0927324e4200840318a124e66be8405188924de35a8632926b375c2028dde92672d3459d8aa3195228f2498c343170524be0f889f8925724ac6d183f71b5124ae20283f91c1124a625e84bf14bd249e5658ae906022a52492d03f13a2452456c4921939a2c6c1828ad4855f0abc22f483390662b92479c8f711e5247e55b8ae915162c0c3bf8b0c90672bac565926f10652426552890915251cf61a0873c923b0d5c43e48ff91fe270247bc8f722122b6a48dd18115a923ce4798a9e9233287c5758ae51fc22b2a47ec8fd15a924565728913a15a2b2a05ad2270f4502c605880b50051244666f849a921f2b6c25e8acc905b0d94416835e921b0bc4856490b86862792484c34f142d241e8568b1a920b36345684903a15a273247fc9d3068a26fa47ed031163923ee35386a1164523e6575834f143d23de1a6834b145d0de6353837891eb2bcc8588acc91e72a4c5528fe1142d0e6e1cd836491e32b2c8588ae491df2a7c8568a9291db2b2c6468ae4919304bc04f483f8a8a23220d5caeb1596287c0d58ae2906720cc56e45038a0620fc53284b51781062e06181bb0076062a474c1950955027e0e9809f0291064e19d819310aa0cda2c6c69b0bfa03448e042198b1a0862394c13d0e510c2e14f830a919b06e4466836491cf00dc3f148cd85962332472c52d19c123464688c0e90f7000c43d81e091a30ffc7ec48cf9ef237ac1dc8f8c865b233c1b9832f065a2342467c37304ba1b1c2c288ce87b30cbc12d83710a8a096c19683d891c720d44db48e180ba062a12dc25d04b6141c7fb48df8bce0b3a418d1e1106224544fc48319062459a3a1c6850aa10b6609e874305b123761668c189163374c79983b51e5d192e294852d24a23b6219ec33d0c9622c23fec03d0ff9193e325864f000d183629884d8899f0dc422f84cf0c191cee092802882273c7c7ad81130e762ce246ac68911a9236e7ac8ddf076a3d8246cc0051a91235e0b78bf2865f161419748d58b1222b2440c0171101234e236849a91a30784467c2e508bd0cbe197825c919b0cf41b148cb9f963eb42018e829193000c1d648c78c8a49b440443eb87d62022462c48d091e0c62461c30d0c6522ee45d8da107724902460c607061a2daa45fc6af0be50c2e18590da9177397473183b71b3d19b65a6866d13f518363258518855f0abc3068518916f07c44b148b389de11d41b348b18c9e1462457ce6f1cce0ed46d5483190620bf45b343ab8a8a0eaa456c60f0c161462455c58308bd22a684a8cb2914f1a8c3528bc2914b3a7c75283b31d41220600f81548b5f16bc0da81af11012286196835c913b18ac317845e8f23395c3c88e509133366c72183b51c8911c602c8470912f01ec60683b91a25224e6bd8c371bee0ecc700444f9df6224c2278dca91270ecc1da8dcc91231f74319487f82da05cc0f041cb839621fc7b8488d8a960312445c09109f6096a444c08f0175185610e808903c2052430a488788f24302442c6890cfe18ca441cb9114a922060aa81e090ff3df41dc8de48f230ee46ce42219d163ac47568e911d5e1e447f4822090f711bc1d448779d660ee46d848758d0a02fa439c11b005121c64388e250a36388a438c5210a4e39fa434c6af10cb03143344863937a26e44e189c70efe2722430c2f7151e2a4c17d8aa290bf25f44bc82fb13191c8e019872310bb00cc5f548578aea468a42ac5e3055521461a28a1a894f129c1f8c58307e1213633184f28ef315dc3bc4649961e2bac5828a8d0efe2ae2257c649095d2126322819c907f13042598a60907b065c0c9802888e311c489a483185f20c145bb414b86e6052c0f0482d83f21502326c3e70c9a4ae4213481188be)) (q (ReplayFast.packedGroup 6 0x2754154838b03921ff401e8c03017e13ec049834108e61b4c11088e7096d0726168820314da27647ee81c905de1a2419c8341008129b606088f3008128de84285e493f7143445b89fa921f1a7c27541d583da0752062c313059a03123a7cc8d121d031618483c90a5e0efc246843f088e0bc410185d70ba608e40628a3714da42b448740c58cd62b2406244b7896e42b43a74b279bee37bc1ff8d9e87170e2c5c34a9b89622c5a539c8c30ea122de0fa88b694db28dc0048aa91382119c56c4a3795aa143456a88fb15aa0dfc60a875090ab2efc42a4849818200f442449d5954626ec54d919d153d24de0d781348deb032406889828967261c4c484b3131d038e04680e28d332a4c6468a9e8b1b183c34c44b98dea26c225bcba1172e2e545bd8b9f165218f42c642db827a0b6a1e7c4b9079e29a453984b714d9248e51b8aa291d71f7449b474f93aa1d3a463cbd317c60b0415f8ed2908b0afc59d46c58d8a3a3a2cdc3f3118d074632f81d08973211425c45818b362c9a159c2b31715095e0c8919e81b3036412b427d8b0209f2253c09b094d21ce10888729193080c1428922917b080c14288bc816b02d424d48c385fa23aa394c1db11910fae1f983ea8e13181c4614615841a18520e8c52303a116961b987088b470be439442758b4616943d9403f84ea00fa622cc4d1d1d194615088ad05da1e543284c439642437456249e593ca2c62620ca7f215a2a22057c0af03b645c261ec3cb249930ee5528a1709822a7a20ac00f082930de0c681ba986b09d422f4c2f825e048c01445e785ba44a2153c7e5050d046e08d8c4d0bce0a9a616c673050d0b6660b82d91205305e55490ad156500fe01f845e982b27344758ab2981f017c1204c0b84560a1a13ec27d20952ff655189bb153e0f345494bf1845636325f5cea913d63d6a5f1ceb105863e2a3adccdb0eb50abe34082ae97c30f042134bdb83ea416a5e9cf291e8d2f2e3db80288ac308f46c642338ac208cc1244a37946e0c144d544b9979612e25e6c1b5035e13725e4c4ed0d7500460088d86978b3dd43f08eb097873c346b58edc86570b84195845e977f0dc41534ab78bba0af4505d1cb042925460648298858b0b140e5487790ee3aaa4a1c1b3156d12e65e984b917c1017602e802883d707ac27545cb8d46172a368c8810da124a66f787f31b9103d689480f5017920de49489429033282c22944ab819201a495f4349906e12ac1a489508e4f0dc439e434986360d2441b44738e4e3e12020cbbf08e63acc7428eab1b62347c22d804088e7259c92d8bc2874b126c1d2847282f705ec1bf40db81b620624ecc12f13b12f0e78e8a5b0e1a3ddc776922b1bc52f064b3852b043646a416a4bbf9c36296c72842c5837e0b1476247878f0e31b25dacf3707f238fa5c3ceab1e460af47bd49ffa29e27fc2f3c5e722e905260a482ee934b189427449458d422f6a498ceb713d63dea107d1ab041e176c79c47279f023c9c7bb8b871d651c0e8d98fb88b833cb47888f9f0e4e3e5a255c9311725118675890f51ee9064e0c992428677064425542a9928a11820eac36f22c103b605280ec8327427c2e4411d823a0aa42e08702823b0cec0c981d50b820472020d25d008125164a28ed305723cea157c6890d221a541574337a15241ba185c29f06161a2419b474f97362cbc4d2874f179121d65828acf068a2b02424c1b310e9006600c8848866741ac6fb84071b3d0ace15982bf18c906fe6698fbb1f2a0edc7d5403f8b0a0ccc01f81be902f205c7e34bab94fe43a45674883a162220a5d4c989014a28a25d3cad516360bec55940c5818a19aa0a3c0ab143101760a3805c8133025404c4ba589e6408c390416d82da2e8e34291449733046c3494b919a6a2b7255ec8931176101c2029026935b0dc48cb89ac80c30e9c1d48507197900765658abd068a2baa00ac061002a00725b2cacd13ef0c1457b49d99fba23860dd8fd511c10bce85882f2927b276449e89f705ea2d925c5cc69057233525c2d0850c652e0e4e9910b15b5138e0f68069019241442714b8180d207d48288cb296ff26a417c8a18968b2d144af4b79938a2dde56682f915591446207851096db0a0c6824b6995b642b458e4b679c3e3dbc3308f6896bb2d244e64b5b8666194a5a8d0091a8e03c25a5d0b113812d2656a82f915652d1690c897c9673431c4e1415182a22ce24f8cc0d185a197c61448df91be27c259ec4051be5050e4e689d11352050c4e54b3b858a3d6a59cc0df246d24d649a8d9a948310744044901920229044d882fd14b9044e0898f52966f25f4856898880c33d5c0308dd6813f076c04f4af192fa2634182895e953b2bc459b8a9d13f52cde18182ff174928065008b37080610147b44b379c9a10047244b35943a02944be4b27a2ea483c9364b0f9caa39447bc84071ee9133e2a584ce95e32a8c5a6830513b92a761808a1094cf45948c88d4692772a74533840112752b26344854a956f048c0d6800300512a767ac8f6907ea3d9a547c031006e36ba538c5d5049102f605e912894d710047514a679eaa0fec7a84a019eb23d542038e4293eb3c7c74f82bd1eb527c690882ce937f01a40d048e39aee3c7241ac83511c628041a189f48f1727c44df46538b0a194a155d2a90f15047608e82aa94cb16fc2294a638aee) (ReplayFast.packedGroup 6 0xc54244817b016a03d4338811d03f905ee0098315055104e635584f6823f1a0452741038d4a1c0207bc0b5007a02dc07b81030dad021647389dd03de2d32020c6bf0f22355443b4013850208e40828013008202d40988319024604bc21781f9088a0bc4142844101f2104404280c3037619c412b90731fba2d3c35d811f11c2141c6a083a6810b02d419f893703c204dc09c40418026110405a8013020a08e41408041063200142228285085e03e408480850ce21aec488841110f6129c1d54085810a0d7419484110c8e42144834041888a234a009c245002500ae0618c2e802705ec0158013020a08e407c828102120bc40ee8671016a2ff44ad89fd06320b4417880e504be0ec421a80410e7a15042c082df0449097e05a8bfd050a13344628b6913ca310493785ed0b520d1a0eec2850ce20474266402b82f6004c082828108920bc4338843903fe1d3405a8285000a047415b888d0395004e015801301f204240d781e1026e0cfc0bd82f1027106a614284cc805704240bd80b5063203e400981af03c200ac1408d0502a604141428439089222da015c17b01f2042400981af03c204dc19f82f1005604e605a86970d322344481402b820a05ec07c82810212004c015833f05e211241a881dc80570cfc1788285099a06bc05a831903c20b7c1af87f50cfe0b9419f82f1087211244d6880903b9004e07c8109023205ec05a8319050208e419f810505e2105409a808506ba004c01583290a5e350446188a104be47b46828507065a12bc35988091366242424d81a9076204e2461c35d0c8e421489d417b826205ea3a6c1bb20e641344048bff03b905ee0bd844911a505ee166867105020c2417888d308720a1415b847502f51c063548b1e86a31acc21c835083bb230c57b40478cf6011a09dc5a924bd04e605a828501ca29a45cd8a09179e24b459783770d5616a43a887550e9a058c0ee86f10e0241240e2813b02723274136806d18461b3a484cb59215a2d1a35fcedb0d7e3c2a483cd05227523de57b80b512b123ce02c815491cf07c40fb89d691a70bc418484668e9f28a48588a1c899b310447a89e50b522da42c9874f0999234646880d715a9234635581dc8e97154c656874b0775230e05a8285159a2b744e28af503de0e2c1bb48b790120962233c0b5050a305c462890308ce22dc0f78ad4916f231423388c315aa1d444f4417b816a0a1448f8863116e48740f786a702f62ac2266c4cd219e2b523a7d0cf0e9e2b52462c90715b122de56b8acf1ed62b42456d12515ad229e58884bb1639223623a83a89107227446948558bc62d6c22f4843a39a2b6a412c08301023c62407cacd184e2bca24fc65d093e20923fec669210a22323e8c77f082106a6646884303511dfe31a83f10cd11836298843b0c191a5e05a8285139e2c6458f8c1f15ad06a605a8285191a295c5ce81a913f119d660e85588ad30b0c3f04545943e2b9c565867515bd0eb62a283ac844b08942b48c0905722582112cc09044a192e4958b268b37020c1ee43e59f5a38541da8fbc86a3166c334432f8c96414a190cbc721622e4a177c09b07d90ade5738a1f15962a0447c877521a10a465678a2306862b02130c2fb159d08c68588a54816b04a405a411d91ee242206ac4012409034e32e893e816b041405a80c3023a034c06a87a2823b041c096811c83fb2c3c47a419787ca10420a5d0ad143904760fe811d0296124424580b502ee0a140cb86bb024221fc34b807b24461c9c687885519d6346c68b8d110bb6336415b8396832f02d4338411d82ee02d423d848f09161244096812b0242047414280c304621134338812b025a122c06182610f4606540cb809b079e1cf440488c7178909863db841d10120d4447a4231885e1044155809b1795047614286710d760a0408e886114020cbc47a411d850219c40eb81fd050a10bc20884a705de341408e8e8e833749844418ae4816b04b41ae8371016a03e443f40b58916041c248848f08f604b40e9833f050a08c41908291047a0d740cd8197016a10bc1f7880911e908c60bb8491091e11ec090812b025a0cfc142916f04920d74860819b032e00a411882608e53005476282c3037d0986130886100291afe6e387d11e11098650f8ae915ca2b8c4538260857b0af45e04625a18209fc238920c8ad32344603450d8a521afa27dc4fb1cc639fc2008e7889f713ec7d484031f8d13ee20384051f45133e32f8892896f1dfc5684473a1820922177c28505020bbc43088f285df203c85882ef16a90fae178831311dd0fa6290851d0a363b62197c8f7065d0e2e2a9862486732c642a98b1a85df2a8c1778b5e865f2a8450b8a95152629e455185a90aa607a413142ef8aa624ca154c36506ba191c947425995de2bdc56e8af51ed62bb2110c50d116d072628689fb03da2672062c67106ba191c33440bd818a080c24781c90d6218d433886690a62421434786470c8610cc5cc843f07d202f4462828304720cbc1ae872905dd07260e48323077e15a4246848f018a080c4628f2105c2175c2e98b990a5e133a0e4c433077e10fc2b48487091a123c0628203039202f4462835f06ca063c2eb85d3047214bc2678689115a1fd412c83eb12b502f60dc80bc83930efc1e5843f086615a4243848d091e11dc06285c305e20ec446282390506))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec22acc6250ce51516236883e8a1308bc13f44f7845a0a1a257c7b7063109de143827704910b8e245923a846b19a45c286430c82001a09cc79d202504be25786b30262048c24584f7190219c40d78e7b0a6219a43478693025e1114221842b0efe005c04b88b324e208f410186690a5e219411a8286825f04c409184af10b613dc64086b30a6219a43478643210a19c473d81af067e122c097848908ea13bc9368509115610dc21c81e1002e05542a282e302722494500454597ae0a1a015c1bb031a00aa281caa3168e276c5a98087132912be24484ae82732bbc4e28a97159a04e457a44af8262140c338833f0372202423a848b15ee2bbc4e284af152d15061558cde8a07104427bc1b90ce113ae56f8acb12fe2fb457344cd8066475c5dc44b780ae0922257cacd027e21e2077c5a701dd0d261a485031789125e0d1806e88e70d2c037436f94c20a1a0a5c245029502ae05a849708ad01be03789a9091602ac5144157871619f20a5c23d14e102ae0a580ab1459052e03789a9143a42b4180812d142d02ae1b7806f80de052c50b406f815628a40378a2f0d3e32cc3d8875722f228720a5c0ab145201bc517869f029628ac65987b10eae287427482f1015628a40378a2f0d3e32cc3d8875702ae21b450e874f08e62dfc19f8345145a181c50d84a3a3b219fc20b44198d3e128c41c414b815628a40a58419142e0bfc50e4419815628a40378a2f0d3e07c427587b10eae12bc51686b5050a25ac0378a2f02ae287420c8b7e895f287418280ab215a28a224ac7ab038a429a037ca1d015628a4856815700de21b41828b7f05fe28b424a88be894707148794495942e120e3208643000e2302239ca1d01564a2c514444d827e456a20cc06f0be621b428a8a1b082f193c38443c183de17f41828c048157121c50f80ab091228b2055c0ab144a487450e4141819216a436040ab815611fc51640ab8282287c0558447145502ae50e8141143e10c451183c11442169c07780aa8783050421e8a1e84c7169c414414184c605044b54263850a28ac2a98a1d028f0c144d24141943a021e0f680690d4e0c1494b90b280df050450f83c1145a01bc51582850b6625ac51181471352021c03481ed20121b943c98fdf08ea28920a3c06f145616d450a85b314460a144b58141143e168434881471452120451292af0c4e1e1450c87330ffe0874503414780de28ac2da8a150b66288c142896b078228b40a08a1f0b421a443529121082e1ea43d287f120921df43ff90e9043a0edc50e8a07028d01be1e08a2d0282287c2d08cad0fb61eb4131896b083226a40378f6b144a12049488a288833098c4b583c1145a16840a08a1f195a1f6c374806903da1b0480480c90899098e1e08a2d0282287c2a985a1016a26a450e81ef060a098a1e0c3c1091228a2114c0cb201208a437143c189c2021c1b7c491135105061b78141092a28a20a0c473028103be06581ed01dd0dbe1b78a2b028226a404384311446168421e8449144225ac0f680cb143a03be1829217146a1d54374876f083203ba1b7c9a9088e021a0a0ca2d093228b44d48493010f28a41e0836f14560504043896a86df28a41e08a2d050a16cc246836e87830f0451440ab889225aa037ca230b7e285406489a9015628a4037846f88de4592055c5bf142a16cc51585a10d2210c42408a1f144a32b42a992770faa08743f8871b05e2433450c80ab143901be4d48a230b7e285406485b31456168434881f5248a287c2418a251b02214c3d487a50f56153c3c990490dce1ffc078821d008600b40378a070d9e28643b3839d21c111ce24783c1135111be37387ab1b010dbe4b58a23143e01a420b869f0a6228ba0a0c285145607c40ab86a909c21a2c2d086911efe1eac3eb85cd0a9a0f045168a1d0e9e42b419f82f105fe2dfc50b856d23b22144517408783e21aa42d0886f10d64a442fd87a50f561ec4824877d0dce1f5c2e6851b010e28542df8a23082e454c32c919100ca0ffc0418cf50db602b2043c51b03e213441b780c90ffe419c8b280f1008614e42bb802d010201a42ac87bb0e321af4043915d02821c12226ca150b7e288a1e0c3cd14390e9e2d4903b01a2410a1a8d15918690d1e7e0871c865b0cb45cd81ef14110cb60fb892e865314ac50542e5959e2b2c53f84b715510ade100836684bf46bc23942578a860f04678422588de23ca0feca7b155206844bc41dd839629343c588351aea2fa20d4c069120505ee37b8ab881ef39ec20840f588de126a020c0b50945004e07a801302f603dc02081f9234206440c68fdd0472030c09788e10c5e18ac208857f212d010612280f502f6004c18a8671023a10bc22080f7088a0fcc178828501ca08e414089fd08223414020854524c22bac32e893082f709140bd81a9210a004c35781af01ea10bc0fc80f7088208e407c887b0a5e104430680210efd06a6009831501ea05ec17880f9088a07e41af8541026e0cfc0d488ee81ef03d4009831501ed06a605a8285120623444f240f5848a03d201fc03f200103d60d4867100260c5407a810503f20a040d4848905e20a14839873d099906a60828013050a06a494785310c8619043228489047214bc246844d03ba20243f4841d0875077619f88f483530bc40098489067e0a040d4406d80da3fcc67a40f58026) (q (ReplayFast.packedGroup 6 0x3ac24d80df02d60bc4101801711d2024400f850b0142044c060813504020fcc33882b105921a14122833501ea07741a44113804606cc098868502a60c62075c02301be05ac02b808f011a21fc01e80cf0406005c4748091007e142c23a84ed09de22cc34282df066a044c0758131025e1cf446a82450395044e048802302d6023c34282df066a0bc4046803d019e03ac09880b3025e1cf4369850317662ec42f6858081d700f42d240df81be008c02b808f011a21fc60c81b901820fcc1588459067e00f40678203002e23a401f850b014201bc075849b0286080423190070e860bac09b80f5033632ac37787e102fe044a075c0df037201bc0118057011e023443f80c1067e00f40678203002e23a401f80a108ea110c21584ef09d61d0c09b80eb138e273c4af9279138103ae0f281410dfa06940c08afd160e03ac4c341418de21e4c0af8069130626347e2898482373e9470783b51f69037e0118057011e023443f803d019e007c01f850b01be04d4060867107e6033c101801711d20244050811b03560b3c0a086d716422c8c56d8157131d0506158832f05d62bc414f814102922f1475a8eaf1d6e3a2c24f8eac829301bc83f8835010e01a45698adb097636e20a0c32f042a1f8438687111fde1f240a4907f106a27bc0348141125105263f08bc51ef23dec784865d1299046e221842d0936150417581178dae2da206fc02300ae023c046887f007a033c01f81310166036e338892512761b5c57c405781b6451401e80bf087a110c0118203185e06b40d980570aa219c409181290262250c067803f0a16037c12482870a020a2c3db89e1188a1b5c5518b5716c2278c4cb86f71681037e01e80bf01b645142218023040630bc4a180cf007e142c06f40db8046080c8a28c2f035a06cc02b8129026200f44a180bf019e00fc28580db087e29c4488831881b700f4011850b019e00fc8a28129040630bc0d681b300ae036c4a18c3d01bf04a40988203054e12ba06dc49b02a21152067c093149500fe23c8489091a12440118203007a00fc31480db0baa132c06f8117002e033c4a18c2c822f080c01e88e9235e109c34585b70236045c0aa8029016604d491a8006823714c434585a107e615341018023007a136c00f80b30d0a04d40f182b1000e17a422c82a300de046c8c488a6823701bc5e28a4d0f12310c27240df8406008c0e681db011a037c6178ba281b7008c424828f08ae34a40ed91af0ba2109a01fc491052e179c0d98123035a008c2858203007a14bc186803f0d06221408d83230b12036c159411b8406024425b8028807f0a5c1868491183219c42f3833b0366048c0d68023040600f4315862f023602440148149007e0a0c33984ca8293015c0a7814903c209f442a411b852e0c3424885e71832122424680230a160c4408d834087372554213434185e219c439e81cb11d90c3624885e7036606b423c8489091a008c2858203007a250c00190c10846023405983670c4e0c44538429788f212242468491004600f409888891ff64514067808d0a5e0c3444283230c4a0a5c1d6430d861a0ada191c2030d0622142138589056723ac26542938bba1b0432f875c8417082c7ff4267829e0b9a035c3c908a1008e14985d5050a099c011832301120874050824900d60b3c1594323a37e1a3c34381d70cd22332159c1750565099e8df82850b861a3c34380a10646090c0bb88dd0cd60d04133807b2426044459283e90db6362c1cd85fa87d30fa404485390e221c3c3e486c30aae0ee46148c0113e22032133c089040e0dc468d8c6d1a26336468b8cc1181a47ac01785210a7217742bb80430e1a315c2fd87b304ce227c44d8ca510350e6e6c7865f1b150d061b883410f0d0ace8df837106e60e6c4f08cd519d632fc1598a90873746fc0eb81b907351b6e6b08d8a8daf2d9c7a68f470cba3d2a08dc18f02360cd234ac2710491008e34a802323c91b3e1ba837123ca10e412d46c18a5217d235fc0330bc11af61b6836915511a5e28c879501b1026644080988d271a1404882df13fd0bb6355836905f617fc8d2867c855b08746c6400f803e003c12a87de813f027c15682ec8cff08dc86042578a5600bc9014173877e4aa2006ce9b0d261c543b18f310d2e3cc474d8f410a4e1a4c38a86df0daa00340728107020a375471f867f1a763cd40b98d5523aa3c0a006ce9b1e6200dc7a085270d261c443e487150dbe1c347f8800d1c7e07641d8916b1e6e095c6ea86bd1e6a0ecc1238f3e8d7b1a4c3868ff1001a38fc74d8f31006e1c5436f87110f923d0429381d9076245ac79b8d3b23aa107478184510b86404212bc3b107720ed479f8f350baa32d2006ce9b1e6200dc7a086930e2a1d8c35e800d0072375412b8d911e6d095e74d8f31006e3d0429386930e2a1d8c1ca83b9076a3cfc12b8f348d7b3cc474d8f410a4e1a4c38887c90e2a1d8c3868ff118063c0c95a8f3707ee47fc42c91e30b860ec420984508d3310047f6469787e61fea349ce9b0fce3cc233fc045076a44ca0b9ce3f1d363cdc5da885c82db05cc0b6466f877e348a234c797038e40e423442c78a42186c1db82c682e30edc91040418372010460c416d816a05b204dc09b11ad05ae46e81b902e205ac5d146279032115a306c66f196d17ee29388e28b032e3c4cf8bad0dfe) (ReplayFast.packedGroup 6 0xf5c294845d18a6311c09cc40102724aca04dc09b0ee6364222ec3d708ba148c26a8035080a416480987610f3e13946b644d588ba0f5c26f8d2b0dba34c21d0c4d709aa0e8222ecd3d07ae35cc22e878d0ec22ebc6bf44e5880e4aca26fc4071a610fde0838bf6804f00ec01343d79b2a325c6a180d51b09026e1fb83d6812f025c04d42b58072033a07fc03901fe033a0c1c2d3056a060a0afc069064643e40af44dd850a2b5a26dc5850735136674f84051d4d133e05a828513be1e2433644bb83e649d225cc0030751059603481ed0f521eac37886e702ca071419144b78006476a257c6a31095128e29390bd1e39127e14385bd0a11125e1438309015d125656c89c115ae1bdc554448380de07a40f3897c81330c545b540238046026223ec02311ad119e0118bcc8083008c020409b8046026a231c0230a890d46011835088bf008c441432b80460caa22dc0230afd0fa6011887a87b3008c2d743ab80460eaa1d9c02311390eb601188108007008c001436780460d9a1cdc0230b3d0e3e01186c686f7008c3424375804618fa0b7c02302dd0dce01185e286e3008c26f4349804613721a0c02309b1046601181188677008c22f41e18046078219ac9d10aa6273a07bc57b01ed0c8e0f690fe863b07bc638430da41e087c0fd82df80de0ade4858842856706fc26781ca808f49142a98046855f11f45b742a786f61e0c5e742418aa61832030c41d00c1004e01180128443030c30384a283af0bfc56541cf885e13f20ddc1ed2136456a0c5c5b514c9052e0e48fa882272b5c142897c8223223c3834089822625bc25c407b80e201d401440238296022403d8023189501ee0a5818b039e02246128c8b00f60284157824319ca33f415a8b7d0fc1022604482430222073c03d8bf9056e30a2088c089039e008c1218bf48113022416f808918d201ec05089692409022608881d7016a090403d91e5016a028415980350b860224647840503761f8a0ebc07b0296044401a8089043a092429c830d03ae325430f82a70441075e03d81d7056204443f0830d814224e2110c51f2279075e0a58373135e27820e7c111029647e4044807b00be062c10e8373039e088407280b503ae184c12482cd0631088603d814b23f2062c0e791e501120ee429c80310b8608842ab84050f861c5c30d8c8e839f322c0e780e50619073e0e7830d814247942e18b7d1b161b6c8d141cf81120cfc34381cf06ea0a1418688e51aaa0ec41da8ccf1a9e0f64367842f11e90c362018d7885bf008c61c425d87960042120c14b0482022212dc1070491075e02180310a3e14e41dc86748317044403d81d70a3e052c1b88375006a062c68b8c6d080a46b40ec8711112e1f2408391e50b86404480a8cc123e634320c5c07b006a075c0c58c8f235a1c3c361825d0772096c614425d94b601ea12dc07b03ae02241218cff0a72147c1b9810723ca170c2aa861302ea0baa0c5c0a103ae01ec1b881cf06ea096c2b7857704ba31840ec83b90766300466380510316125c665425b80f6101401a81d70a3e096c3e587cd0ec61c5c0878393235a2fe4153c1070375096e03d81d70a3e10140a58089043a0dc41b9859d0b3219542e1873d17fe4794083844504920bc418a846683af052c6c586db029601ec2928d13191600dc78e87110f921a646bc41bb876631dc0288d4882970a9c0a582df048a31a4088825b00460f242808c6d01120dc40e781d706e60dd40dd8c850346240405a8d6518ca0b4c5218a45147e25b45188a47063a419c396927c854f0b7c12d8c6d054e316c39342a785be091412d807b022200d415382b10c2632548f885290bb2424c809411182220b7e03d8023056724e4902425b80f6096c2968037048a3c7438a87630566008c403850e856f14b401b8f1d0e2a1d8c40342b380f6096c29680371e3a1c3439a82af0112339c67f82d3056a1f4c6b8425b848e01ec0118c31054e096c07291c4855f0dc41b982cb229d0a9e2018c8484b702245fc8043006a0dc41ba82a723e6323c63e8fc90db20ec41da841304b631da153c03518c232542f085290c110a5e30f8cf485170db42ff899284fb101c733426f883a4102129c5330ae2406a110c3b90fc50616286818480db0edc022806c83c714740f142118a3e17740f1c66103c5082e7f787350bba094a0f2c385071d078e2fa90911009077e5829267151907760f8878883b716a413741cd890622fa0e4c1c907ee0fec7d141c99f3210047df41ab820a077a0d4c0b5050a45f20d2c0210d2d066e1c4820a82db008c0b6416b804605aa055c4990155055e29291fe82ab03842ac41538046142a07dc02301f5052e123814a82a30724270822081b316e406c40bb807a02ec0a7c1b300461e620a4c1f709c226cc05a8bda8287084432841418a562ada09ac49522f5044e0f281e703d2258a07ac2af0fba126a075c1a9166d037e5668a8303422bca06dc105019d03061da8d6b08b61fe205ec9a712ca266c90e89a280af4304238927f0c4900fe011803d019e00fc02b808d011e21fc06f848707920efc06081b9026202cc05e80da8183037c24384770046015c047808d10fe007c00b803d018204d415b843f18160c2461e40bd816604c40d981b9011a080c01180bd0d2614bc1cd845281bf00f4067803f0046015c047808d10fe))) (q (q (ReplayFast.packedGroup 6 0x20ec57a41d380de1264585857b139e04fc0e98b19025e2c8434d8ad7060a04420e9cad70af6074c5908079019a2bd400484b110b62c4a0e9c57b139e033457a81d30cc9033656b8581163203342bd83cd139d033658f857b139e160458c8ad7019a0d1c856833f05e201e417f82f916422a8455a834504422b12066c58116322b5c3568499161615ec4e7813f00de0334550810d09822c843ec8b8d068d043656b84991616422c08680088b03160421e8ae68b0315ec4e7849916161114215898b04522c022bdc48b0af515fe261881e8af704b40948aa115ae11cc1a34499893211ec4e74569a15a2c622b0c2450ac1126623c849908ea2c6224ccb1f196e074e3d8875725162b5a086cad708e62a845c688ad0ad204347e78ab505f20bec4e78499163d04360e9810d091e273a086c305021915a656b8ae70ad2074c09689cf243a043617c8b1f021a2ad22b4cad71f9e2ad417c812d139d09b63ff914104d915662458ad487f70d7451b836486670ccc1fd403f807e03f400943fb9b4a2cf470743dd8a6e14e477c432587f60f72063c0c703860c9413f4465870a14742324557883a10422a0cd051ce513b637c8e6a899b0ffc26640bf877e02fa231c52720210a5e28e829683cb081c0f242bb8d12118a149c2bb0525117e348845e882b30dc20a44638d02118a26ac2b11889131628188df07350b9e14f82e6887714cc4c643af8cce497a0ddc4bd20ad053e34f91bc81bf01a495f81c5037500e606f81ac805300e426283af029e00a2135c5a904d50f9e4da82ff14b90bf617f8ada82f7263c4e98aeb164205ec591403789da259c7f38db2806b091c1f3810711b205d41e592b708ce19c4121847905fa0144244805f110a1ee42ca843b006e135401a85410582389a21dc6d708762eec5c98bc70ed2281226acec305823aaa01bc03700660b0c733443b914a253c01b884487cf041c12183cb256e091c86b84d50a5e0bf41f3843b0b060f84947848902620f3a21dc2470796041c95b820321ae14bc028804f0876090c475851911220dbc08fc2a3023d0f9e10183e707be23ac22b86b711210bf617e8e6100663af217ec0370e4905a60b482fc8aab062456a4551818a0d9217ac6070f8d059634f8165048301a489087ab0dce0c8c0e288a882cb1a7c0f8816505e20bd417f8aa912fa044c7bf87a520921544566828114fe09042178ace848341bc417821d120905960b282408aa3164c4f98545850229fa0b2c16509c2231494d869f1096137623c8ad0848328f408941658d3e17b4181824102ca138493584dd166d05960b29120835b2bd4142898082332acc6468aa881871a9c3518ad681232c344e8898d15d208a45814029818641f404881ad036621cc014888b04e604622a0ce511c82386c2a085691cb5150672a8e5089ab014426a45258a861492299c0a500dd14b60a4836b14b114ae2fc86370bd61a6c1eb87ec8a53041401f4525878a334227fc1af036a078210bc50709fe085a291cd971515143e35980c487230e44932450d8c5e1aea285c0130491142625e8a9a8a07193c1cd4501819203c48389114899b149c26644a5894a2d0a27ec0fd011d13b601a8031006e3662275cb03138e0c1456744cf83e607b44e040b1910a4a3a03cc0b10d5e0bc409792ab170a42142a684eb050a13b403c86010df6277c2d484ce89db02c4178823489d7080c11a40b1a5562492015c77703f2048c06180b1005508a609f81ed00d208a20d8caf309822be20b7c24b04d1023655f90b0808300ec02080fd0aa206c4046816e89b7136c00344e5a3ce20aa071c0e315a90d1e58c90b115ad038e1a38a8880a7014c07141d7952a075c4e144df8d4e12ea26bc285007d116e242921e84df116c207826e89ab012c21344d397e60bf48aa804b01750ad64c68979056a2622268c65d0cc63dea1a4c85f140e2bc20dbcbf3007248ec0d881b70691023e01c808e899314a480944c58122457a23ec4ef040111b64da89b1060226aa234c58d03490a2e13280790f29024e049828a85db024c176445d812611a20eac09303a90fde0498ff4838f024c0e343f58126200a1ebc0930f690e860438ad4846b1abc11a42fd809a455215ac95f05fa04f40f88cc512fa1d449454257816a2732118cae504621304575423191f208c20a9c015122904e6575898f00d2274a05fc46d00c1023e05f808d011e11f2067cba915e5026e2158adc8127024c1fb83d702a614a401884d5056a026c09c80cf1ace0fd480983a10eca1c5c12b40cf807a033a04dc153012600c426a83f7007a35fc04d80cf1ab90e861eb852920261d843cf84d309a204e42628d010cc205ac68c42b587ae321c09c8c9082a7117461f83d71a7a34c40a98d250cba0fdc26984d1056a13240cf8510856b0f5c69e8d3102a6349422e8c3f01260fdc3d087170a2206e4275409387ee11741eb8093187e34f46988c1302a60ad4692415387f640aa0a7c04d0096053a049c4d707ee080c0a98d7f1842321c01b809b1aba024c28881ad0366048c1b8415387ee135c0a983d719222fec2728d49009e1e6c0288c5d0ece0e8463c415387ae00dc09c81531855135e22e84d5006e30ca1fbc4d7020a11741fb44d788ba135c26f44eb9a0e31ca09cc5290271135e01884d689cb100495944df820a30fa26bc10509ab) (ReplayFast.packedGroup 6 0x256c0988067043a10d403080b5050a033403789210a4613ac25f8337104100960368239004901b6083850a80cf001c015c061026201b447e8067016a26cc56a8281005501b60338131016a01844d9825700da038c2178099226e2c12071c13100ce095c03680b500c226cc04c80e315f212fc52885a905022a32071c131016a01844d9806704ae01b404c828113e628ca04cc06f09820d3c1d7406d816a01844d9806d106e29442d4854480db02d403089b3085e44dc567406784ae019c09880b500c201b456d89d3079a2da48588099164501b6098806f00da0a140338505050202d403089b30b26441c3d8875712ba29fc56685a9085e49145678ad9105e1372036c067026201bc07188f900da439c56540e3826201bc033844101c6164c26092c31599038e2208581026201bc03380b515b62be41e684bf22fe106c0048099862a0cfc16f8221170501b6098806111f20c82033c061050a462c2208ae504ae0a14030918b085e11040988281016a26cc083806706120aac47e806f1512105c57f80e30eaa15343b781cb255e0d8c80c8b0880cf095c1428061231610bc09888fd050202d44d980e5013201bc544841715aa27345598b1d15fe038c3a88755027a163c2a986f10ede168c033806d21d1026605a8b5c8057018414280cd02762a22012c10505020a140668061016a31044818025086a11044a38e4707a200ac56a8aff0ace13a2015c1f1215a3dfc9238ace804b018414280cd016a240c62085a90042041c48a8153073200940f889f3215a3dfc2c387a5000e1df45b48bab0b2610bc4a34025850a03342d480b500c2240c56a84e903de161451a8755000e462c3b7842f03c100862a681dd030e2b52000cf431c8203947a38a0100024a8200dc061050a051a003c007003614c410680070766096a00dc6890131001e2988631073618a4323800706b600ac46f40078c6214c41cd86450c8e042407c80b5000e008400d80250e72067423c8366841b0834083801304690a9e7688e21080a3af206bc0f900c20cfc27f813701ad008e011835084b304c447c4257850a03320ffc061016a2d2c12b4147819a165447a406188ea122403081470b560cb41408439020e092410e80b5050a033429184eb01a241bc93b8731161a1dbc95741d38a46499c275406183a60cb40828449088a07fc0308e4683ff16ac083832d028e00520e9c489016a11144e2828503fe09640e98b9c84b302d422281ff106227142d5832d050210e414289f716522e545cf80d1054e0ab493b41ff888a16ac05a89c5050a2bdc0668acd071613a20a3c445016a0a142a6848903fe271457b80cd028e2b320ffc4490912085c222843903fe096425b82ef23d1096614284890a9a0cb41408105087202d412c8a0110120f44066852309d60e9c061c6ab01862b6212cc445065e16ac1968281020a10e408380e504b232ac44c88db072235545418aed010649a212cc285089212242228439016a20c42b082588b57111422485ab15b916be0828a008b5704142448449065a02d44338a008b4b3b4471284031d810cb60838012860b07246b142a7860a2e745cb8f6b172906f614280cd016a11042228555037a161a06bc0b5050a271419681610de21d441538b9b01ae2e722aac285019a240c06b8554877b10441de9096853b04a403c41158a363fe42fd40fd822a0a72014c0fd0051082e2bb820a86f30de43a887f10c41167e30b861d0c3e0fda2ccc5d70d75165682a859321622b6a2c6c3150469161e4628915008e2b542c2d243071623122c0c0b503522712236ced107fe388222ece2b1dd21014773442788ba1f6a053c521014e08fa1f3c3e1084d0ef62c383bc8607248c236830307cd136626c8e188af71aa42d485cd0b9e1e2229ac5230b5224844a48b650a6903860708be083ef07cc0fb89888a3b032c233c5a7208a430a1fad02304350da623390c9008a0da21e0cca705150da6350836925263ee41e085fd0a3a488429b85eb0f761b0c3b387b30c721fac2d583f4844b0c641af832b1a8107868748afe83834a9449840078c8619040038884813b07048428b6b04720c4409482030139070610185630abe21a2091c2030baa02c418b82390622027604e8671035e02c43578479024607043fe84b9084a08940f0409d836a19c204ac095013a109a2b4c9c112be18144e34535938a273451d89b885c7186429a9110851f0a3c17144998696405a233c1ef0e06279a226c6030bd1105e56a895d163909865578261160502ee2d386a922a50046008915508ce17ba026ced9009a0f2c013404d9f963eb40268e8308064812026c04b009a005c07e80ba868f0ac436241d3860a2f52086cb2d138a2ca490e8b30819b15ec4e78347019a105c58f40cd83a6067c0668af50912043220bc30515ad0d1e1a381d3019a2bd42bd89cf09322c2c20b898b090e2b9c034844d0de61b9c07644178912112458f857b139e12645858ae7243a2b5a1a3c1d3033e033457a810d963212fc08641d395ae074c58f806f019a2bd42bd834700f22c8420b84bd0b01105e2bd806f068e01e459086a1139e07bc45e81d3163e0bfc55082f9156a0d54562834506fa1d543d68489220a2c621aac355053e421c7e98416868f074c58f8569068e2c822b4c06f025e15a21a3c3470b03122458c4347819a)) (q (ReplayFast.packedGroup 6 0x1a8495f84bb234e04f43d0802d0eaa2d0c370807f015904662e188c9050a048c11a8671062a14c41fd4117867e15b2089c3690712463a086c3590ce104260008456820b04f408840fb891a221a076c47504bd023e7c68f771d6603547c3403580be013c05e8035011e04141428283090601bc07180ed1abe2b349358af681db0a14076898d15b22a2c35680c904f503b625f82850b861a9427387ab0dce03b4089885f24d5038e4c48ba715aa2a244a88b1a811f041401a8399017a013c142805f085a023c2418285050603ec0718ad5020f1a9c58d40fb850a170c07d8b51022649ac4c640fb8dc61b9c3be8753206a2eaa047c42d17de151c9548035009e0a1402f834901f62e9a01ac08f0069041611d84a8817b04a405e40fb850602d60fa80b503fa360417d87ab141e29fa07cc1f52262402205ec3cb0071027e23d90c0811f00e4216845a80730a148aa805101ae023c141804f00be126c48882eb1a2a00e4842833f022d00e614281510baa170c5008039082210b41e88105118a240c59b8119010e246a047c5d50ba6023c35a88850be5023e14282830baa001c101804f08f2073c11a805f0c92218c17291830d42023c82380e2811f2d7417c81fc806b1754003c491009e0a0c2e1805f0072023c02786b509ae34a4142803504762fcc30982030b8600ec95b82f500a213ec319852f110a23ac334864d0c06001c0088c4d127a19b426a8509054e083c7db4007856204c41e782a707ba001a047c4d714020226141804f0b86017c01c404f891610dc223808f009e1ae414282830baa2fcc221805f051e03ec5008089138a174c11d85f31b1a043405e80c903da0c8c37286f121922bba047c04f086e0a1435c844705062fcc2ea84430b86017c14780fb140227140448669155a2b3457c89450359022644280f90b060fb2027c04f09120baa027c285088e1754297828317e609742778443086e080c01d92b702d2023c027837105ea099c083809f07a2413429184eb15e20224072410786620e3a082c97f15be039454040fb81f6391c56e40fb850a0f44565897f15be2a040f980e481f3170c7238aed159a06b43648af681cb1404607926681c72b544c4814515fd035e269812902d203ec8af40b7805200fc12440b595b2263458d81a115150266052912c810b0a0c540406d80da219c49388f1067e049c33888f880db122c43340618896011e7d983b91f21008606480cb1655004e3f382130e6e00cc73140078a420862000c001002642b4010800100da018457940018002001c05a8079008e00840098001000e018405a8079153a22541818085083500860008021002642c419f8670810b11cc5fe4021850a03341968021016a01840038001010a06f2010c0b500c2001c0008085085e02c451c8021139902163368a9d0d9a08d2009c06115aa02d400989c0808f0aa43384013800e2a4c14280cd0d52004c87d8aa880270a1406681f10002004c303828114fe16a43c4854d06222daa009c2d1050a03340f88007016a249456c8047159610d414081f1159e32dc3d2877d2092011c53f8bab20de12bc2ad40018002001c05a8099002626ec4e9834d03fd004e05a8061000e000404c801b002607e404282ff152e02dc0a390b0813302140038061016a0262009c001010a001c03080b5002602665668a9315aa270456d844102ca075a009c007016a0184000801300372a7c17f89cc8027001c08e90b08003004c22080070002047404c8061016a006c037891915aa2b6c26080e28037004c082841107a202d403080011366001c08e83770eaa1dbc009842f21622bfc88a82811511004e0038001023a0184042806f0362203a000c00102120214083801b01ae004c7a54001820a1044220810900c223c407283d1050a03342178109033e03e40828099000e018405a890316d215540b2869d038a04dc56a8aff02c6119c416800081cb10bc220810900c2041c0a991a1094e06440c689ed083e091407281ca82a702d403080f9000e20b409b8554821304240828007028f0cfc839873c81cb02d4142850d08be0cea04cc00700c223ba042c00700c202d404c8085050a033454f8aa50fde16a41408a78813301b4072809882772b6c17f89d281cb0a1406681a90b260bf2071c1652411026603683f3000e018405a80991a52075c07182c103fe0bfc56a816515b5038e08383e5020a107440a4099800e01b405a848d124901b619685ae80cf09541a8402580620e52003c067000e092c0128131016a01844d98285019a02640368ad91596154c140857b14fd026614280cd00c202d4490858680db0a140668067000e092c0128061020e02d428b87a52092126c009806d05d60a046c68523043a09aa036c02500c202d40338285019a04c44d9858680573f042e440078056001c0368025026202d403089b3050a0334175858680db0094015853102620d840368099085e02d403089b3050a0334037858710ce13ac4908f7f0b4e1ec49228757158e32bc56c4099805614c403683610502009409880b500c226cc14280cd00de161c43389210a6a154c83f90b115b101b636681cc804b04c415883b1088200942a6856b020a0a04122823d065e01b4030810701ca23dc49a845d24aa1362036c061016a0a14066853500dd009603680670502110403080b5004a) (ReplayFast.packedGroup 6 0xa0c5668a8300fa054c1d8821d0baa170c9548aed11263b1493385ad0aea4804311407d886e2b34141807700fa02b64e2808395062bcc4df815280fb2b3403b807d0103175421b85c311263b14094806f0fee22ec932871115e61f2488184f280fb01dc1d8809f14e101de26b85d500fa01dc71189eb1cc501f62ea8fa913d63b5203bcacd0506008422384d7086617542e180771d7e468c5418aed02a607dc2ba80e480ef00dc2ea89fd0b8607641c98dbb0ebe252c3e48e8d1a0a055c76440499eae3a947b681d91c9500f62ea8049007a036a024c14b0392205a020d2a923ea09fa019c029048e0352014ce9f01aa3d5c14d8041009200cc721836101ae00a403b8f0508b20c42019c04901aa3f6c7ac8f510aea010474f829b1eae08ec5dc84cd23461c8c773870d03ce14e438c8ff119c62a9c804803321e235aa024c0d501fe01f4782808100920d2408c404981fe2802019c385006608ec5dc8ee70e1a01240f28fef0e32308c11385d9167e042c1688d9281033d642bb80ff1c86020474f82650a26094203ec0d501fe390c020878f1e863d5450081a300f9010606a804101fe390c78f8f591d3e3d5c041870d13ea0d8439a80ff1c8602b41328d051e0a3d4c1c48326815b41847828e7b063603f47a9408386ce3d62020cf1f01aa3a7c14d8f510106390c0148f05015a085415882b900823d0a056c08b1eb23a7c14d870d0e223fc405687c900de3d548f78324815b035405e8fef02461fca041cf591ea215d41c38f1f1d3e0a6c7ab820519de00cc7ed808306ce1c3438a87111fe21b7c3e48ce303b602b488d90150b3a032c31d81e701e2171c2e28aa70dc60f5c29b85df0f650d9e9328e9e86c314e411d8ee686233d0c7ac8f550cc63a7c7a8893b070e3ff43bc90790f9a0c6c2ec8717068e1cda03ecf590cc63a7c019829b1eae2ee46a887150e261c4436f87490f9202b4426807d0b8e42cc422835284db09b40b2428d828e0c42136c04f1a51076e1ff859a81ab377c6d78dd701aa376a0bfc7bd0d7e0a3406481db03ce26420bec0c902fe05f413641878bfa11ac0e28186867b19c40ff4147828e0ec419e435b891a051c19ec6af013a031213bc27706790cc609483d8806b01dc01a409983ce0262061c5c3018500ee01d833081c316fc070416d825205b21acc04d1c290cde028833686ab12540f0415f83da057a186c33f0619094e28d82528287050c080435180d21062181c04d07c908c61218038830f434c8b24149846205240c3830286230c4457b41c3834e070c8a14221839608841f3434f8506326a1a4c5c31eb23c1474f8a631c850ad68958eb6822b186c8878114830f07cc0c3400180020ad203fc00100fd002e000800a81c700040714341800212ca19ec001093d07de00081f6828f051c2c6433b800215a219bc001078d01ee0a3807a866300048a5409d80020272196c14706a9004600080108643051c262405d828e0172048c00101210c46000843a82f700040bd4303800214b217fc1470a050bf60a387e485f700048e140d78002035a029c00100a50be6000847c85eb051c26d4139800204e20b4c00102d10bbe000848285cb051c3fe40cf8002033a16ec001092d08d60a38234831700040c540f5828e03d2160c14710790ab60008c0a80d7000403542ab80024552075c00101d5025e000809684ef000413b42a9800213da147c00106dd0a1e0a3886482a300040a8428580021bd2080c14702010a060a3873a84f7000416e426b80022cd2133c0010a2109760008af084b7051c19e42598002217a12bc001168909560008b36846300041b54195828e0652110c1470b75086600084ca841f051c3d1420d828e0d02101c00108a90806000820083ff00044c741fd800225da0fcc001131107c6000895e83c300044be41dd800226320e7c00112f10736000897a8397051c28c41bd800225d20dbc001130506c6000897e835300044cc419d8002269a0c8c001130d06360008984830f00044b8416b800225ca0b2c00108a1058e000845282a700044c041478002080a0a2c3f5129904de08e8126816b000402f885f016a2e9a09ac3d12231049e6d88deb1bce03546f1412384ca04660008286822f008457341138ce2044c1428a52822710fc33885d500421ac41f98655050a080c2e190850a5e219408981170ffa3b1444982390e522e9208bc6b10baa421414282030a5e2194089842d255205ac12441138baa0a140db823b048600d42d84085848602f203fc151118a2cdc48180eb074204d465b4021804201fc036808509162452042c07f15d22b2c036828512fe07cc4f387550f5a1d443f887930de21d5c45185c31386044c65b8ae108ea2b92010c07f159601b41428085086e0a0c08b8443172225fc574802109bd045e0978aea810b2b94565807f00da42b203fc6b5091201fc142811705e20c544198123018901fe2448085085a0464565811705e20c5418b807f050a05441c6800909ae2edc5e391a70eaa1dbc88a83d10821045e24485d511e2045c12c926e80ff0464118807f050a0c5c0a8831506220bc45658119085a021493783770eaa049c3b78bb7177a2dc45019115027a1292093c2f1122501fe24e819f050a0c5c0a8831506220bc45658119085a0fcc0428283215a2f1c4d08b33176e2d545b88a03098e)))) (q (q (q (ReplayFast.packedGroup 6 0x41bc39887ad0ede43a495783b7031a035428b81f9090211fc12e4053806a0084029812906260c5c03781fd03ba126424581f880a70bc401a802103e2095424481dd243a11d40c640358042001c1418035150a032c02982f1215a2a242218a8300ee26e4043806915164afc0a38a8c80ef0bc40038283150a032c09483170a66137c5454053850600d40108053215a03545448069091626e2029c007050600d454280cb0042014c03b89b904520c8c54386e708fe1eac28b8a8880ef1244029c283006a00845458523060229e4094848b00de2a24858910306862a3448e8a7c806b00840f9800705060a1401a805316a21b9437186e70e8241243a9807705e229c410e862304d219dc33d824b06fa01ec275848b03422bfa03dc33f000e051c582887512ba0d340378a99025248a419689c705120b6c5574077a57e0a6458281471605014e003803500a62c1403489c7004204a4245806f22062bfa029c035000e01a44e382850042051c0948b0300a60bc4130830114e22a6410e848b15fe464c85887a5067e0a44824816f0615014e00390ad09be2bfc299844315d900d601081f3004e014c1db806921d21e143be87330eae1bac3d2906f144e145c10e8a7105e21c7c4f383770d4200d42218077025e0a3203bc6a111f60c5c4e940538b5a001c142802103e60a0c5a885010c461b8c373821d20921d4c538911305e2092c81a92bf05320ddc19f80350886014c57c83d309ae0c3458b4053828e087c57b83d3162900d601083b1017e01dc58e4021800e0a0c0138acf14fe07840108acd08862b540fa805316a21b9c3d5803480a707840fa83b721d21df43d28035921e00d2027c1e103ea12d40279009076e0e7c874404f83c21b9c3d584a1006b2b6c6c0814715b100861d8800707e634a427081e1159e15644e0822908ea2b42003c283086610dc0108007006a013c56d8a7f03c22b540a380c915b211bc029826a809f001c21b807b163a013c03784330042051c21b805280f701ec02790ad000e01bc14e81fe80f7013c03780070866008421b828300ee2a340d08129027101de04e8053853a04a403f404f806a001c0cf804f0d5a12fc20d84730686014c05281c280a707fc0fe891d0399013e21b81f9000e10dc58e8437086600840a38107086e067c027833f10fa2e22027c42d086e067c067828317b22a2201ac42d086e2bcc2168acd000e2be44868053050610cc21b842d0042013c01a8acd0ba629c404090c1069e18442f2808c80a70a0c2198437085a0084094804f815a2b32003c433004210b421b8283000e2b340568007085a2b3421b812900de440c5794035885a090c04440078866008421685d5086e0a0c02980770486021411d8007006a1fdc027924f02f202d44048421012e053403d407780ee29c40298433004210b42ea8437013e1fdc03e409f8252014a03ec04f013e22ea03bc0530caa10cc010842d0baa10dc09483130fee013c08e83650f21014e21980210baa08c402980771126198c0304077883a135c4044053850610cc010843702a2014c53f81e115aa138c4e040538d4242c41be81f9151227343aa80c90dd20c8a027c06f019e440c135403d86ca04da01cc243009d009e01e843f007a10b4029807714e200e4038802680a74aa411d85c3022e014c2ea8ec480a7014c03e83d1082200f2029c0530172044c1b282b1016600f41f985d50fc23ea205cc053022601dc2ea80b31eda01f404780b91e360b7c18d906d1fde1c349038fa88173196c029c1130baa02cc6c480771eda01f401e83f3017a110c53882831c2204a410e80fd02a206e404780b91e3646dc0c781b300a502e615f802f0116084c3868fef1fe241b43f983db06360c7c068906f11fe1cc40ac81c6816701f401e83f30b8615d407f8be680a702e405987af0a0e1854216805281ff17542e1803d07e601dc03e810b011e215c07f82c31d020ac40dc811306c903fe2ba8527202a480407f87cc821715d4293901524022f9c3e682bf01ff1c5c3f3803280fb175407f807d1f5103fe01e83f30baa170c07f840f0216118c2bb87cd23461c5c3f38e6282172db401e83f30baa481478940ff807a0fcc2ea92051f3103f62b7857d1cb1036e74b85dd072e3b3a03bc03f007a104401e843f0506341401e83f301b601dc2ea824305e2170c08b807d1b76110c0bb80ea80fb1f1401e4077807a0fcc2ea85c31f523c4c5318ebe807b135c03e8077007a0bc4223894681b7090c14185d50b8639fc6d38e23240215dc2ba85411c6901de2ea80db0fee13ec03b40f1867e0cf205fc06f05e20cfc1a583eb00fe0c54041c671023901de06d803d05e21754566806f00ee020c4e28313062e02fc1a58a96817f34a42d9806f159a07a4047836506ba17942fb90b119ba2f42041c077159a0a0c2e18083022d01de2ea843701b601bc56681e90fee0a0c01e80bf00ee170c08b815315062bb40788069138a0c4c18b830f152e2bdc556834b247903c66dd850110ae369a06dc283007a170c08b82f10252036c56689c501e204bc0a98af909562a0a078c1290159036e01e803f00f902fe121803c80ef00f412180770baa3ea42ea92051da901de2ea85c3022e01dc449841d017e13ec69486b904dd01de2ea8840807b036c01e807681b701dc03ec5d509f501de0448a7100ee) (ReplayFast.packedGroup 6 0x2faa085c2450dad042624480c9807201f412283c9020e18b4084810b046a0d7c06482fe82173a3c06483728213158c2af862900720a2c10682ff06be0d1a083c0ab02a224942c3405d82420172081c9c7017607c207fc3bf016503f655e866f101103e67408dab0772399a07bc12d007103be05581ff15b62c8c0778b0481e7025c17540f1873a1fac29d84e4804b1a742c984c3004903962158ace81c7418478940e18222466c56a40d1800e30f410e8097091a033617580cc819f0c4c01c40c98b7e01ea062c2cf1d1e00e2059c0b300f503062c4852f0395027e03d83df00c900ae3f08f588013271400480aa804b15fc3ed88012169008e50980071421002600489cd004612244e840238c2600244e6800713a6164c0118039000e274c4e0834d0049008e01586130012273400389d30b2607c44e084cf004a23fc03c82630326008c4e3407985e2027c1754025804a07c2015c6130012273400389d30b2607c419f80259382133c19d802b0047026421889c2801307c401281f50012274c3f786790376274c4e0834d026200e2004c02500f213841f980650046272c25880091381009627081f107e614cc3fb80c50192164c2c889d300de272c41384bf104226e43d3877b103a274406083d108120fcc038841d00ca0ec42098e6907960f241998e790eb60092064c3f309c207c43fb853300ca0ec403880f300de26e425f88210f4e1dec206840b07a219cc07083c3060a192c28f80250eca1c5c30d8c08818b01bc0f8853309621aa40c081a681830fcc27081f10a66019403881f50ce60e641d181871391027e04b8c10810f00fc0dc82ce80732a4c043803908622a6401c848b010e07f404f80ab152e26ec07784931545027e043843d0071021e043809f1545021e54a81fd0072021c24589ba813f122401cca93015607f401c8bfd13762a7c3548241091a2a5201cc1fd153e027c50681290071027e04f80c10ce1027e0948c3a80470324862401f8796035200dc3f30fee2c3a00bc2a7080e342a003c007090e01d423a84ef0d6619a43218531210a18d4338812f091601f4062801b230e45640118673002e34bc184825e8037055404f86d107dd00664e2815315ba2bdc0438acc800f1acc097842b000e007c13d87d0800f033c33880d1025e00643598669003614bc172864301ee0a1c11d8006819f08f406740d1825e0b3428740cf825e10f43598489042e14c4287801b026603dc3ef82fa803310f42158019002e223200cc42b087a122c359812f05f211d41ba84b90752191c00c405393ce490c02940c98a6219c403e80c905fa09fc8b8808b08ee0cc2066c15105b22312064c10d1cf5030619f90b1153d02fe4ab9028817b198c330835881733ba47ac80c11ec102d6132807c8167155c03240ad826a1bb2003c00704ed002e003800a8157001c06640a5800e05ea051c007020502860038354813f001c16e4099800e0cd204bc007055901ae003806a811b001c055408b800e0aa2044c007051d021600383388107001c5e44081800e1dd203fc007043101f6003811880f7001c1014077800e29d203ac00702c901c6003816280cb001c0844053800e2f52027c65d101613e4194404d9c2e389c4278e2080833aac761865f1d8100e619f8082806b0f142a18040805b07fc0e6834503c1009e7ac8ea711b644aa010c6630cc2013200dd11d06ae0312003c0070506170c0108117087e111c00d8acf14fe078456a8acd03ea00b44e080270f56053c65b8adb06b62b62016c5c30042123c08b401b8b86008408b848f0b86008408b844703ee10fc0038283006a01bc0168aff03f22a2457980270ea600e403c892116ba006c58e832d0a2a2b0a01cc1f706fe0ddc350833f0ce22c72013c5c3004e1b9c3c0912d2012445487480a107fa0b1c236402d806a01bc01c85c30042045c21f80070506013c3978781005a06f40db906f043a29c41788153222a0f445378191218a20ec0ff402d809e1b9c003828314ce1ab42e18021022e111c0fb8039000e0a0c050802d014642b41788a71043a014c1ff83fd07f2139c3d2904900ca148c83784ea80cb170c01080270c2613c43e18717235a3b02029c03905e229c410e803500de01e42e18021000e0a0c01381df03a612f430984f10f861c5c8d682a6805b00d401c85c30042045c21f80070506009c5768a83138a16b41e684f10f821b7c01680f90c460bc410e8a70805b00b45ee91cf222900d62e18021022e111c21f8007050600d40298065009e1b9c53380a5091a256a032c19f15fe22d454488b915e6033c4e685ad0132019437190490efa41bc889911521d2208c2be808b02fa0752029c19f0b86008408b844703ee001c1418b510dce1d4c4ae804f0506001c5a886e32092170c0108117087e1fdc01c8447004e175457f8a8915e6033c280906f10e236a41ea85971a99013e3d585168073170c01083cb022d00d60fc81530836440c0784021800e0a0c01385d50762008402f82430072021411d823100ea01c40a4806f006a2b3c53f81e115aa03945a8804f07a21b9c56987ab032a441c8518ada806b00d45a886e30dce1df43d5849100a62bfc54480e3255e363458440538d5a07aa01ac1bd036e07e4356882f031a363424281dd04b249aa010c0070506009c0108035037a06dc0298a71043a)) (q (ReplayFast.packedGroup 6 0x914007802f002a008c04381ab001e00540438267001e005416682b1047202dc78784a309a217044db40238032008c0298055002a093400782cd056200bc92987110f921c3438c852705e2081411c84fb161e19c4049820b0cbe177408a81410b16153c04a87b31b0649548b4891680ab0ec403a8a411579014e0078023159a0bc41848313138a0c540f780530ea21bc402a81ef215a058409e8b73055e2dd202ac069035a0e2c0ce40238046003c16682b1005e494c38887c90e261d2438687190a4e0bc400a823900b201e40068ef71f4e399c60d925509a2068c7d58d8300aa15e203cc3f303a10166208867107e600540478eed136e360c4a68aeb04ca0164784402387e6003c158802f24a61c443e487130f9e1c3438c82cd06260bc411c809d00463eac03c8ef28047003c1668671056200bc92987110f921c4c3e7852706260c5401180bf0cbe418c2a9926280470edc1d8801901f23e9c0df802309c202ca04ec6710762027204ac0931de2202c716409384fa3e9a041cacd138a07bc02987510de205740e2813d216606a203cc527005e003c1589063017e197c27a84f90ae215cc8ae85f10d46024a011c521109a068c33185c51aa22bac3a58069004501568b48352805b1c3438c80b51b05006e78287bd1eb100560078015048a04b400d8015051200b417580550792020a02ac2eb00f20ec400f80070dae0292016c01b00fa02ac03c80150562153400c86130ce215ac1908029078216fc19782a3042a1c4c3a2805511fe00b443a806901960354832815f027a0c1a02ac0290156049c02a813900d21a740f081cf04ae041200dc12d002a0a7c150807d00f2158411e8019012a006c1198565078a069414080dd0f6d006e00c849b000e04c416f801b024e481404ec9b7027102561e0860705ea02ba00ac015001d020e05580c303622aac5658ae91386133c39f82d6802b0b2400a407f815606c45558acb15d2270c2678a730cf9005600782b100fa00540968019049244ac4fe82150e261f3c115821d00fe03547ad8f57014e184c0148487019900a65558029027a270a03fcb39091a0baa00ac07d00320924115822d00f204b41d88019049201fc06a801501da03aa03fc01905d619c45c180fb056501e6165800e80e70ec452d40519b3e37dc3de8dc880670ccc3f0402580323eb47ac8e651bee3e6c30f823f09ea489200fc15101050066007812d003100064ad85330001006600c8095086201f402880330012090c02f801f00e6001c11d8247050204c429780d900fe0a54055806f04ba01e407782b7004901462468019812a00cc15584fd02d20144244823b0486006413680811401025603e809d00e608ec0198281078601c40c5809508e102760328033806610f4019807d0486017c00f80730476091c1408125026214bc06c8201013a02dc1bd814308ee465204ec0d9091a065c03f86710b320bac06c90d91822050c329846880ff0b2c08082ea8067012c215824307e60ac402f807f08ea1f840338032809701ec15580510096035c0b48d2f0476090c1238411013e0f8420f852f01ea0e94319854b0442047c04440838b0e02aa040c2eb05ce0222033c06d09d602ac12e80910b4e032c267855c80bb3ea40718e6280b310a44a94055815627040f89279138d00f62b5823d048e1584423805904bd00ee01d865d0cc60ad4268403b88c2197c76987e11f4d00a60558acb167206244e140219eb6393c08684051edd004643088c4801f0044007800302da05d4245812b0166104403d83e30842083c045805c8023003c001848b00c9003e2478002800b121c246847707e610a40074003800611dc24684870009003e29480ab001e27340fc8b0915e62bfc09f81ed0822169c06580ad02c1003e29480a3001e0f44208800910962bba007c0ab001e212c081400f8156063405d8afa800b02ac49280c31206038409f8b09215a2b42001c00f0076000c24480b9000a2214947847900720474010400f81720014001848908f200e4007833f0022008603e88f10d2a015c394400f8006122405c852f000a22143dc928f0a5202ac01c88c71fba01f4005807b00ca03fc1a081d7027619cc159869d07c208ec010894105e619b45548ccd1381001600182f10912001404e800b81560954481891516d2037c1a88ad4800b000c317848904860bc42a8867104aa240c48a80690079000e08380070172003c2978239007e090c03e8083000600a4002807514820062002c05509de105421583bd001607ec00240298072020416283f324de0702001c107000e020c18c8239048601f41af8365031e000c040841100521a24307860b05c242043fa402980ce00a4152828a80530cac2a5825a8007041c003835f06ca063c2778083047201f400182bb0846019c1128056801f041c003892500fa00a419b80d502721b5c294835f06ca06d4500818f0032000c15d84110856108c04183ad0cde003c81983f08053249405c8029020e001c05580c3124a49bc5658ae913864a9408883791ec6208c55580971dd500a600a805f01ae00a44528a012409020600c8abd254a0204465400b80160fa425383aa80ab109402a888c817301f40648007090e0cbc1228265048e08f4084892501aa04e4085852906ca06d40d78a01003210ac25b80b9021a034c952410d9bc2) (ReplayFast.packedGroup 6 0x19c47438e931d7238747618eab00823af410385dd070a11940d182530ae6297c03b8a7714920bb40b5401380123b5c06d8ebe801b0b3401c40098a5200640048967001e0ac411e832f04361c3438c800d002a0f14009401580e600360118015001208f400c800d01aa0084174802500ca01d4245841d0c962de2012c023002a002411e802105d2006400680d5004a10ac0cc847f005900960598021801208f400c8967001e0ac4197821b0e1a1c64009800d0065004e0118019001a035400a8dc11ba21a346f6400980120efc00980090046006412480150cfe08ac0118019001a03541998d5f16ee02344e2401380460064124800f0562004c3868fef0012152402d800d002a0fcc01283b121ea008411b8758804b002401180190492003c15883f3001a004c3868fef002a19fc3f080208013009401180190492003406a800f066604b4004402580460064124800f0562004c3868fef001a0fcc01280191126104400c88bb0046092405583f3001e0ac400987110f921c5436f870d1fde087400687bf00c2113c916817f1bf1009687a807d004309941388050801b0084013800d0a5200a2006c00f05620094006912b002a008c7ac8f2f1f523eb42ee8812804f0094006802f0046003c1588015004e08f4197821b0e1a1c6452d8044804f00bc00782b113fa086c38786c3004a0034013912b1f523eb414b8f92804f003c1588023003200340134025804200942948029005e003c158800d00420094197821b0e1a1c6400c8023002a14a411e8045006a100c08d402580460064124852901f900862948021047a00bc00782b1065e086c3868735001a005401287e11e5e3eb477a86cb1f410096011800f056200aa010c00d005e003c15889fd04361c543b180430e1a3fc401180190492008402390f51f520efc0b98d2308260092023c015004600bc00782b113fa086c38a86df0e1a0064124800d076219fc1388d23104a02a403187e11e5e066c7d040439cca043c73f4021801a00bc011800f05620054010823d065e086c38687150e321d8c022804310b101167ac8f2f1f261a3477a4043805e003c158832f04361c543b1870d0e320054011800d003222c446d830302ce0b4c8c284c91f2500d67418e311cca38f46278e4d02b639b2010c00d005e008c00782b1003208144fe8893043643d438687150e1e3d6469c8e651f263ea43b386d50d860114816817116c6355c76591b501d2039c17181590b4e109c2e5401b87e601e40038064801b008400680150046006c062833f047a30f40294021801a006c294802100530fcc520806a8043003400a801b0a5208f400c807d008e02ac1da84050b2622bc15e8e38801b0054011801b047a003c158800d21ea01f402383c505d204b4014400d802a008c00d80c5067e153400782b100fa00d4139800d0732149427f82ef0fc202ac1dd876b0ee21db43be87570f5642dc7bf81e1159a2b5432c80e4801b01f400d823d005e003c15892530e2a1d8c02383b5001a132477e400d805e003c15892530a4e006c03e80ab04ca005401185290a9a1c3439a87190032010c1118c5706da13d429f853d09461a741fb86570c7a00340c18020808f02ac1328015004614a4017800f0562494c38887c90e1a1c6429382051c26011c1c28d6b1dce3bdc7718ca30bba09d4778800f0562202c02785730b3d011e7778f4f00923caa01ac3b100fa02ac00a80230036031419f823d0a9a003c238804705d2150c292803500ae47d427f86910b421a2c177806f214a17a43c483c115aa1204050404784ca00540118529005e003c15892530e2a1d8c38687191fde011c1da80690f7a3c1c76f8f010093010c1698222808f14a400782b124a61c3438c8fef00b21ef45e1401b8036005401180c48037008c00c8249067e14a402380fd00a60efc01180190492011c1f9807d067e02ac29480fd00a6121c34a822b04ca164c007802f0562494c38a86d50e1a1d9c038841300360764200805517be01145b180f11692012202ac023002a39bc7228e3909da050200dc02f001e0ac4929870f0d861c347f7802300360172029c079000e23c2023c529001e0cfc0118019049200bc15892530e1e1b0c3868fef00fa099434a804721ea017402a801b81061ef400d8f15052e3c32023c07d0032008c34a8249045e09e41328529001e0cfc01782b124a61c443e480470fc2008c00c8249001e0ac400a805d00a619bc442844d0181011e0df88bb089e48b402340839cce390c73182971cb901e6256811680b3003c158805880d3132473740598a4e399c7198e610cba0512004c009012e2dda02ac3bf02e6026c47840538156154c57b8ad903ba49e48588b0308560212016c48105d5008e00782b10032008c0168b250e261f3c02982cd024e0d6400a80191ba6383c05e82d480a7091400782b1005a2c9438987cf00460b34895801500320ee44678f3d05263f32016c019004637dc017800f0562091411c89fd1f523bd4016821a804700fc01180190666481401f801900460ccc00c8023001e0b3409382b10e4237e429387130f9e197c00a8dd10bba17c44b380bf0d460c24189831505e201e40414023807e091411c8023001e0ac401792530e1a014c2008405070600bc2938015040a13ec71d8e2f1cfa0ee429c85dd242a15e2029d2050047))) (q (q (ReplayFast.packedGroup 4 0xe2019c081007100260048a6a80630cb401c402f818e01f2016c321007100ae5f8807c805300247624027853e00e2012c0091d3d008e0048ea480430024751401b80123b5200cc0091d39005e0048e22802b0024753401380123aa2008c0091d9d0036000800d091e0342006c00d0562000403e835f04921a5418d848d001201f4243822b0d7a02ac13282b100020bdc7528ea71d12146c2e282090aee2da4008824f1d3e14ac2a7872b07061c2a007c009002e1692006c039026201f40008249045e1a540458363007214bc165825b02660b02000c001000b0ac400740018486002401c8315001a000418986710612005443b80131a95000600483b1001a00640008ed51b7a3b647608ed10012078c2ed8ecc800300341d88039062a000400c82f1255600142438b68803300247558eb5024e3adc758803108020e5c32e84f907010056004867115d6005476c8eb50cc23b4200ac01b0075000601f8009000200e4067830905e200546a5807e802b00e400080cf0612003400480170ce2006400a8876803300ec57540158ce2004e05280058012197c4de4001807e002401c8037001a121c067830904720bc416480011daa3ad46de8ed91d323b041088ed0800300241df89fd0762005c009801507261d843e7804d000a000200ac009002e) (ReplayFast.packedGroup 3 0x1e9433c85a10e8e0bfc016833f2162270455d802f1701005e11e803d245e009c044807a802b004400b824901f600a2008c3cb0476017c0558011159606c44e181ef002a01b433e87510de243245708d8d063a2aaa00bc0b1002e2ce4005401795ca2b2c575910300de00c400e88f08023091c02f801900460054175802b00ce126c00d842b002213f414a8407002d0066055823b0aa600540ee809915b200640038b2301be0bac015809102d23fac01940198156154c0ee8099018609040424015891200d40324013802a004c32e802080130ec40128a8f00320054009865f00122f9427c818480070ac400140358096)) (q (ReplayFast.packedGroup 2 0x30f2004c00b000e004400680088017002c0798c3d000d002e2468007802a001c008800b01aa004c09c400b802a002c00880f304921534055825d018614a400782950856104427583d10a390056005801f05d600ac24d400b891200541ad800a802b054400a80171672095c5ae80ab0d5208f42a68f7f0f12) (ReplayFast.packedGroup 0 0x501ee000c00382450001001e0038009047a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26187 : (runProg 6 (evenMask 217) (s26187,get4 s26187 0) p26187).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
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
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [18, 33] [30] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h74 h82 h84 h86 h88 h96 h104 h106 h108 h110 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u108 (R u106 (R u74 Z2166 74) 106) 108)
  have u98 := (R u108 (R u106 (R u74 Z2177 74) 106) 108)
  have u122 := (R u108 (R u106 (R u74 Z2178 74) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26187 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z810 u96 96),(R Z5011 u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1941,Z5970,Z1941,Z1941⟩,⟨(R u63 Z3037 63),(R Z6854 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4176,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5317 u22 22) u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u108 Z2275 108),(R (R Z6210 u82 82) u105 105),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3249 127),(R Z7035 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4464,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1407,(R (R Z5394 u22 22) u86 86),Z1407,Z1407⟩,⟨(R u113 Z2527 113),(R Z6487 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3456,Z7414,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4790 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1659,(R Z5661 u96 96),Z1659,Z1659⟩,⟨(R u113 Z2739 113),(R (R Z6696 u110 110) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3684,Z7709,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3996,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,(R (R Z5079 u22 22) u86 86),Z935,Z935⟩,⟨(R u104 Z2007 104),(R Z6015 u110 110),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z3094 u44 44),(R (R Z6913 u82 82) u110 110),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z247,(R (R (R Z4272 u22 22) u86 86) u96 96),Z247,Z247⟩,⟨Z1265,(R (R Z5337 u22 22) u86 86),Z1265,Z1265⟩,⟨Z2302,Z6252,Z2302,Z2302⟩,⟨(R u63 Z3268 63),(R Z7229 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u106 (R u74 Z489 74) 106),Z4572,(R u106 (R u74 Z489 74) 106),(R u106 (R u74 Z489 74) 106)⟩,⟨Z1464,(R (R Z5416 u22 22) u86 86),Z1464,Z1464⟩,⟨(R u49 Z2545 49),(R Z6536 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3506,(R Z7577 u122 122),Z3506,Z3506⟩⟩,⟨⟨Z686,Z4864,Z686,Z686⟩,⟨Z1791,(R Z5724 u96 96),Z1791,Z1791⟩,⟨Z2806,Z6722,Z2806,Z2806⟩,⟨Z3749,(R (R (R Z7757 u98 98) u105 105) u118 118),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4052,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1006 84),(R Z5116 u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2069 104),(R Z6064 u98 98),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u127 Z3151 127),Z6971,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4306 u22 22) u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1301,(R (R Z5355 u22 22) u86 86),Z1301,Z1301⟩,⟨Z2364,Z6306,Z2364,Z2364⟩,⟨Z3319,(R (R (R Z7255 u82 82) u98 98) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z524 15),Z4676,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1501,Z5520,Z1501,Z1501⟩,⟨(R u49 Z2610 49),(R (R Z6566 u98 98) u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3575,(R (R Z7632 u118 118) u122 122),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4941 u22 22) u86 86) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z1850 104),Z5782,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2855,(R Z6769 u98 98),Z2855,Z2855⟩,⟨Z3799,(R (R Z7813 u110 110) u118 118),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z146,Z4108,Z146,Z146⟩,⟨(R Z1074 u86 86),Z5152,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2108 u42 42),(R Z6174 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3196,(R (R Z6997 u98 98) u110 110),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z346 79),Z4404,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1371,(R (R Z5376 u22 22) u86 86),Z1371,Z1371⟩,⟨Z2454,Z6416,Z2454,Z2454⟩,⟨Z3380,Z7321,Z3380,Z3380⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4738,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R Z1549 u96 96),Z5585,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u84 Z2683 84),Z6618,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3637,(R Z7658 u118 118),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z757 79),Z4977,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1900,Z5865,Z1900,Z1900⟩,⟨(R u49 Z2930 49),(R Z6828 u122 122),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3884,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5025,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1946 u40 40),Z5982,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u127 Z3056 127),(R Z6861 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4254 u22 22) u86 86),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1235,(R (R Z5323 u22 22) u86 86),Z1235,Z1235⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z6220 u82 82) u110 110),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3253 127),(R Z7190 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4492,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u84 Z1422 84),(R (R Z5404 u22 22) u86 86),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u113 Z2531 113),(R Z6496 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3465,(R Z7434 u98 98),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4795 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5704,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2750 u118 118),(R Z6701 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3699,(R (R Z7728 u110 110) u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4006 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,(R (R Z5084 u22 22) u86 86),Z943,Z943⟩,⟨(R u104 Z2057 104),(R Z6022 u118 118),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u108 Z3105 108),Z6919,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4278 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1283,(R (R (R Z5341 u22 22) u86 86) u96 96),Z1283,Z1283⟩,⟨(R (R Z2342 u105 105) u110 110),Z6260,(R (R Z2342 u105 105) u110 110),(R (R Z2342 u105 105) u110 110)⟩,⟨(R u63 Z3272 63),(R (R Z7237 u82 82) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u106 (R u74 Z498 74) 106),Z4600,(R u106 (R u74 Z498 74) 106),(R u106 (R u74 Z498 74) 106)⟩,⟨Z1479,(R Z5455 u96 96),Z1479,Z1479⟩,⟨(R u49 Z2549 49),(R (R Z6546 u98 98) u105 105),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3524,(R Z7587 u122 122),Z3524,Z3524⟩⟩,⟨⟨(R Z694 u10 10),(R (R Z4905 u22 22) u86 86),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1813,(R Z5751 u96 96),Z1813,Z1813⟩,⟨(R u63 Z2815 63),(R Z6729 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3760,(R (R Z7766 u98 98) u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4078 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z5126,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u104 Z2074 104),(R Z6088 u110 110),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 Z3162 127),(R Z6978 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4316,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u74 Z1317 74),(R (R Z5362 u22 22) u86 86),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R Z2371 u42 42),Z6316,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3325,(R Z7269 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z543 79),Z4688,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1510,(R Z5534 u96 96),Z1510,Z1510⟩,⟨(R u113 Z2636 113),(R Z6578 u105 105),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3602,Z7640,Z3602,Z3602⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4946 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u108 (R u104 Z1861 104) 108),Z5792,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6783 u98 98),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3813,(R (R Z7850 u110 110) u122 122),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z159,Z4120,Z159,Z159⟩,⟨(R Z1150 u24 24),Z5161,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2212 u44 44),(R Z6186 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R (R Z3224 u110 110) u118 118) u122 122),(R Z7005 u110 110),(R (R (R Z3224 u110 110) u118 118) u122 122),(R (R (R Z3224 u110 110) u118 118) u122 122)⟩⟩,⟨⟨Z364,Z4424,Z364,Z364⟩,⟨Z1389,(R (R Z5380 u22 22) u86 86),Z1389,Z1389⟩,⟨(R Z2478 u40 40),(R Z6448 u122 122),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3397,(R Z7341 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u74 Z593 74),Z4747,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5604 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u84 Z2692 84),(R Z6624 u118 118),(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3649,(R (R Z7683 u110 110) u118 118),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z761 15),Z4981,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1918,(R Z5887 u82 82),Z1918,Z1918⟩,⟨(R (R Z2961 u105 105) u122 122),Z6836,(R (R Z2961 u105 105) u122 122),(R (R Z2961 u105 105) u122 122)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3918,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5052,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z5990 u98 98),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R u127 Z3063 127),(R Z6881 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4260 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1241,(R (R Z5328 u22 22) u86 86),Z1241,Z1241⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z6227 u82 82) u118 118),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3257 127),(R Z7216 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4538 u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u84 Z1429 84),(R (R Z5408 u22 22) u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2535 113),(R Z6518 u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3491,(R (R Z7449 u98 98) u110 110),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z648 79),Z4813,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1734 u42 42),(R Z5712 u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2765,(R Z6708 u122 122),Z2765,Z2765⟩,⟨Z3716,(R (R Z7737 u98 98) u110 110),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4018,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z951 84),Z5089,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 Z2061 104),(R Z6034 u82 82),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u108 Z3117 108),(R Z6930 u118 118),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z275,(R (R Z4294 u22 22) u86 86),Z275,Z275⟩,⟨Z1288,(R (R Z5346 u22 22) u86 86),Z1288,Z1288⟩,⟨Z2350,(R Z6280 u110 110),Z2350,Z2350⟩,⟨(R u127 Z3292 127),(R (R Z7244 u82 82) u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u106 (R u74 Z504 74) 106),Z4616,(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,⟨Z1490,Z5479,Z1490,Z1490⟩,⟨Z2594,(R (R Z6555 u98 98) u110 110),Z2594,Z2594⟩,⟨Z3542,(R (R Z7596 u98 98) u122 122),Z3542,Z3542⟩⟩,⟨⟨Z705,(R Z4910 u96 96),Z705,Z705⟩,⟨Z1818,Z5759,Z1818,Z1818⟩,⟨(R u127 Z2837 127),(R Z6753 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3764,Z7773,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4086,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1046 u22 22),Z5136,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 Z2079 104),(R Z6094 u118 118),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u127 Z3166 127),(R Z6982 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4348,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1341,(R (R (R Z5367 u22 22) u86 86) u96 96),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6340,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3352,(R (R (R Z7288 u82 82) u110 110) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z556 79),Z4712,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1519,(R Z5540 u96 96),Z1519,Z1519⟩,⟨Z2655,Z6592,Z2655,Z2655⟩,⟨Z3616,(R Z7644 u98 98),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4950 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,Z5812,Z1871,Z1871⟩,⟨(R u104 Z2891 104),(R Z6808 u98 98),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3826⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4132,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u88 Z1156 88),Z5186,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2235,(R (R Z6194 u82 82) u98 98),Z2235,Z2235⟩,⟨(R (R (R Z3228 u110 110) u118 118) u122 122),(R Z7012 u110 110),(R (R (R Z3228 u110 110) u118 118) u122 122),(R (R (R Z3228 u110 110) u118 118) u122 122)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4436,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1394,(R (R Z5385 u22 22) u86 86),Z1394,Z1394⟩,⟨(R u49 Z2509 49),(R Z6454 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3434,(R (R Z7358 u98 98) u110 110),Z3434,Z3434⟩⟩,⟨⟨(R u74 Z603 74),Z4764,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5613,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2701 49),(R (R Z6666 u105 105) u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3660,(R Z7688 u98 98),Z3660,Z3660⟩⟩,⟨⟨(R u15 Z765 15),Z4989,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1923,(R Z5930 u105 105),Z1923,Z1923⟩,⟨Z2987,(R (R Z6842 u98 98) u105 105),Z2987,Z2987⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3986 u22 22) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z888 u20 20),(R (R Z5075 u22 22) u86 86),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z2001 u40 40),Z5996,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3080,(R Z6905 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4266 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1257,(R (R Z5332 u22 22) u86 86),Z1257,Z1257⟩,⟨(R u108 Z2288 108),(R (R Z6232 u82 82) u122 122),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u127 Z3263 127),(R (R Z7225 u82 82) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4556,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1443 u96 96),(R (R Z5412 u22 22) u86 86),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2540 113),(R Z6527 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3498,(R Z7466 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z659 79),Z4829,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1765,(R Z5720 u96 96),Z1765,Z1765⟩,⟨(R Z2776 u22 22),(R Z6714 u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3724,(R Z7745 u98 98),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4032,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5106,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 Z2065 104),Z6054,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z3126 63),Z6962,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z291,(R (R Z4299 u22 22) u86 86),Z291,Z291⟩,⟨Z1293,(R (R Z5351 u22 22) u86 86),Z1293,Z1293⟩,⟨Z2357,(R Z6290 u122 122),Z2357,Z2357⟩,⟨(R u127 Z3298 127),(R (R Z7248 u82 82) u98 98),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4636,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1496,Z5511,Z1496,Z1496⟩,⟨(R u49 Z2598 49),(R (R Z6561 u98 98) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3559,(R (R Z7619 u105 105) u110 110),Z3559,Z3559⟩⟩,⟨⟨(R u74 Z714 74),(R (R Z4937 u22 22) u86 86),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1834,Z5775,Z1834,Z1834⟩,⟨(R u127 Z2847 127),(R (R Z6760 u82 82) u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3774,(R Z7794 u118 118),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4098,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1069,(R Z5144 u96 96),Z1069,Z1069⟩,⟨Z2096,(R Z6100 u122 122),Z2096,Z2096⟩,⟨Z3183,(R Z6990 u118 118),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z340 79),Z4384,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1366,(R (R (R Z5371 u22 22) u86 86) u96 96),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6406,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3372,(R (R (R Z7292 u82 82) u118 118) u122 122),Z3372,Z3372⟩⟩,⟨⟨Z573,Z4728,Z573,Z573⟩,⟨Z1536,Z5555,Z1536,Z1536⟩,⟨(R Z2671 u20 20),(R Z6600 u122 122),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3620,(R (R Z7650 u98 98) u118 118),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z750 79),Z4969,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1893,Z5830,Z1893,Z1893⟩,⟨Z2912,Z6820,Z2912,Z2912⟩,Z3830⟩⟩,⟨⟨⟨Z189,Z4156,Z189,Z189⟩,⟨(R u88 Z1162 88),(R (R Z5313 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6199 u82 82),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3238 63),(R Z7031 u110 110),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4452,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1400,(R (R Z5389 u22 22) u86 86),Z1400,Z1400⟩,⟨(R u49 Z2518 49),(R Z6472 u105 105),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3451,(R Z7366 u110 110),Z3451,Z3451⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4786 u22 22) u86 86),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1628 u24 24),(R Z5653 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2712 49),(R Z6690 u110 110),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3668,(R (R Z7695 u98 98) u118 118),Z3668,Z3668⟩⟩,⟨⟨(R u79 Z786 79),(R Z5003 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1931,(R Z5962 u82 82),Z1931,Z1931⟩,⟨(R u63 Z3019 63),(R (R Z6847 u98 98) u122 122),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,Z5017,Z811,Z811⟩,⟨Z1942,Z5972,Z1942,Z1942⟩,⟨(R u127 Z3045 127),(R Z6855 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4180,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5318 u22 22) u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u108 Z2277 108),(R (R Z6212 u82 82) u105 105),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u127 Z3250 127),(R (R Z7036 u118 118) u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u104 Z394 104),Z4468,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1410,(R (R Z5395 u22 22) u86 86),Z1410,Z1410⟩,⟨(R u113 Z2528 113),(R Z6492 u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3458,(R Z7422 u122 122),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4791 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5671,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2743 113),(R (R Z6698 u110 110) u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3686,(R Z7710 u118 118),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3998,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z938 u20 20),(R (R Z5080 u22 22) u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z2009 104),(R Z6016 u110 110),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z3095 u44 44),(R Z6914 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z260,(R (R Z4273 u22 22) u86 86),Z260,Z260⟩,⟨Z1268,(R (R Z5338 u22 22) u86 86),Z1268,Z1268⟩,⟨Z2303,(R Z6253 u98 98),Z2303,Z2303⟩,⟨(R u63 Z3269 63),(R (R Z7234 u82 82) u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u106 (R u74 Z492 74) 106),Z4578,(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,⟨Z1470,(R (R Z5417 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u49 Z2546 49),(R Z6538 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3517,(R Z7578 u98 98),Z3517,Z3517⟩⟩,⟨⟨Z691,Z4870,Z691,Z691⟩,⟨Z1796,(R Z5747 u96 96),Z1796,Z1796⟩,⟨(R u63 Z2808 63),Z6723,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3756,(R (R Z7763 u98 98) u110 110),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4058 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5117,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u104 Z2070 104),Z6068,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u127 Z3152 127),(R Z6972 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4308 u22 22) u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1303,(R (R Z5359 u22 22) u86 86),Z1303,Z1303⟩,⟨Z2368,(R Z6310 u98 98),Z2368,Z2368⟩,⟨Z3320,(R (R (R Z7256 u82 82) u98 98) u122 122),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z525 15),Z4680,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1503,(R Z5521 u96 96),Z1503,Z1503⟩,⟨(R u113 Z2623 113),(R (R Z6567 u98 98) u122 122),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3578,(R Z7633 u98 98),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4942 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1851 104),Z5783,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2859,(R Z6773 u105 105),Z2859,Z2859⟩,⟨Z3800,(R Z7815 u118 118),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z148,Z4110,Z148,Z148⟩,⟨Z1075,Z5153,Z1075,Z1075⟩,⟨Z2189,(R Z6176 u82 82),Z2189,Z2189⟩,⟨Z3197,(R Z6998 u98 98),Z3197,Z3197⟩⟩,⟨⟨Z349,Z4408,Z349,Z349⟩,⟨Z1375,(R (R Z5377 u22 22) u86 86),Z1375,Z1375⟩,⟨(R (R Z2475 u40 40) u44 44),Z6418,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3392,(R Z7322 u98 98),Z3392,Z3392⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4740 u96 96),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5589,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u84 Z2688 84),Z6620,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3639,(R Z7659 u122 122),Z3639,Z3639⟩⟩,⟨⟨Z758,Z4978,Z758,Z758⟩,⟨Z1901,Z5869,Z1901,Z1901⟩,⟨(R u49 Z2932 49),(R Z6829 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5027,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1948 u40 40),Z5984,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z3057 127),(R Z6871 u105 105),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4256 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1236,(R (R Z5325 u22 22) u86 86),Z1236,Z1236⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z6222 u82 82),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3254 127),(R Z7191 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z406,Z4504,Z406,Z406⟩,⟨Z1423,(R (R Z5405 u22 22) u86 86),Z1423,Z1423⟩,⟨(R u113 Z2532 113),Z6500,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3467,Z7441,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4796 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5706,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2756,(R Z6702 u118 118),Z2756,Z2756⟩,⟨Z3701,(R (R Z7729 u110 110) u122 122),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z35,Z4010,Z35,Z35⟩,⟨(R u84 Z948 84),(R (R Z5085 u22 22) u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 Z2058 104),(R Z6023 u118 118),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u108 Z3107 108),Z6920,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4282 u22 22) u86 86),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1285,(R (R Z5342 u22 22) u86 86),Z1285,Z1285⟩,⟨(R (R Z2343 u105 105) u110 110),Z6264,(R (R Z2343 u105 105) u110 110),(R (R Z2343 u105 105) u110 110)⟩,⟨(R u63 Z3273 63),(R (R Z7238 u82 82) u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u106 (R u74 Z500 74) 106),Z4604,(R u106 (R u74 Z500 74) 106),(R u106 (R u74 Z500 74) 106)⟩,⟨Z1480,Z5465,Z1480,Z1480⟩,⟨(R u49 Z2550 49),(R (R Z6547 u98 98) u105 105),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3525,(R Z7588 u98 98),Z3525,Z3525⟩⟩,⟨⟨Z695,Z4907,Z695,Z695⟩,⟨Z1814,(R Z5752 u96 96),Z1814,Z1814⟩,⟨(R u63 Z2820 63),(R Z6730 u122 122),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3761,(R (R Z7767 u98 98) u122 122),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4080 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1023,Z5128,Z1023,Z1023⟩,⟨(R u104 Z2076 104),Z6090,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z3163 127),Z6979,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4320,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u74 Z1320 74),(R (R (R Z5363 u22 22) u86 86) u96 96),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R Z2373 u42 42),(R Z6334 u110 110),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3326,(R (R Z7270 u82 82) u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z544 79),Z4692,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1512,(R Z5536 u96 96),Z1512,Z1512⟩,⟨Z2645,(R Z6580 u105 105),Z2645,Z2645⟩,⟨Z3613,(R Z7641 u118 118),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4947 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5807,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6784,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3816,(R (R (R Z7851 u110 110) u118 118) u122 122),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4125 u22 22) u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1151 u24 24),Z5164,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2214 u44 44),(R Z6188 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3225 u118 118) u122 122),Z7006,(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4428 u96 96),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1390,(R (R Z5381 u22 22) u86 86),Z1390,Z1390⟩,⟨(R (R Z2479 u40 40) u44 44),Z6450,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3399,(R Z7342 u122 122),Z3399,Z3399⟩⟩,⟨⟨(R u74 Z594 74),(R (R Z4752 u22 22) u86 86),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5605 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u84 Z2693 84),(R Z6628 u122 122),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3652,(R (R Z7684 u110 110) u122 122),Z3652,Z3652⟩⟩,⟨⟨(R u15 Z762 15),Z4982,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1919,(R Z5914 u98 98),Z1919,Z1919⟩,⟨Z2966,(R Z6837 u118 118),Z2966,Z2966⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3974,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z885 u20 20) u22 22),Z5056,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1977,(R Z5991 u98 98),Z1977,Z1977⟩,⟨Z3071,(R Z6882 u122 122),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4262 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1242,(R (R (R Z5329 u22 22) u86 86) u96 96),Z1242,Z1242⟩,⟨(R u108 Z2285 108),(R (R Z6228 u82 82) u118 118),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u127 Z3258 127),(R (R Z7217 u82 82) u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4542 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u84 Z1434 84),(R (R Z5409 u22 22) u86 86),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u113 Z2536 113),Z6522,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3493,(R Z7450 u98 98),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z656 79),Z4814,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1735,(R Z5716 u96 96),Z1735,Z1735⟩,⟨Z2767,(R (R Z6710 u118 118) u122 122),Z2767,Z2767⟩,⟨Z3719,(R (R Z7739 u98 98) u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4020,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z952 84),Z5101,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2062 104),(R Z6035 u82 82),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R Z3119 u122 122),(R Z6936 u98 98),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z282,(R (R Z4296 u22 22) u86 86),Z282,Z282⟩,⟨Z1289,(R (R Z5348 u22 22) u86 86),Z1289,Z1289⟩,⟨Z2351,Z6284,Z2351,Z2351⟩,⟨(R u127 Z3293 127),(R Z7245 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u106 (R u74 Z505 74) 106),Z4620,(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,⟨Z1491,Z5484,Z1491,Z1491⟩,⟨(R u49 Z2595 49),(R (R Z6556 u98 98) u110 110),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3543,(R Z7603 u118 118),Z3543,Z3543⟩⟩,⟨⟨(R u74 Z708 74),Z4917,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1821,Z5760,Z1821,Z1821⟩,⟨(R u127 Z2840 127),(R (R Z6754 u82 82) u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3765,(R Z7791 u110 110),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4088,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1048 u22 22),Z5137,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 Z2080 104),(R Z6095 u118 118),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3175,Z6984,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z328 79),Z4356,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1343,(R (R (R Z5368 u22 22) u86 86) u96 96),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6348 u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3353,(R (R (R Z7289 u82 82) u110 110) u122 122),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z557 79),Z4716,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1526 u22 22),Z5542,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2664,(R Z6594 u118 118),Z2664,Z2664⟩,⟨Z3617,(R (R Z7646 u98 98) u105 105),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4951 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1873,Z5813,Z1873,Z1873⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6816 u118 118),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3827⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4136,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u88 Z1158 88),Z5189,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2241 u105 105),(R (R Z6195 u82 82) u98 98),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R (R (R Z3229 u110 110) u118 118) u122 122),Z7013,(R (R (R Z3229 u110 110) u118 118) u122 122),(R (R (R Z3229 u110 110) u118 118) u122 122)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4438,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1395,(R (R Z5386 u22 22) u86 86),Z1395,Z1395⟩,⟨(R u49 Z2510 49),(R Z6456 u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3436,(R Z7359 u98 98),Z3436,Z3436⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4767,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5619,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2705 49),(R (R Z6667 u105 105) u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3661,(R Z7689 u98 98),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z766 15),(R Z4991 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1924,Z5942,Z1924,Z1924⟩,⟨(R Z2989 u42 42),(R (R Z6844 u98 98) u110 110),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3987 u22 22) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z889 u22 22),(R (R Z5076 u22 22) u86 86),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z2002 u40 40),Z5998,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3082,(R Z6906 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4267 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1259,(R (R Z5334 u22 22) u86 86),Z1259,Z1259⟩,⟨(R u108 Z2293 108),Z6242,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u63 Z3265 63),(R (R Z7226 u82 82) u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4558,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1447,(R (R Z5413 u22 22) u86 86),Z1447,Z1447⟩,⟨(R u49 Z2542 49),(R Z6530 u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3500,(R Z7486 u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z660 79),(R Z4850 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1770,(R Z5721 u96 96),Z1770,Z1770⟩,⟨(R Z2777 u22 22),Z6719,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3742,(R (R Z7746 u98 98) u118 118),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4038,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5110,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z2066 104),Z6056,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z3127 63),(R Z6967 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4300 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1295,(R (R (R Z5352 u22 22) u86 86) u96 96),Z1295,Z1295⟩,⟨Z2358,(R Z6292 u122 122),Z2358,Z2358⟩,⟨(R Z3316 u96 96),(R (R Z7249 u82 82) u98 98),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z517 15),Z4638,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1497,Z5517,Z1497,Z1497⟩,⟨(R u49 Z2606 49),(R (R Z6562 u98 98) u118 118),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3560,(R (R Z7629 u110 110) u122 122),Z3560,Z3560⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4938 u22 22) u86 86),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5778,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u127 Z2849 127),(R Z6761 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3793,(R Z7795 u122 122),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4100,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1070 u86 86),(R Z5145 u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2099,(R Z6170 u82 82),Z2099,Z2099⟩,⟨Z3189,(R Z6991 u122 122),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z341 79),Z4388,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1367,(R (R (R Z5372 u22 22) u86 86) u96 96),Z1367,Z1367⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6410 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3373,Z7296,Z3373,Z3373⟩⟩,⟨⟨Z582,Z4732,Z582,Z582⟩,⟨Z1545,Z5558,Z1545,Z1545⟩,⟨(R Z2672 u20 20),(R Z6608 u105 105),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3632,(R (R Z7651 u98 98) u122 122),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z751 79),Z4970,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1894,Z5855,Z1894,Z1894⟩,⟨(R u49 Z2920 49),(R Z6825 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3831⟩⟩,⟨⟨⟨Z194,Z4160,Z194,Z194⟩,⟨Z1168,(R (R Z5314 u22 22) u86 86),Z1168,Z1168⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6200 u82 82),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u63 Z3241 63),(R (R Z7032 u110 110) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z390,Z4456,Z390,Z390⟩,⟨Z1401,(R (R Z5391 u22 22) u86 86),Z1401,Z1401⟩,⟨(R u49 Z2520 49),(R Z6480 u110 110),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3452,(R Z7368 u118 118),Z3452,Z3452⟩⟩,⟨⟨Z618,(R (R Z4787 u22 22) u86 86),Z618,Z618⟩,⟨Z1629,(R Z5654 u96 96),Z1629,Z1629⟩,⟨(R u49 Z2717 49),(R Z6692 u110 110),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3672,(R (R Z7696 u98 98) u122 122),Z3672,Z3672⟩⟩,⟨⟨(R u79 Z788 79),(R Z5008 u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1932,(R Z5963 u82 82),Z1932,Z1932⟩,⟨(R u63 Z3023 63),Z6848,(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3881,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5020,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1943,Z5978,Z1943,Z1943⟩,⟨(R u127 Z3049 127),(R Z6859 u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z206 1),Z4184,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5319 u22 22) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u108 Z2278 108),(R (R Z6218 u82 82) u110 110),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3251 127),(R Z7177 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4476,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1413,(R (R Z5396 u22 22) u86 86),Z1413,Z1413⟩,⟨(R u113 Z2529 113),(R Z6494 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3460,(R Z7424 u98 98),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4793 u22 22) u86 86),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5676,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2744 113),(R (R Z6699 u110 110) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3688,(R Z7720 u105 105),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4000,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z940 u20 20),(R (R Z5082 u22 22) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2010 104),Z6018,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z3096 u44 44),(R (R Z6915 u82 82) u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z262,(R (R Z4274 u22 22) u86 86),Z262,Z262⟩,⟨Z1274,(R (R Z5339 u22 22) u86 86),Z1274,Z1274⟩,⟨Z2304,(R Z6254 u98 98),Z2304,Z2304⟩,⟨(R u63 Z3270 63),(R Z7235 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u106 (R u74 Z495 74) 106),Z4588,(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,⟨Z1471,Z5419,Z1471,Z1471⟩,⟨(R u49 Z2547 49),(R Z6539 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3519,(R Z7584 u110 110),Z3519,Z3519⟩⟩,⟨⟨(R Z692 u10 10),Z4872,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1809,(R Z5748 u96 96),Z1809,Z1809⟩,⟨(R u63 Z2811 63),(R Z6727 u110 110),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3758,(R (R (R Z7764 u98 98) u110 110) u118 118),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4060 u22 22) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5124,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 Z2071 104),(R Z6086 u110 110),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u127 Z3153 127),Z6973,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4310 u22 22) u86 86),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1306,(R (R Z5360 u22 22) u86 86),Z1306,Z1306⟩,⟨(R Z2369 u42 42),(R Z6312 u98 98),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3323,(R Z7262 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z531 15),Z4682,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1504,(R Z5532 u96 96),Z1504,Z1504⟩,⟨(R u113 Z2632 113),(R (R Z6568 u98 98) u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3585,Z7634,Z3585,Z3585⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4943 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u108 Z1852 108),Z5784,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2860,(R Z6778 u122 122),Z2860,Z2860⟩,⟨Z3810,(R (R Z7817 u118 118) u122 122),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z152,Z4112,Z152,Z152⟩,⟨Z1129,Z5156,Z1129,Z1129⟩,⟨Z2203,(R Z6182 u82 82),Z2203,Z2203⟩,⟨Z3200,(R (R Z6999 u98 98) u118 118),Z3200,Z3200⟩⟩,⟨⟨Z353,Z4412,Z353,Z353⟩,⟨Z1377,(R (R Z5378 u22 22) u86 86),Z1377,Z1377⟩,⟨(R (R Z2476 u40 40) u44 44),Z6438,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3394,(R Z7330 u118 118),Z3394,Z3394⟩⟩,⟨⟨(R Z590 u44 44),Z4742,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5598 u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u84 Z2689 84),(R Z6622 u118 118),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3641,(R Z7663 u110 110),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z759 15),Z4979,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1906,Z5874,Z1906,Z1906⟩,⟨(R u113 Z2953 113),Z6830,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5031,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1950 u40 40),Z5986,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z3061 127),(R Z6878 u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4258 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1238,(R (R Z5326 u22 22) u86 86),Z1238,Z1238⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6224 u82 82),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u127 Z3255 127),(R Z7199 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4514 u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1424,(R (R Z5406 u22 22) u86 86),Z1424,Z1424⟩,⟨(R u113 Z2533 113),Z6502,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3488,(R Z7444 u98 98),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4797 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5707,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2761,(R Z6704 u118 118),Z2761,Z2761⟩,⟨Z3703,(R Z7730 u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4012,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z949 84),(R (R Z5086 u22 22) u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u104 Z2059 104),(R Z6026 u122 122),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u108 Z3114 108),(R Z6922 u98 98),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4290 u22 22) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1286,(R (R Z5343 u22 22) u86 86),Z1286,Z1286⟩,⟨(R (R Z2344 u105 105) u110 110),(R Z6272 u105 105),(R (R Z2344 u105 105) u110 110),(R (R Z2344 u105 105) u110 110)⟩,⟨(R u63 Z3274 63),(R Z7240 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u106 (R u74 Z501 74) 106),Z4607,(R u106 (R u74 Z501 74) 106),(R u106 (R u74 Z501 74) 106)⟩,⟨Z1481,Z5475,Z1481,Z1481⟩,⟨(R u49 Z2551 49),(R (R Z6548 u98 98) u105 105),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3536,(R (R Z7593 u98 98) u110 110),Z3536,Z3536⟩⟩,⟨⟨(R u74 Z702 74),Z4908,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1815,Z5755,Z1815,Z1815⟩,⟨(R u63 Z2826 63),(R Z6748 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3762,(R (R (R Z7768 u98 98) u118 118) u122 122),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4082,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1038,Z5134,Z1038,Z1038⟩,⟨(R u104 Z2077 104),Z6092,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u127 Z3164 127),(R Z6980 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4324,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u74 Z1326 74),(R (R (R Z5364 u22 22) u86 86) u96 96),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R Z2374 u42 42),(R Z6336 u110 110),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3328,(R (R (R Z7281 u82 82) u105 105) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z550 79),Z4696,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1513,(R Z5538 u96 96),Z1513,Z1513⟩,⟨Z2647,(R Z6588 u110 110),Z2647,Z2647⟩,⟨Z3614,(R Z7642 u122 122),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4948 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z1863 104),Z5810,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6790,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3817,(R (R Z7852 u118 118) u122 122),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4126 u22 22) u86 86),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1153 u24 24),Z5183,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2223 108),(R Z6190 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R Z3226 u110 110) u122 122),(R Z7007 u118 118),(R (R Z3226 u110 110) u122 122),(R (R Z3226 u110 110) u122 122)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4430,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1392,(R (R Z5382 u22 22) u86 86),Z1392,Z1392⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6452,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3432,(R Z7343 u98 98),Z3432,Z3432⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4755,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5606 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2694,(R (R Z6659 u105 105) u110 110),Z2694,Z2694⟩,⟨Z3656,(R Z7685 u118 118),Z3656,Z3656⟩⟩,⟨⟨(R u15 Z763 15),Z4987,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1920,(R Z5915 u98 98),Z1920,Z1920⟩,⟨Z2978,(R Z6839 u98 98),Z2978,Z2978⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3976,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z5073 u22 22) u86 86),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1989,(R Z5992 u98 98),Z1989,Z1989⟩,⟨Z3073,(R (R Z6883 u118 118) u122 122),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4263 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1247,(R (R Z5330 u22 22) u86 86),Z1247,Z1247⟩,⟨(R u108 Z2286 108),(R (R Z6230 u82 82) u122 122),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u127 Z3259 127),(R (R Z7223 u82 82) u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4548 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u84 Z1435 84),(R (R Z5410 u22 22) u86 86),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u113 Z2537 113),Z6524,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3495,(R (R Z7452 u98 98) u122 122),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z657 79),Z4817,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1736 u42 42),(R Z5717 u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2774,(R (R Z6711 u118 118) u122 122),Z2774,Z2774⟩,⟨Z3721,(R (R Z7740 u98 98) u122 122),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4026,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z961,Z5102,Z961,Z961⟩,⟨(R u104 Z2063 104),(R Z6036 u82 82),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z3124,Z6943,Z3124,Z3124⟩⟩,⟨⟨Z284,(R (R Z4297 u22 22) u86 86),Z284,Z284⟩,⟨Z1290,(R (R Z5349 u22 22) u86 86),Z1290,Z1290⟩,⟨Z2352,(R Z6286 u118 118),Z2352,Z2352⟩,⟨(R u127 Z3295 127),(R (R Z7246 u82 82) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u74 Z506 74),Z4628,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1494,Z5509,Z1494,Z1494⟩,⟨(R u49 Z2596 49),(R Z6558 u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3553,(R Z7604 u122 122),Z3553,Z3553⟩⟩,⟨⟨(R u74 Z709 74),Z4919,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1822,Z5763,Z1822,Z1822⟩,⟨(R u127 Z2841 127),(R Z6755 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3767,(R (R Z7792 u110 110) u118 118),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4090,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1063,(R Z5138 u96 96),Z1063,Z1063⟩,⟨(R u104 Z2081 104),(R Z6096 u118 118),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3177,(R Z6988 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z331 79),Z4360,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1355,(R (R (R Z5369 u22 22) u86 86) u96 96),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6402,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3357,(R (R Z7290 u82 82) u118 118),Z3357,Z3357⟩⟩,⟨⟨Z562,Z4720,Z562,Z562⟩,⟨Z1532,Z5547,Z1532,Z1532⟩,⟨(R Z2669 u20 20),(R Z6596 u118 118),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3618,(R (R Z7648 u98 98) u110 110),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z748 79),Z4966,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1874,Z5814,Z1874,Z1874⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6817 u122 122),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3828⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4140,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u88 Z1159 88),Z5191,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R Z6196 u82 82) u98 98),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u63 Z3233 63),(R Z7014 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4440,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1397,(R (R Z5387 u22 22) u86 86),Z1397,Z1397⟩,⟨(R u49 Z2514 49),Z6458,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3437,(R (R Z7360 u98 98) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R (R Z4784 u22 22) u86 86),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5621,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2706 49),(R (R Z6668 u105 105) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3665,(R (R Z7693 u98 98) u110 110),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z767 15),Z5001,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1929,Z5954,Z1929,Z1929⟩,⟨(R Z2990 u42 42),(R Z6845 u98 98),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3988 u22 22) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R (R (R Z5077 u22 22) u86 86) u96 96),Z917,Z917⟩,⟨(R u104 Z2004 104),Z6000,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3084,(R (R Z6907 u82 82) u98 98),Z3084,Z3084⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4270 u22 22) u86 86) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1260,(R (R Z5335 u22 22) u86 86),Z1260,Z1260⟩,⟨Z2295,Z6244,Z2295,Z2295⟩,⟨(R u63 Z3266 63),(R Z7227 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4560,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1452,(R (R Z5414 u22 22) u86 86),Z1452,Z1452⟩,⟨(R u49 Z2543 49),(R Z6532 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3503,Z7567,Z3503,Z3503⟩⟩,⟨⟨Z669,(R Z4855 u96 96),Z669,Z669⟩,⟨Z1788,(R Z5722 u96 96),Z1788,Z1788⟩,⟨(R Z2778 u22 22),Z6720,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3745,(R (R Z7747 u98 98) u122 122),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4042,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5111,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2067 104),(R Z6062 u98 98),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u63 Z3128 63),(R Z6969 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z295,(R (R Z4302 u22 22) u86 86),Z295,Z295⟩,⟨Z1297,(R (R Z5353 u22 22) u86 86),Z1297,Z1297⟩,⟨Z2362,Z6298,Z2362,Z2362⟩,⟨Z3317,(R (R (R Z7253 u82 82) u98 98) u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z518 15),Z4640,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1499,Z5518,Z1499,Z1499⟩,⟨(R u49 Z2607 49),(R (R Z6563 u98 98) u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3561,(R Z7630 u118 118),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4939 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5779,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z2850 127),(R (R Z6762 u82 82) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3794,(R (R Z7796 u118 118) u122 122),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z139,Z4104,Z139,Z139⟩,⟨(R Z1071 u86 86),(R Z5146 u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2104 u42 42),(R Z6171 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3194,(R Z6992 u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z343 79),Z4392,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1369,(R (R Z5373 u22 22) u86 86),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6412 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3375,(R Z7297 u98 98),Z3375,Z3375⟩⟩,⟨⟨(R Z586 u10 10),Z4733,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R (R Z1547 u86 86) u96 96),Z5577,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R Z2673 u20 20),(R Z6615 u110 110),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3633,(R Z7656 u110 110),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z753 79),Z4975,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1896,Z5859,Z1896,Z1896⟩,⟨(R u49 Z2921 49),Z6826,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4168,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1171,(R (R Z5315 u22 22) u86 86),Z1171,Z1171⟩,⟨(R u108 Z2273 108),(R Z6202 u82 82),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u63 Z3247 63),(R (R Z7033 u110 110) u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4458,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1404,(R (R Z5392 u22 22) u86 86),Z1404,Z1404⟩,⟨(R u49 Z2524 49),Z6482,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3454,(R Z7369 u122 122),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z4788 u22 22) u86 86) u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1630 u24 24),(R Z5659 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2719 49),(R (R Z6694 u110 110) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3680,Z7702,Z3680,Z3680⟩⟩,⟨⟨(R u79 Z789 79),(R Z5009 u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1933,(R Z5964 u82 82),Z1933,Z1933⟩,⟨(R u63 Z3024 63),(R Z6850 u105 105),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3883,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5024,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1944,Z5980,Z1944,Z1944⟩,⟨(R u127 Z3051 127),Z6860,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z211 1),Z4188,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5321 u22 22) u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z6219 u82 82) u110 110),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u127 Z3252 127),(R (R Z7178 u82 82) u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4484,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1416 u20 20),(R (R Z5403 u22 22) u86 86),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u113 Z2530 113),(R Z6495 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3464,Z7425,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4794 u22 22) u86 86),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5701,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2745 113),(R (R Z6700 u110 110) u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3697,(R Z7727 u110 110),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4004,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z941 u20 20),(R (R Z5083 u22 22) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2029,Z6020,Z2029,Z2029⟩,⟨(R Z3097 u44 44),(R (R Z6916 u82 82) u122 122),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z269,(R (R Z4276 u22 22) u86 86),Z269,Z269⟩,⟨Z1282,(R (R Z5340 u22 22) u86 86),Z1282,Z1282⟩,⟨Z2341,(R Z6256 u98 98),Z2341,Z2341⟩,⟨(R u63 Z3271 63),(R (R Z7236 u82 82) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u74 Z497 74),Z4592,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1478,(R Z5420 u96 96),Z1478,Z1478⟩,⟨(R u49 Z2548 49),(R Z6540 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3521,Z7585,Z3521,Z3521⟩⟩,⟨⟨(R Z693 u10 10),Z4874,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1812,(R Z5749 u96 96),Z1812,Z1812⟩,⟨(R u63 Z2814 63),Z6728,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3759,(R (R (R Z7765 u98 98) u110 110) u122 122),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4072,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5125,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2073 104),(R Z6087 u110 110),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u127 Z3154 127),Z6974,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z300,(R (R Z4312 u22 22) u86 86),Z300,Z300⟩,⟨Z1315,(R (R Z5361 u22 22) u86 86),Z1315,Z1315⟩,⟨(R Z2370 u42 42),Z6314,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3324,(R (R Z7268 u82 82) u110 110),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z539 79),Z4684,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1507,(R Z5533 u96 96),Z1507,Z1507⟩,⟨(R u113 Z2634 113),Z6572,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3589,(R Z7639 u110 110),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4944 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u108 Z1853 108),Z5785,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2870,Z6782,Z2870,Z2870⟩,⟨Z3811,(R (R Z7849 u110 110) u118 118),Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z156,Z4116,Z156,Z156⟩,⟨Z1141,Z5160,Z1141,Z1141⟩,⟨Z2204,(R Z6184 u82 82),Z2204,Z2204⟩,⟨Z3201,(R (R Z7000 u98 98) u122 122),Z3201,Z3201⟩⟩,⟨⟨Z354,Z4420,Z354,Z354⟩,⟨Z1388,(R (R Z5379 u22 22) u86 86),Z1388,Z1388⟩,⟨(R Z2477 u44 44),(R Z6442 u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3395,(R Z7333 u98 98),Z3395,Z3395⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4746,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨Z1553,(R Z5599 u96 96),Z1553,Z1553⟩,⟨(R u84 Z2691 84),(R Z6623 u118 118),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3642,(R Z7665 u118 118),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z760 15),(R Z4980 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1911,(R Z5886 u82 82),Z1911,Z1911⟩,⟨(R u113 Z2956 113),(R Z6835 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3911 u22 22) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5049,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z1954 104),Z5988,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u127 Z3062 127),(R (R Z6879 u110 110) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4259 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1239,(R (R Z5327 u22 22) u86 86),Z1239,Z1239⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z6226 u82 82) u118 118),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u127 Z3256 127),(R Z7215 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4522 u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u84 Z1428 84),(R (R Z5407 u22 22) u86 86),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2534 113),(R Z6510 u105 105),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3489,(R Z7445 u98 98),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4798 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1733 u42 42),(R Z5708 u96 96),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2764,(R Z6706 u122 122),Z2764,Z2764⟩,⟨Z3704,(R Z7733 u98 98),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4016,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z950 84),(R (R Z5087 u22 22) u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z2060 104),(R Z6028 u122 122),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u108 Z3116 108),(R Z6928 u110 110),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4292 u22 22) u86 86),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1287,(R (R Z5344 u22 22) u86 86),Z1287,Z1287⟩,⟨(R Z2345 u110 110),(R Z6278 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3291 127),(R (R Z7242 u82 82) u105 105),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u106 (R u74 Z503 74) 106),Z4608,(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,⟨Z1482,Z5477,Z1482,Z1482⟩,⟨(R (R (R (R Z2593 u82 82) u98 98) u118 118) u122 122),(R (R Z6554 u98 98) u110 110),(R (R (R (R Z2593 u82 82) u98 98) u118 118) u122 122),(R (R (R (R Z2593 u82 82) u98 98) u118 118) u122 122)⟩,⟨Z3540,(R (R Z7595 u98 98) u118 118),Z3540,Z3540⟩⟩,⟨⟨(R u74 Z703 74),Z4909,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1817,Z5757,Z1817,Z1817⟩,⟨(R u127 Z2834 127),(R Z6752 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3763,(R Z7772 u110 110),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4084,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1045 u22 22),Z5135,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u104 Z2078 104),(R Z6093 u118 118),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u127 Z3165 127),(R Z6981 u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4340,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1336 u82 82) u122 122),(R (R (R Z5365 u22 22) u86 86) u96 96),(R (R Z1336 u82 82) u122 122),(R (R Z1336 u82 82) u122 122)⟩,⟨Z2401,Z6338,Z2401,Z2401⟩,⟨Z3351,(R (R Z7287 u82 82) u110 110),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z555 79),Z4708,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1516,(R Z5539 u96 96),Z1516,Z1516⟩,⟨Z2652,Z6590,Z2652,Z2652⟩,⟨Z3615,(R Z7643 u98 98),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4949 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u108 Z1864 108),Z5811,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6807,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3823⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4127 u22 22) u86 86),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1154 u24 24),Z5185,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2224 108),(R Z6192 u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R Z3227 u110 110) u118 118),(R Z7008 u122 122),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4432,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1393,(R (R Z5384 u22 22) u86 86),Z1393,Z1393⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6453 u98 98),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3433,(R Z7353 u98 98),Z3433,Z3433⟩⟩,⟨⟨(R u74 Z602 74),(R Z4757 u96 96),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5608,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2700,(R Z6664 u105 105),Z2700,Z2700⟩,⟨Z3658,(R (R Z7687 u118 118) u122 122),Z3658,Z3658⟩⟩,⟨⟨(R u15 Z764 15),Z4988,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1922,Z5922,Z1922,Z1922⟩,⟨(R Z2986 u42 42),(R Z6840 u98 98),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3980,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5074 u22 22) u86 86),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1990,Z5994,Z1990,Z1990⟩,⟨Z3075,(R Z6904 u82 82),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4264 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1248,(R (R Z5331 u22 22) u86 86),Z1248,Z1248⟩,⟨(R u108 Z2287 108),(R (R Z6231 u82 82) u122 122),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3261 127),(R Z7224 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4551 u96 96),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u84 Z1440 84),(R (R Z5411 u22 22) u86 86),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2538 113),(R Z6526 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3496,Z7458,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z658 79),Z4825,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1737 u42 42),(R Z5719 u96 96),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2775 u22 22),(R (R Z6712 u118 118) u122 122),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3722,(R (R Z7744 u98 98) u110 110),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4028,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,(R Z5104 u96 96),Z969,Z969⟩,⟨(R u104 Z2064 104),Z6040,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z3125 63),(R Z6961 u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z288,(R (R Z4298 u22 22) u86 86),Z288,Z288⟩,⟨Z1292,(R (R Z5350 u22 22) u86 86),Z1292,Z1292⟩,⟨Z2356,(R Z6288 u118 118),Z2356,Z2356⟩,⟨(R u127 Z3296 127),(R (R Z7247 u82 82) u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z512,Z4632,Z512,Z512⟩,⟨Z1495,(R Z5510 u96 96),Z1495,Z1495⟩,⟨(R u49 Z2597 49),(R Z6560 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3557,(R Z7611 u122 122),Z3557,Z3557⟩⟩,⟨⟨Z711,Z4920,Z711,Z711⟩,⟨Z1828,Z5764,Z1828,Z1828⟩,⟨(R u127 Z2846 127),(R (R Z6758 u82 82) u105 105),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3773,(R (R Z7793 u110 110) u122 122),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4092,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1065,(R Z5139 u96 96),Z1065,Z1065⟩,⟨(R u104 Z2082 104),(R Z6098 u122 122),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z3182,Z6989,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z335 79),Z4368,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1364,(R (R (R Z5370 u22 22) u86 86) u96 96),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6404,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3359,(R (R Z7291 u82 82) u122 122),Z3359,Z3359⟩⟩,⟨⟨Z565,Z4722,Z565,Z565⟩,⟨Z1533,Z5550,Z1533,Z1533⟩,⟨(R Z2670 u20 20),(R Z6598 u122 122),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3619,(R Z7649 u98 98),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z749 79),(R Z4968 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1892,Z5828,Z1892,Z1892⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6819 u98 98),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3829⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4152,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u88 Z1161 88),Z5192,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z6198 u82 82),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u63 Z3234 63),(R Z7015 u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u104 Z383 104),Z4448,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1398,(R (R Z5388 u22 22) u86 86),Z1398,Z1398⟩,⟨(R u49 Z2515 49),Z6460,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3439,(R (R Z7361 u98 98) u122 122),Z3439,Z3439⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R (R Z4785 u22 22) u86 86),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R Z1627 u24 24),Z5623,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2707 49),(R (R Z6672 u105 105) u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3666,(R Z7694 u98 98),Z3666,Z3666⟩⟩,⟨⟨(R u15 Z768 15),(R Z5002 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1930,Z5955,Z1930,Z1930⟩,⟨Z3018,(R (R Z6846 u98 98) u118 118),Z3018,Z3018⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3992,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,(R (R Z5078 u22 22) u86 86),Z934,Z934⟩,⟨(R u104 Z2006 104),(R Z6008 u105 105),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3086,(R Z6909 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z244,(R (R (R Z4271 u22 22) u86 86) u96 96),Z244,Z244⟩,⟨Z1262,(R (R Z5336 u22 22) u86 86),Z1262,Z1262⟩,⟨Z2300,Z6248,Z2300,Z2300⟩,⟨(R u63 Z3267 63),(R (R Z7228 u82 82) u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4568,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1455,(R (R Z5415 u22 22) u86 86),Z1455,Z1455⟩,⟨(R u49 Z2544 49),(R Z6534 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3505,(R Z7568 u98 98),Z3505,Z3505⟩⟩,⟨⟨Z671,Z4859,Z671,Z671⟩,⟨Z1789,(R Z5723 u96 96),Z1789,Z1789⟩,⟨(R Z2779 u22 22),(R Z6721 u98 98),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3746,(R (R (R Z7755 u98 98) u105 105) u110 110),Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z88,Z4048,Z88,Z88⟩,⟨(R u84 Z1004 84),Z5115,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z2068 104),(R Z6063 u98 98),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u63 Z3138 63),(R Z6970 u122 122),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4304 u22 22) u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1299,(R (R Z5354 u22 22) u86 86),Z1299,Z1299⟩,⟨Z2363,Z6302,Z2363,Z2363⟩,⟨Z3318,(R (R Z7254 u82 82) u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z519 15),Z4648,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1500,Z5519,Z1500,Z1500⟩,⟨(R u49 Z2609 49),(R (R Z6564 u98 98) u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3572,(R Z7631 u122 122),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4940 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5781,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u127 Z2852 127),(R (R Z6763 u82 82) u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3797,(R Z7812 u110 110),Z3797,Z3797⟩⟩⟩,⟨⟨⟨Z141,Z4106,Z141,Z141⟩,⟨(R Z1072 u86 86),(R Z5147 u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2107 u42 42),(R Z6172 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3195,(R Z6993 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z344 79),Z4400,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1370,(R (R Z5374 u22 22) u86 86),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6414,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3378,Z7298,Z3378,Z3378⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R (R Z4735 u22 22) u86 86),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5581,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u84 Z2682 84),(R Z6616 u110 110),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3635,Z7657,Z3635,Z3635⟩⟩,⟨⟨(R u79 Z754 79),Z4976,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1899,Z5864,Z1899,Z1899⟩,⟨(R u49 Z2927 49),(R Z6827 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4172,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1181,(R (R (R Z5316 u22 22) u86 86) u96 96),Z1181,Z1181⟩,⟨(R u108 Z2274 108),(R Z6204 u82 82),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3248 127),(R Z7034 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u104 Z392 104),Z4460,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1406,(R (R Z5393 u22 22) u86 86),Z1406,Z1406⟩,⟨(R u113 Z2526 113),(R Z6486 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3455,Z7412,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4789 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1631 u24 24),(R Z5660 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2738 113),(R (R Z6695 u110 110) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3683,(R Z7708 u110 110),Z3683,Z3683⟩⟩,⟨⟨(R u79 Z793 79),(R Z5010 u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1934,Z5968,Z1934,Z1934⟩,⟨(R u63 Z3025 63),(R Z6852 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26187 ok26187)
