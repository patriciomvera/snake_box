import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s27082 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 57349) (lf 57349)) (node (lf 7046766631) (lf 1008898681950601256) (lf 7046766631) (lf 7046766631)) (node (lf 114912858300559) (lf 12818939916) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194343) (lf 101166210285606) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476885643) (lf 864785697394393132) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 7822257251347178405932) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544200349672429617172) (lf 1826904) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16712130793) (lf 13556711498) (lf 16712130793) (lf 16712130793))) (node (node (lf 954848892909928580) (lf 1008919577168183374) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399648923) (lf 14630469684) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101305051) (lf 108864469663814) (lf 15101305051) (lf 15101305051)) (lf 3227913)) (node (node (lf 8117414155484147122316) (lf 92369446043676) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953940565910645915652) (lf 116562057658446) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577798375) (lf 1044936275599491080) (lf 16577798375) (lf 16577798375)) (lf 3440961))) (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (node (lf 102816082665643) (lf 1008898681950765096) (lf 102816082665643) (lf 102816082665643)) (node (lf 62128917192783) (lf 909808494965243924) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107241) (lf 115460130095146) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 94568470126730) (lf 116559171977268) (lf 94568470126730) (lf 94568470126730)) (node (lf 4094074901) (lf 1116987273641525292) (lf 4094074901) (lf 4094074901)) (node (lf 103367511432038939215151126) (lf 1004418177570586674) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846250171) (lf 6936804531906789441586) (lf 16846250171) (lf 16846250171))) (node (node (lf 10738647188) (lf 1117015865977405536) (lf 10738647188) (lf 10738647188)) (node (lf 33539064438813) (lf 1116992771199664182) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827031) (lf 114362027802704) (lf 1827031) (lf 1827031)) (lf 3326229)) (node (node (lf 1269903) (lf 7084387479601361141788) (lf 1269903) (lf 1269903)) (node (lf 963883583311200390) (lf 131956428636256) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 132506789404841) (lf 7231889365801174908940) (lf 132506789404841) (lf 132506789404841)) (lf 3342663))) (node (node (node (lf 13221666949) (lf 1335312) (lf 13221666949) (lf 13221666949)) (node (lf 7315234859) (lf 8265105207707556298792) (lf 7315234859) (lf 7315234859)) (node (lf 50033618231379) (lf 1004410480183771174) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 127555295051826) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389073414974177288) (lf 1008908582051905594) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653869361651925158) (lf 8855446056262632734764) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 1004411581171810364) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007727) (lf 8560172059089269456956) (lf 1007727) (lf 1007727))) (node (node (lf 12550627475) (lf 94562832187408) (lf 12550627475) (lf 12550627475)) (node (lf 532543) (lf 954868679756546112) (lf 532543) (lf 532543)) (node (lf 942183) (lf 127556167467096) (lf 942183) (lf 942183)) (lf 3162407)) (node (node (lf 1319069) (lf 117658213859356) (lf 1319069) (lf 1319069)) (node (lf 44535120437257) (lf 93464864047112) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 846753701665669132) (lf 16040960235) (lf 16040960235)) (lf 3195219))) (node (node (node (lf 9740061023700435124228) (lf 1008895937198424092) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062952877763674252) (lf 11543150636) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8929206034056162730178) (lf 12617244732) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130803) (lf 12617187388) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161240211) (lf 116561319460936) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184567) (lf 102259413696564) (lf 136902151184567) (lf 136902151184567)) (node (lf 138003407855819) (lf 936856481008582724) (lf 138003407855819) (lf 138003407855819)) (lf 8658034801)) (node (node (lf 86322065875085) (lf 12885426192) (lf 86322065875085) (lf 86322065875085)) (node (lf 869299194305118368) (lf 15033172040) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 860261) (lf 1044926379994693640) (lf 860261) (lf 860261)) (lf 3162419)) (node (node (lf 56628540203047) (lf 7600833269868454576168) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328519691862294538) (lf 111063492804616) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1639371844329701420) (lf 114359142055956) (lf 1639371844329701420) (lf 1639371844329701420)) (lf 3318163)))) (node (node (node (node (lf 155655) (lf 3342701) (lf 155655) (lf 155655)) (node (lf 7046766601) (lf 8264961092519480180776) (lf 7046766601) (lf 7046766601)) (node (lf 113813078204559) (lf 1004406080392364044) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943791) (lf 11140792358) (lf 16040943791) (lf 16040943791))) (node (node (lf 1155085) (lf 927836092177694764) (lf 1155085) (lf 1155085)) (node (lf 11289668611578937106450) (lf 105564659515436) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 117112149942421) (lf 15571083368) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905708339384) (lf 120960238452816) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 5838921751) (lf 1008922875703066708) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109979) (lf 963886874261880884) (lf 138001260109979) (lf 138001260109979)) (node (lf 15101305045) (lf 1044943978019749958) (lf 15101305045) (lf 15101305045)) (lf 3244301)) (node (node (lf 270351) (lf 6862963500321660567580) (lf 270351) (lf 270351)) (node (lf 1026937276495052932) (lf 131955220676686) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 1044938474622779400) (lf 16040911015) (lf 16040911015)) (lf 3547567))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 129204227498123) (lf 116559507521576) (lf 129204227498123) (lf 129204227498123)) (node (lf 53331750363153) (lf 1004418175557320724) (lf 53331750363153) (lf 53331750363153)) (node (lf 1085498367919587536) (lf 129753781469226) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1140973579) (lf 864791194952532022) (lf 1140973579) (lf 1140973579)) (node (lf 30239992635415) (lf 119858310889516) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116066455) (lf 1062947375842844722) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056381) (lf 1044932977064869938) (lf 2056381) (lf 2056381))) (node (node (lf 12349341844) (lf 774711497837576208) (lf 12349341844) (lf 12349341844)) (node (lf 33538661785629) (lf 8855446061760190873654) (lf 33538661785629) (lf 33538661785629)) (node (lf 106389051217826615441096736) (lf 1044949469739343952) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3490077)) (node (node (lf 1564823) (lf 8855274910680699322396) (lf 1564823) (lf 1564823)) (node (lf 44535120453701) (lf 8265105228598277226574) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835899561) (lf 97865930522636) (lf 136904835899561) (lf 136904835899561)) (lf 3195211))) (node (node (node (lf 2617319431) (lf 119857706909712) (lf 2617319431) (lf 2617319431)) (node (lf 4094009357) (lf 9150593959243499175976) (lf 4094009357) (lf 4094009357)) (node (lf 50033618214931) (lf 122606687289382) (lf 50033618214931) (lf 50033618214931)) (node (lf 2040051) (lf 108863999754296) (lf 2040051) (lf 2040051))) (node (node (lf 3422724115) (lf 12886237248) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 105564793733166) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438565960) (lf 105015977639996) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 115457138689183988937637950) (lf 990895278289256508) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698373275) (lf 1008900880973791248) (lf 14698373275) (lf 14698373275)) (node (lf 1581247) (lf 113262583201856) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 1044956066809110620) (lf 1925349) (lf 1925349)) (lf 3522857)) (node (node (lf 1843361) (lf 136349911810076) (lf 1843361) (lf 1843361)) (node (lf 57730333810761) (lf 105015306240008) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040943819) (lf 8707754992490189996044) (lf 16040943819) (lf 16040943819)) (lf 3391829))) (node (node (node (lf 9740205152083120300036) (lf 819747502097350696) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 61026049810471) (lf 981879282806980652) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929206034056095482002) (lf 14966882372) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 108864805060676) (lf 16577880279) (lf 16577880279))) (node (node (lf 29139004465171) (lf 123156241842248) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526441) (lf 1080966172666970164) (lf 12953526441) (lf 12953526441)) (node (lf 8191345281055680184474) (lf 107758515585092) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8657969217)) (node (node (lf 121506572230797) (lf 116553870278672) (lf 121506572230797) (lf 121506572230797)) (node (lf 581699) (lf 1008919572671742024) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 13153894408) (lf 15906709733) (lf 15906709733)) (lf 3424567)) (node (node (lf 96218610196615) (lf 8264916056523206393896) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053962173398212802) (lf 122609505796104) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175177957) (lf 129752305074196) (lf 16175177957) (lf 16175177957)) (lf 3473761)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 15570641062) (lf 864783492264230952) (lf 15570641062) (lf 15570641062)) (node (lf 8191291231262545068174) (lf 122604942458892) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8855513644349823500462) (lf 8560172046994641551398) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 24740957921293) (lf 1080958479508570156) (lf 24740957921293) (lf 24740957921293)) (node (lf 1089973376620322978) (lf 9150449846254446313516) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14832803989) (lf 860290894866645042) (lf 14832803989) (lf 14832803989)) (node (lf 8255135803) (lf 120960372670546) (lf 8255135803) (lf 8255135803))) (node (node (lf 1761431) (lf 1008923975214694486) (lf 1761431) (lf 1761431)) (node (lf 9224227824150619963546) (lf 102266795671606) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1008927827197329564) (lf 1004418179181199434) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3408145)) (node (node (lf 778255) (lf 95667980976156) (lf 778255) (lf 778255)) (node (lf 98531217821735768226848834) (lf 131955623329876) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1908841) (lf 114355115524104) (lf 1908841) (lf 1908841)) (lf 3260741))) (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 131952670539816) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 132506252353743) (lf 1004423673115541524) (lf 132506252353743) (lf 132506252353743)) (node (lf 132506990739664) (lf 1062942977796276266) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 5301985295) (lf 963870386754863158) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 8265069181109560524844) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553853078) (lf 1004413779926663224) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1941725) (lf 8707709980683172020280) (lf 1941725) (lf 1941725))) (node (node (lf 6107144219) (lf 954855485616750608) (lf 6107144219) (lf 6107144219)) (node (lf 103916399599773) (lf 8043645209526441345082) (lf 103916399599773) (lf 103916399599773)) (node (lf 123709890896033) (lf 990907373118521426) (lf 123709890896033) (lf 123709890896033)) (lf 3473695)) (node (node (lf 8191210140627507527822) (lf 8265006121918684200988) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 48933703852103) (lf 8265123247394833252438) (lf 48933703852103) (lf 48933703852103)) (node (lf 1080992019110461608) (lf 108861046964236) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3359055))) (node (node (node (lf 13355835527) (lf 774708756574732316) (lf 13355835527) (lf 13355835527)) (node (lf 11068532865973856059404) (lf 6862972516317008347180) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 102158438002440724053245970) (lf 860285396771553322) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2040021) (lf 12348751928) (lf 2040021) (lf 2040021))) (node (node (lf 5570453523) (lf 963875884313002048) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558569) (lf 1008901980485648430) (lf 35737953558569) (lf 35737953558569)) (node (lf 67626206978123) (lf 1004423675799896124) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056383) (lf 936856480538820676) (lf 2056383) (lf 2056383))) (node (node (lf 33537050976269) (lf 4832264208) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581121) (lf 123158187999296) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 666609712007053320) (lf 1925351) (lf 1925351)) (lf 3326251)) (node (node (lf 1466531) (lf 9150566931048665137180) (lf 1466531) (lf 1466531)) (node (lf 99135754527527676485877828) (lf 105015977410568) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15772246187) (lf 1062926485121859596) (lf 15772246187) (lf 15772246187)) (lf 3490135))) (node (node (node (lf 2885902347) (lf 107213658587176) (lf 2885902347) (lf 2885902347)) (node (lf 96218744414351) (lf 100067101294636) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972369429) (lf 14966931530) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577650871) (lf 120959433146436) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981059645083369476) (lf 13825761358) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1116998273120780456) (lf 1008911876090232884) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1810525) (lf 1044942878508122180) (lf 1810525) (lf 1810525)) (lf 3195139)) (node (node (lf 121506840682637) (lf 14227767312) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630403) (lf 1117009263874179144) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 14764703752) (lf 15906676933) (lf 15906676933)) (lf 3359035)) (node (node (lf 6715398561535624495238) (lf 95668786282536) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8634058124478159274122) (lf 120952655151112) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080994218402152620) (lf 846758099712180244) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3162467)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 32438747504683) (lf 9150449844055423057960) (lf 32438747504683) (lf 32438747504683)) (node (lf 1712209) (lf 1004406080929234964) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992464) (lf 101166478721066) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 95118293049477) (lf 105564055535668) (lf 95118293049477) (lf 95118293049477)) (node (lf 4094074931) (lf 963864884029227052) (lf 4094074931) (lf 4094074931)) (node (lf 48934106587207) (lf 1004410480989077554) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056379) (lf 15838576728) (lf 2056379) (lf 2056379))) (node (node (lf 14429905047) (lf 1008926174237950042) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026797) (lf 9150449851752004452406) (lf 35738222026797) (lf 35738222026797)) (node (lf 778327) (lf 1004423676739420234) (lf 778327) (lf 778327)) (lf 3522833)) (node (node (lf 1319055) (lf 10469408796) (lf 1319055) (lf 1319055)) (node (lf 98531217821735768159698950) (lf 136353804124246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500509225) (lf 7674512144379207122956) (lf 66527500509225) (lf 66527500509225)) (lf 3211591))) (node (node (node (lf 4630683653) (lf 10939170832) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 8265096200508301541416) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131956429430990) (lf 1062972117538930708) (lf 131956429430990) (lf 131956429430990)) (node (lf 2056435) (lf 114361155321906) (lf 2056435) (lf 2056435))) (node (node (lf 13892706439) (lf 107214866546746) (lf 13892706439) (lf 13892706439)) (node (lf 101717107859607) (lf 8265096202707324796972) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882133) (lf 1062972119954849848) (lf 66526426882133) (lf 66526426882133)) (node (lf 137454792966332) (lf 1044936275599753272) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 10537361555) (lf 94561490010128) (lf 10537361555) (lf 10537361555)) (node (lf 12953559213) (lf 116560715481146) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 1062964968028889170) (lf 843877) (lf 843877)) (lf 3227941)) (node (node (lf 6509830173) (lf 963856087936204828) (lf 6509830173) (lf 6509830173)) (node (lf 48933166964745) (lf 81370235961352) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925227) (lf 127552744914956) (lf 1925227) (lf 1925227)) (lf 3539279))) (node (node (node (lf 891803995751956615) (lf 10940022812) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 103365704237196) (lf 819749693805723692) (lf 103365704237196) (lf 103365704237196)) (node (lf 133605092925651) (lf 12819251250) (lf 133605092925651) (lf 133605092925651)) (node (lf 2023543) (lf 107764756545596) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 1116998271643877440) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023605) (lf 100060390408244) (lf 66524816023605) (lf 66524816023605)) (node (lf 138003542139091) (lf 891820484734795844) (lf 138003542139091) (lf 138003542139091)) (node (lf 1958111) (lf 936857580050448454) (lf 1958111) (lf 1958111))) (node (node (lf 85835946946058649289785356) (lf 1008906378532012048) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806492703664705601568) (lf 13825065032) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990851) (lf 945837291111350280) (lf 1990851) (lf 1990851)) (lf 3408175)) (node (node (lf 1315106070263562244) (lf 6862963506918730334248) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 50033081278475) (lf 122608700391432) (lf 50033081278475) (lf 50033081278475)) (node (lf 1639371844329750628) (lf 101165002326036) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3359067))) (node (node (node (lf 11476770955) (lf 1080956280485314600) (lf 11476770955) (lf 11476770955)) (node (lf 855780147877691534) (lf 9150404810258172526636) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51133264076869) (lf 14093639762) (lf 51133264076869) (lf 51133264076869)) (node (lf 13872528070710259417176) (lf 13288276038) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 117108525670547) (lf 15033720928) (lf 117108525670547) (lf 117108525670547)) (node (lf 67623924949035) (lf 117653516124212) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555767837) (lf 1062972120760156228) (lf 53332555767837) (lf 53332555767837)) (lf 3326211)) (node (node (lf 6936696433977169445004) (lf 6346436651858344083484) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 55531042054213) (lf 1117010363385823304) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047274535) (lf 846777889042399240) (lf 7047274535) (lf 7047274535)) (lf 3277117)) (node (node (lf 8486322024707295297670) (lf 864783491727261736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929465358) (lf 129755190755336) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 8117504222524730900500) (lf 7584211023) (lf 7584211023)) (lf 3178857))))) (node (node (node (node (node (lf 90117) (lf 3195245) (lf 90117) (lf 90117)) (node (lf 57727112241161) (lf 7084369471799921393704) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405666967751) (lf 9396019212) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194319) (lf 103365233573926) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624369291) (lf 94568939323436) (lf 13624369291) (lf 13624369291)) (node (lf 32439284441139) (lf 8043618180232095678508) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832804051) (lf 14764728412) (lf 14832804051) (lf 14832804051)) (node (lf 16712130745) (lf 129755928952906) (lf 16712130745) (lf 16712130745))) (node (node (lf 1237015) (lf 1080977171206242382) (lf 1237015) (lf 1237015)) (node (lf 138001394393267) (lf 15033172020) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709890977949) (lf 108858027212870) (lf 123709890977949) (lf 123709890977949)) (lf 3293449)) (node (node (lf 8117414157133615890572) (lf 7895963154052764991516) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125358554259650) (lf 117661569302606) (lf 125358554259650) (lf 125358554259650)) (node (lf 15638257863) (lf 882808885621522440) (lf 15638257863) (lf 15638257863)) (lf 3473729))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 96218878664843) (lf 1080956277062434856) (lf 96218878664843) (lf 96218878664843)) (node (lf 53331750412305) (lf 1004413777510744084) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192107217) (lf 11409227818) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 774704907278172292) (lf 123156241842228) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11363464596172608782356) (lf 113261241024556) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 103367511432038939215052822) (lf 122607492595762) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846119099) (lf 7674692309255023198258) (lf 16846119099) (lf 16846119099))) (node (node (lf 101165808402580) (lf 837755296490422288) (lf 101165808402580) (lf 101165808402580)) (node (lf 35738221977645) (lf 116560447045686) (lf 35738221977645) (lf 35738221977645)) (node (lf 1827023) (lf 114355585351760) (lf 1827023) (lf 1827023)) (lf 3375389)) (node (node (lf 1564827) (lf 837755297430192156) (lf 1564827) (lf 1564827)) (node (lf 1035941177349128326) (lf 136354475212896) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835915945) (lf 7305676342096147333132) (lf 136904835915945) (lf 136904835915945)) (lf 3424585))) (node (node (node (lf 1105927) (lf 113260637044752) (lf 1105927) (lf 1105927)) (node (lf 33538124898317) (lf 8855401018067335692328) (lf 33538124898317) (lf 33538124898317)) (node (lf 63227757764691) (lf 1004411579695415334) (lf 63227757764691) (lf 63227757764691)) (node (lf 16846315731) (lf 129754318340146) (lf 16846315731) (lf 16846315731))) (node (node (lf 10035389081661512728588) (lf 1080966176089964602) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9076653869361651925142) (lf 9150593961442522431532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769429) (lf 909830485197799484) (lf 66526963769429) (lf 66526963769429)) (node (lf 974959) (lf 936852082492309564) (lf 974959) (lf 974959))) (node (node (lf 14698111123) (lf 11543085072) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 1008911876090298432) (lf 516155) (lf 516155)) (node (lf 942187) (lf 127550328922200) (lf 942187) (lf 942187)) (lf 3309863)) (node (node (lf 12953329821) (lf 119857237147676) (lf 12953329821) (lf 12953329821)) (node (lf 57730333745221) (lf 1564680) (lf 57730333745221) (lf 57730333745221)) (node (lf 16846266603) (lf 8707709956493916209164) (lf 16846266603) (lf 16846266603)) (lf 3227987))) (node (node (node (lf 9740205138888510980100) (lf 1008913529384468508) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129754989961356) (lf 927836086473228332) (lf 129754989961356) (lf 129754989961356)) (node (lf 8043744303020015894674) (lf 14966816828) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130791) (lf 120958896275516) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161436819) (lf 117658683621448) (lf 14161436819) (lf 14161436819)) (node (lf 12416639145) (lf 12482723892) (lf 12416639145) (lf 12416639145)) (node (lf 120410684874907) (lf 1004417079266902084) (lf 120410684874907) (lf 120410684874907)) (lf 8658034785)) (node (node (lf 103914386186389) (lf 1008911876090232848) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115624304800) (lf 16107044936) (lf 106115624304800) (lf 106115624304800)) (node (lf 7315693637) (lf 11408850952) (lf 7315693637) (lf 7315693637)) (lf 3227955)) (node (node (lf 10847144907794660253702) (lf 7822194198753371848744) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 99740291233317385788735498) (lf 111057050353672) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177963) (lf 9932832788) (lf 16175177963) (lf 16175177963)) (lf 3375457)))) (node (node (node (node (lf 9518817189505810874372) (lf 3285391) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 10920940896786378440712) (lf 9150404808059149271080) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 131405532717199) (lf 882810539720867852) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911055) (lf 127554489745446) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944059559947) (lf 954857689941966892) (lf 15944059559947) (lf 15944059559947)) (node (lf 11289920813158069854226) (lf 7822284272944942678060) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 14295916693) (lf 15839256684) (lf 14295916693) (lf 14295916693)) (node (lf 2056315) (lf 127557308317776) (lf 2056315) (lf 2056315))) (node (node (lf 1237139) (lf 1008922877850550356) (lf 1237139) (lf 1237139)) (node (lf 7010609527555859234970) (lf 981901273039798324) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709890928797) (lf 1062972120894373958) (lf 123709890928797) (lf 123709890928797)) (lf 3293453)) (node (node (lf 778273) (lf 7084324429206577840156) (lf 778273) (lf 778273)) (node (lf 1630279) (lf 117661971955796) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 945863679390810120) (lf 16577781959) (lf 16577781959)) (lf 3178821))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 129205167055019) (lf 117659019165736) (lf 129205167055019) (lf 129205167055019)) (node (lf 62127843385361) (lf 81370236518420) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507124990184) (lf 8707709972986590625834) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1140973575) (lf 107214598111286) (lf 1140973575) (lf 1140973575)) (node (lf 65424633258023) (lf 123156845821996) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553951430) (lf 1062972119552196658) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846266589) (lf 7231970454783723536440) (lf 16846266589) (lf 16846266589))) (node (node (lf 1269787) (lf 92363808899088) (lf 1269787) (lf 1269787)) (node (lf 11658617006051033448476) (lf 864793387868880954) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 106390194929471084095537184) (lf 1062963868517261392) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3522845)) (node (node (lf 1826967) (lf 864776895194464284) (lf 1826967) (lf 1826967)) (node (lf 48933166964805) (lf 8265105231896812109908) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905372803241) (lf 101164465455116) (lf 136905372803241) (lf 136905372803241)) (lf 3244363))) (node (node (node (lf 4764803079) (lf 123156241842192) (lf 4764803079) (lf 4764803079)) (node (lf 7315365933) (lf 9150666016837537234984) (lf 7315365933) (lf 7315365933)) (node (lf 63227757748243) (lf 1062972118746890278) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712098005) (lf 111063023042616) (lf 16712098005) (lf 16712098005))) (node (node (lf 5570207763) (lf 12885450816) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558581) (lf 11677532206) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691900407449987498068) (lf 103360469073980) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2056439) (lf 1044938474623008828) (lf 2056439) (lf 2056439))) (node (node (lf 8043618171440365453450) (lf 1080958476085461008) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564859) (lf 116561118134336) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 1062970465587028060) (lf 1990885) (lf 1990885)) (lf 3162411)) (node (node (lf 15101075617) (lf 8043735265026314502172) (lf 15101075617) (lf 15101075617)) (node (lf 48933703852041) (lf 97862910623752) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943787) (lf 8117504218126684389388) (lf 16040943787) (lf 16040943787)) (lf 3359063))) (node (node (node (lf 1138699) (lf 837761900606865448) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594852390) (lf 1008900880973856812) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1744981) (lf 13289119814) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 114362363281476) (lf 16577880247) (lf 16577880247))) (node (node (lf 46732801187861) (lf 123158389325896) (lf 46732801187861) (lf 46732801187861)) (node (lf 136902151184553) (lf 105557948629044) (lf 136902151184553) (lf 136902151184553)) (node (lf 9224371956933029675162) (lf 122608700555332) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8657838145)) (node (node (lf 88521223348365) (lf 123151745351696) (lf 88521223348365) (lf 88521223348365)) (node (lf 614467) (lf 963886874261880904) (lf 614467) (lf 614467)) (node (lf 1908965) (lf 13288128520) (lf 1908965) (lf 1908965)) (lf 3473719)) (node (node (lf 127005338443943) (lf 8855211866882985787432) (lf 127005338443943) (lf 127005338443943)) (node (lf 981897982089117834) (lf 115455096930312) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507057823917) (lf 7674647256766074994708) (lf 132507057823917) (lf 132507057823917)) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 127555698237606) (lf 105564391079976) (lf 127555698237606) (lf 127555698237606)) (node (lf 8781650092566125297806) (lf 1062972117002059788) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974385) (lf 8707755006783841157158) (lf 1974385) (lf 1974385))) (node (node (lf 9887652990688889487364) (lf 1116987276527599660) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1089971177395601554) (lf 11543314476) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14295802005) (lf 1004406082942500914) (lf 14295802005) (lf 14295802005)) (node (lf 2056435) (lf 129756465823826) (lf 2056435) (lf 2056435))) (node (node (lf 14429642899) (lf 1008923977362178134) (lf 14429642899) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 864791188845625398) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 111057050468426) (lf 1826911) (lf 1826911)) (lf 3440913)) (node (node (lf 86441664369572614215221262) (lf 837755296490618908) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98530627489893313900199942) (lf 136353669906516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642313) (lf 115454627168264) (lf 66528037642313) (lf 66528037642313)) (lf 3293509))) (node (node (node (lf 106501) (lf 89620666875920) (lf 106501) (lf 106501)) (node (lf 8633913991695816810658) (lf 136350717116456) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 131956429430990) (lf 1044940126843371540) (lf 131956429430990) (lf 131956429430990)) (node (lf 7986896947) (lf 101167015591986) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745222795) (lf 1008906383028650038) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957927) (lf 8855364991469339918380) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 1004417078461595704) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1941693) (lf 7305793459875714990136) (lf 1941693) (lf 1941693))) (node (node (lf 3959644179) (lf 963862685005709328) (lf 3959644179) (lf 3959644179)) (node (lf 12685107373) (lf 8265006138411358617658) (lf 12685107373) (lf 12685107373)) (node (lf 123709958095056) (lf 1004423677276291154) (lf 123709958095056) (lf 123709958095056)) (lf 3490079)) (node (node (lf 1318945) (lf 8855301932278463594524) (lf 1318945) (lf 1318945)) (node (lf 57729796874311) (lf 9150593984532266614870) (lf 57729796874311) (lf 57729796874311)) (node (lf 1117020816129425576) (lf 114358605185036) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3440975))) (node (node (node (lf 11208417415) (lf 89620667072540) (lf 11208417415) (lf 11208417415)) (node (lf 103915460059277) (lf 7084333445201925619756) (lf 103915460059277) (lf 103915460059277)) (node (lf 102158438020455122562727954) (lf 882798991828877354) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16711983317) (lf 120958627840056) (lf 16711983317) (lf 16711983317))) (node (node (lf 10134659219) (lf 981890282822516800) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 116559910174766) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398212635) (lf 1044940129527726140) (lf 51133398212635) (lf 51133398212635)) (node (lf 2023663) (lf 8117513256112264724548) (lf 2023663) (lf 2023663))) (node (node (lf 51129237020685) (lf 426000) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806208975238779568160) (lf 131954281152576) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990887) (lf 9395339272) (lf 1990887) (lf 1990887)) (lf 3375405)) (node (node (lf 3557138473) (lf 6420241649148895789096) (lf 3557138473) (lf 3557138473)) (node (lf 99135754527527676485877768) (lf 122608163454984) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9224444023324234301610) (lf 8560036929110215540756) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178841))) (node (node (node (lf 5033517067) (lf 11275624488) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971431) (lf 7600878308063751618604) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995625029) (lf 13959299135) (lf 51132995625029) (lf 51132995625029)) (node (lf 9150697582724241866934) (lf 127556503011396) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 83418980840616371454885892) (lf 14227767363) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1531963) (lf 1080969471201902644) (lf 1531963) (lf 1531963)) (node (lf 53332555817045) (lf 1044942872669577284) (lf 53332555817045) (lf 53332555817045)) (lf 3219847)) (node (node (lf 103914386137229) (lf 14630469648) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663171) (lf 981902372551442504) (lf 1663171) (lf 1663171)) (node (lf 1876165) (lf 15570108424) (lf 1876165) (lf 1876165)) (lf 3391803)) (node (node (lf 8486322024707362447522) (lf 7600842277067709333544) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1695823) (lf 122610311200776) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 8560136008302017871892) (lf 1957999) (lf 1957999)) (lf 3228003)))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 11274879016) (lf 58827831894059) (lf 58827831894059)) (node (lf 53331750412361) (lf 882810540257738772) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577380161132323242064) (lf 103365502009386) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 774704907278172292) (lf 13086818356) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3557187605) (lf 981879282807144492) (lf 3557187605) (lf 3557187605)) (node (lf 48934106587159) (lf 891817741525762098) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846315739) (lf 127558113624156) (lf 16846315739) (lf 16846315739))) (node (node (lf 12416376981) (lf 1008926176385433690) (lf 12416376981) (lf 12416376981)) (node (lf 35738222026781) (lf 12214403126) (lf 35738222026781) (lf 35738222026781)) (node (lf 778319) (lf 1044946171204460618) (lf 778319) (lf 778319)) (lf 3178773)) (node (node (lf 1564833) (lf 1008892084880834588) (lf 1564833) (lf 1564833)) (node (lf 127008023109831) (lf 123159932829786) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807456308923179341512744) (lf 666609716570521612) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3227975))) (node (node (node (lf 565253) (lf 102265520603152) (lf 565253) (lf 565253)) (node (lf 1417261) (lf 8855392010868080934952) (lf 1417261) (lf 1417261)) (node (lf 131956429430990) (lf 12819152934) (lf 131956429430990) (lf 131956429430990)) (node (lf 1990867) (lf 115460666966066) (lf 1990867) (lf 1990867))) (node (node (lf 13892968591) (lf 12483584058) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669479) (lf 9150539918246993887276) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348809) (lf 882810542942093372) (lf 53332287348809) (lf 53332287348809)) (node (lf 1056891) (lf 1062950674377670712) (lf 1056891) (lf 1056891))) (node (node (lf 10537361547) (lf 819749693805658128) (lf 10537361547) (lf 10537361547)) (node (lf 12953559197) (lf 119859250413626) (lf 12953559197) (lf 12953559197)) (node (lf 876645) (lf 1062972121699680338) (lf 876645) (lf 876645)) (lf 3260709)) (node (node (lf 4362346513) (lf 1116978477548503068) (lf 4362346513) (lf 4362346513)) (node (lf 57729259986953) (lf 122605478772744) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742795) (lf 129751768203276) (lf 7315742795) (lf 7315742795)) (lf 3211601))) (node (node (node (lf 40133315338247) (lf 927831143905607708) (lf 40133315338247) (lf 40133315338247)) (node (lf 129754989961386) (lf 837764092583641132) (lf 129754989961386) (lf 129754989961386)) (node (lf 118211795902611) (lf 14966734898) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147479) (lf 111063291478076) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 1335368) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119913) (lf 12214255668) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510733439131) (lf 1004411581708681284) (lf 121510733439131) (lf 121510733439131)) (node (lf 1958079) (lf 1044943972181147718) (lf 1958079) (lf 1958079))) (node (node (lf 85837127537679366701088780) (lf 1080963973643681808) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705568800) (lf 14227767368) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8929278100447367282850) (lf 81369766199304) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457327)) (node (node (lf 1315106070263595012) (lf 7084324435803647606824) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 12175328519692063694914) (lf 108864469516296) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429734148749317144620) (lf 103364025614356) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3391835))) (node (node (node (lf 13624254603) (lf 94568939159596) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260774) (lf 7084387488397454164012) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51133264076821) (lf 14966997074) (lf 51133264076821) (lf 51133264076821)) (node (lf 13872528070710259417144) (lf 120959567364166) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537312389) (lf 15033983072) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550665754) (lf 123151745351732) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839366271999406669852) (lf 936857586962661446) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3350935)) (node (node (lf 8117288054694580748428) (lf 6715371533333206204444) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11953868501719538221060) (lf 1080983764853276744) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7986798631) (lf 882806686598234120) (lf 7986798631) (lf 7986798631)) (lf 3350935)) (node (node (lf 1384489) (lf 92363808997416) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929432590) (lf 129757338238984) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584210991) (lf 8117513229723985657876) (lf 7584210991) (lf 7584210991)) (lf 3211625))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 155653) (lf 155653)) (node (lf 3825541129) (lf 819747495990444072) (lf 3825541129) (lf 3825541129)) (node (lf 114912858267791) (lf 14966423564) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194287) (lf 108862791794726) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624500363) (lf 11544059948) (lf 13624500363) (lf 13624500363)) (node (lf 63225610018867) (lf 8264979109117012951084) (lf 63225610018867) (lf 63225610018867)) (node (lf 121510330785941) (lf 14967079004) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905775456441) (lf 115462680232016) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3691175955) (lf 963886881576763476) (lf 3691175955) (lf 3691175955)) (node (lf 103916399583387) (lf 16107044916) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853205) (lf 990900776048754758) (lf 14832853205) (lf 14832853205)) (lf 3326217)) (node (node (lf 270363) (lf 9150341751067296202780) (lf 270363) (lf 270363)) (node (lf 116561454579844) (lf 119860592590926) (lf 116561454579844) (lf 116561454579844)) (node (lf 15638257831) (lf 936852081955274760) (lf 15638257831) (lf 15638257831)) (lf 3506497))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129204361732267) (lf 1116985074618269736) (lf 129204361732267) (lf 129204361732267)) (node (lf 62127843434513) (lf 936830092729516052) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192074449) (lf 120957688315946) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 94568470126724) (lf 131952334995508) (lf 94568470126724) (lf 94568470126724)) (node (lf 1499191) (lf 116559775957036) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 990896933328093234) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056429) (lf 8560136024794692288562) (lf 2056429) (lf 2056429))) (node (node (lf 12349259924) (lf 864776894657298448) (lf 12349259924) (lf 12349259924)) (node (lf 35738221977629) (lf 119858981978166) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843297) (lf 122609505861712) (lf 1843297) (lf 1843297)) (lf 3391773)) (node (node (lf 1826971) (lf 102265050841116) (lf 1826971) (lf 1826971)) (node (lf 1035945575395639430) (lf 136355548954736) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803301) (lf 7674611223571009454092) (lf 136905372803301) (lf 136905372803301)) (lf 3457353))) (node (node (node (lf 1006706695) (lf 116559171977232) (lf 1006706695) (lf 1006706695)) (node (lf 59927477723179) (lf 9150548923247225389096) (lf 59927477723179) (lf 59927477723179)) (node (lf 47834460741651) (lf 1004413778718703654) (lf 47834460741651) (lf 47834460741651)) (node (lf 16846315699) (lf 103366441533496) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035389081661512728584) (lf 1116994973108994106) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9076653869361651826838) (lf 9150666019036560490540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865737) (lf 1004413780195098684) (lf 66526426865737) (lf 66526426865737)) (node (lf 909407) (lf 8117504244514963456060) (lf 909407) (lf 909407))) (node (node (lf 12550627467) (lf 927836086473162768) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 1080969471201968192) (lf 516151) (lf 516151)) (node (lf 13060808272824844976194) (lf 129749620613208) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3326247)) (node (node (lf 15100813469) (lf 123155772080156) (lf 15100813469) (lf 15100813469)) (node (lf 48933166948361) (lf 778248) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726091) (lf 7674728317161321299980) (lf 15906726091) (lf 15906726091)) (lf 3277139))) (node (node (node (lf 9740205152082650513412) (lf 774711505823563816) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1433647) (lf 954857684640104492) (lf 1433647) (lf 1433647)) (node (lf 8929188018558074372242) (lf 13154902084) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130775) (lf 127555966140476) (lf 16712130775) (lf 16712130775))) (node (node (lf 7748434236364146507923) (lf 117660831105096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297257) (lf 954865381221548084) (lf 136901614297257) (lf 136901614297257)) (node (lf 138003407855771) (lf 945863680263340100) (lf 138003407855771) (lf 138003407855771)) (lf 8658034753)) (node (node (lf 121506572230805) (lf 1116998268757737488) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115624272032) (lf 16643981384) (lf 106115624272032) (lf 106115624272032)) (node (lf 893029) (lf 12348489736) (lf 893029) (lf 893029)) (lf 3391797)) (node (node (lf 10847144912192706764806) (lf 7895981175048344272936) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 129207314800843) (lf 114362027737096) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507057873069) (lf 120956211920916) (lf 132507057873069) (lf 132507057873069)) (lf 3408225)))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (node (lf 128105521160359) (lf 837761894499958824) (lf 128105521160359) (lf 128105521160359)) (node (lf 131405532684431) (lf 1004413776973873164) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911023) (lf 129753513033766) (lf 16040911023) (lf 16040911023))) (node (node (lf 24740152582155) (lf 981879287706239020) (lf 24740152582155) (lf 24740152582155)) (node (lf 11289920815357093109778) (lf 8043645201829859950636) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 14832804037) (lf 15838576735) (lf 14832804037) (lf 14832804037)) (node (lf 8255332443) (lf 129756331606096) (lf 8255332443) (lf 8255332443))) (node (node (lf 1237127) (lf 1080980469741125716) (lf 1237127) (lf 1237127)) (node (lf 9224227824150620029098) (lf 1008922871206674484) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101304989) (lf 1004417079669555274) (lf 15101304989) (lf 15101304989)) (lf 3326221)) (node (node (lf 221199) (lf 774704902646890524) (lf 221199) (lf 221199)) (node (lf 47834058006599) (lf 119860995244116) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 107758045659144) (lf 16577781927) (lf 16577781927)) (lf 3195205))) (node (node (node (lf 73733) (lf 3383707) (lf 73733) (lf 73733)) (node (lf 129204361715851) (lf 119858042454056) (lf 129204361715851) (lf 129204361715851)) (node (lf 62128917192721) (lf 122605479329812) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507124990160) (lf 8707746001783609655338) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 3154255887) (lf 927841589735833654) (lf 3154255887) (lf 3154255887)) (node (lf 65424633159703) (lf 131952938975276) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917328870719638) (lf 882806688410271800) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846266557) (lf 846777890921480248) (lf 16846266557) (lf 16846266557))) (node (node (lf 1946378259) (lf 11274616848) (lf 1946378259) (lf 1946378259)) (node (lf 106115557187757) (lf 105565599039546) (lf 106115557187757) (lf 106115557187757)) (node (lf 106390194929471084095471648) (lf 115455096979538) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3359007)) (node (node (lf 1564815) (lf 105563585773596) (lf 1564815) (lf 1564815)) (node (lf 57729259987013) (lf 9150548947436481200212) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621465828) (lf 103363488743436) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3260747))) (node (node (node (lf 4765048839) (lf 131952334995472) (lf 4765048839) (lf 4765048839)) (node (lf 7315234829) (lf 783720896652492844) (lf 7315234829) (lf 7315234829)) (node (lf 102158438020456222141603906) (lf 12819185706) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1990869) (lf 114361557975096) (lf 1990869) (lf 1990869))) (node (node (lf 5570224147) (lf 13087801408) (lf 5570224147) (lf 5570224147)) (node (lf 31339772813353) (lf 927837185985019950) (lf 31339772813353) (lf 31339772813353)) (node (lf 1794139) (lf 122608163684412) (lf 1794139) (lf 1794139)) (node (lf 2056431) (lf 1062952873400926268) (lf 2056431) (lf 2056431))) (node (node (lf 1286173) (lf 100059182432272) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 117660629778496) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 1062972122370768988) (lf 1876163) (lf 1876163)) (lf 3244331)) (node (node (lf 1368227) (lf 8043744272225569259548) (lf 1368227) (lf 1368227)) (node (lf 57729796874249) (lf 122607492284424) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846250187) (lf 8117513225325939146764) (lf 16846250187) (lf 16846250187)) (lf 3424599))) (node (node (node (lf 2885787659) (lf 864783498371137576) (lf 2885787659) (lf 2885787659)) (node (lf 11142328850567594852366) (lf 1080958476085526572) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133264076883) (lf 14966898758) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577781975) (lf 115461874925636) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182836931262867980292) (lf 136350381572168) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16711688377) (lf 12885426228) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029609626) (lf 990899676537126980) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162371)) (node (node (lf 121506840682645) (lf 136347495497744) (lf 121506840682645) (lf 121506840682645)) (node (lf 680003) (lf 981901273039798344) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 13959299080) (lf 15638241477) (lf 15638241477)) (lf 3506487)) (node (node (lf 100616656707719) (lf 9150359772062875484200) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053955576127045770) (lf 122609640030216) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175177901) (lf 8560090972305744085012) (lf 16175177901) (lf 16175177901)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3506545) (lf 1597573) (lf 1597573)) (node (lf 15570763945) (lf 7822284270745919422504) (lf 15570763945) (lf 15570763945)) (node (lf 8781650092566125265038) (lf 9932890132) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722695761) (lf 936839987864404006) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9887652997285959254020) (lf 11678277678) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1089973376418857106) (lf 927836086473392172) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 990909030104334484) (lf 882810542271004722) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056427) (lf 14764703832) (lf 2056427) (lf 2056427))) (node (node (lf 12282159239) (lf 1117010366271782998) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 105565330604086) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 122609103208522) (lf 794719) (lf 794719)) (lf 3457297)) (node (node (lf 1319067) (lf 864776894657495068) (lf 1319067) (lf 1319067)) (node (lf 98531217785703672605851654) (lf 119861129461846) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642281) (lf 127550328864776) (lf 66528037642281) (lf 66528037642281)) (lf 3342661))) (node (node (node (lf 4630618117) (lf 92369915805712) (lf 4630618117) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 8265069178910537269288) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15034097870) (lf 1044916484390510612) (lf 15034097870) (lf 15034097870)) (node (lf 7718199347) (lf 103366038880306) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706443) (lf 1080963977066709046) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 7896161321232462676012) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348821) (lf 1004418177973239864) (lf 53332287348821) (lf 53332287348821)) (node (lf 1810621) (lf 882806687940509752) (lf 1810621) (lf 1810621))) (node (node (lf 6107127827) (lf 1008898681950502928) (lf 6107127827) (lf 6107127827)) (node (lf 12685107357) (lf 8855301948771138011194) (lf 12685107357) (lf 12685107357)) (node (lf 123709958095008) (lf 1044950575089516626) (lf 123709958095008) (lf 123709958095008)) (lf 3178789)) (node (node (lf 2214830097) (lf 10469572636) (lf 2214830097) (lf 2214830097)) (node (lf 44535120453641) (lf 122608163479612) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117024664621465768) (lf 9395961868) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3457359))) (node (node (node (lf 13355901063) (lf 837759151358033948) (lf 13355901063) (lf 13355901063)) (node (lf 130303739125901) (lf 783720897994670124) (lf 130303739125901) (lf 130303739125901)) (node (lf 102158438020456222074355730) (lf 1004418177033715754) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1876181) (lf 127555697705016) (lf 1876181) (lf 1876181))) (node (node (lf 10403094675) (lf 1008911880586788928) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136297) (lf 123156980039726) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825608357357961242) (lf 1062952873400983612) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023647) (lf 1044942872669519940) (lf 2023647) (lf 2023647))) (node (node (lf 51131384569877) (lf 864791188308672528) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705601592) (lf 136352327729216) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892515) (lf 882786895388639240) (lf 1892515) (lf 1892515)) (lf 3457325)) (node (node (lf 1315079681447624708) (lf 774711498374479912) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 1663051) (lf 107764957872136) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 93468420816916) (lf 1941613) (lf 1941613)) (lf 3211609))) (node (node (node (lf 9597722763) (lf 13087604776) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971407) (lf 7822239236948668891180) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995624981) (lf 13960208464) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 129755526299716) (lf 2039929) (lf 2039929))) (node (node (lf 10537312403) (lf 14228676692) (lf 10537312403) (lf 10537312403)) (node (lf 33539064487979) (lf 589876) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555816989) (lf 1062957277017636932) (lf 53332555816989) (lf 53332555816989)) (lf 3285391)) (node (node (lf 121506572181645) (lf 15033171984) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728707) (lf 1008923970718318664) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 15838576648) (lf 1892455) (lf 1892455)) (lf 3506491)) (node (node (lf 8486285992611741450374) (lf 7822203205952626606120) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523139655) (lf 127556167467016) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211051) (lf 7748515297854340235284) (lf 7584211051) (lf 7584211051)) (lf 3309923)))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 10994736874783114616842) (lf 954855485617012776) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 62127843434569) (lf 882786897200971796) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577380161132323209296) (lf 107763548586026) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 85771370446980) (lf 1335348) (lf 85771370446980) (lf 85771370446980)) (node (lf 4094107701) (lf 1008900880974020652) (lf 4094107701) (lf 4094107701)) (node (lf 65426915254343) (lf 1004413779524010034) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846315707) (lf 129757136912476) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416458901) (lf 1080987066810892384) (lf 12416458901) (lf 12416458901)) (node (lf 33539064504365) (lf 954863182198407222) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843423) (lf 1062972121162809418) (lf 1843423) (lf 1843423)) (lf 3277077)) (node (node (lf 1826977) (lf 1080949679992504348) (lf 1826977) (lf 1826977)) (node (lf 118211393151111) (lf 131956025983066) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807751456828358694338600) (lf 93467883945996) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3260743))) (node (node (node (lf 10000375941) (lf 105564055535632) (lf 10000375941) (lf 10000375941)) (node (lf 4094009387) (lf 9150539916047970631720) (lf 4094009387) (lf 4094009387)) (node (lf 16107962577) (lf 14966636582) (lf 16107962577) (lf 16107962577)) (node (lf 1990835) (lf 11946098738) (lf 1990835) (lf 1990835))) (node (node (lf 927837190347636870) (lf 927843788759089210) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 135801968418983) (lf 8265105209906579554348) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526963769431) (lf 1004410481660166204) (lf 66526963769431) (lf 66526963769431)) (node (lf 1056879) (lf 8707908139066776682552) (lf 1056879) (lf 1056879))) (node (node (lf 12550643867) (lf 837764092583575568) (lf 12550643867) (lf 12550643867)) (node (lf 12684992669) (lf 123157785346106) (lf 12684992669) (lf 12684992669)) (node (lf 942181) (lf 120952655151192) (lf 942181) (lf 942181)) (lf 3309861)) (node (node (lf 6509830161) (lf 113260167282716) (lf 6509830161) (lf 6509830161)) (node (lf 48933703852101) (lf 122606686879752) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742763) (lf 828739303156154380) (lf 7315742763) (lf 7315742763)) (lf 3244369))) (node (node (node (lf 40133315338245) (lf 954852741669879836) (lf 40133315338245) (lf 40133315338245)) (node (lf 129753983303820) (lf 864785690750517292) (lf 129753983303820) (lf 129753983303820)) (node (lf 133605361361107) (lf 12819300408) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147447) (lf 114361826410556) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 589891) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023593) (lf 954863182198259764) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003542139083) (lf 909834883244310596) (lf 138003542139083) (lf 138003542139083)) (node (lf 1827007) (lf 1044946171204403274) (lf 1827007) (lf 1827007))) (node (node (lf 85837127663781805736280084) (lf 1116992771199516688) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 869299194305118368) (lf 14362001480) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315726437) (lf 11140382728) (lf 7315726437) (lf 7315726437)) (lf 3506479)) (node (node (lf 1368103) (lf 774711499716657192) (lf 1368103) (lf 1368103)) (node (lf 12175256455500754599946) (lf 108858027065352) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1639371844329750572) (lf 107762072190996) (lf 1639371844329750572) (lf 1639371844329750572)) (lf 3178845))) (node (node (node (lf 11476787339) (lf 819749701120606252) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260750) (lf 837764093523214380) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972254741) (lf 1564760) (lf 48933972254741) (lf 48933972254741)) (node (lf 13872528070710259286072) (lf 127556637229126) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14295474325) (lf 16107462768) (lf 14295474325) (lf 14295474325)) (node (lf 94905178124558541550600218) (lf 131948912115764) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1567303803656110108) (lf 1004417079401119814) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3178761)) (node (node (lf 8117414157133615939732) (lf 7084306414808068325404) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11953940559313576148996) (lf 1080987063388209224) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6912794663) (lf 891813885987192840) (lf 6912794663) (lf 6912794663)) (lf 3375425)) (node (node (lf 3825541159) (lf 11274715176) (lf 3825541159) (lf 3825541159)) (node (lf 114912858300615) (lf 1004384090159480844) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449731119) (lf 990873288056700948) (lf 7449731119) (lf 7449731119)) (lf 3309929))))) (node (node (node (node (node (lf 90119) (lf 3309933) (lf 90119) (lf 90119)) (node (lf 7046897705) (lf 7822239234749645635624) (lf 7046897705) (lf 7046897705)) (node (lf 131405532717255) (lf 1004400582834143244) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943823) (lf 114360350015526) (lf 16040943823) (lf 16040943823))) (node (node (lf 7453250302387237781643) (lf 13087637548) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 63225878454323) (lf 864785691287486508) (lf 63225878454323) (lf 63225878454323)) (node (lf 14295916741) (lf 15570821224) (lf 14295916741) (lf 14295916741)) (node (lf 16712016057) (lf 13959364688) (lf 16712016057) (lf 16712016057))) (node (node (lf 3691175943) (lf 981901277938794580) (lf 3691175943) (lf 3691175943)) (node (lf 138001394393259) (lf 16643981364) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832853149) (lf 1004423676470984774) (lf 14832853149) (lf 14832853149)) (lf 3178765)) (node (node (lf 270359) (lf 774704901304713244) (lf 270359) (lf 270359)) (node (lf 125357547602052) (lf 123159127523406) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911047) (lf 103359999082504) (lf 16040911047) (lf 16040911047)) (lf 3522881))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 129205167038635) (lf 113260972589096) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192777) (lf 945837291984273428) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057856721) (lf 127554758180906) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1171471) (lf 837769597188259894) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 117659287601196) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164759) (lf 1044940128856637490) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056413) (lf 8560172053591711318066) (lf 2056413) (lf 2056413))) (node (node (lf 12349341846) (lf 10469212176) (lf 12349341846) (lf 12349341846)) (node (lf 35738221912093) (lf 123157516910646) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332555800657) (lf 990906273606893648) (lf 53332555800657) (lf 53332555800657)) (lf 3473693)) (node (node (lf 1237135) (lf 8264979100320919928860) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 8265096221399022469198) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789388457) (lf 765688908372852748) (lf 132506789388457) (lf 132506789388457)) (lf 3162443))) (node (node (node (lf 1543577607) (lf 117658683621392) (lf 1543577607) (lf 1543577607)) (node (lf 59926403964941) (lf 8855446054063609479208) (lf 59926403964941) (lf 59926403964941)) (node (lf 63228026216531) (lf 1004418176765280294) (lf 63228026216531) (lf 63228026216531)) (node (lf 16309182643) (lf 107764488110136) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035389081661512712200) (lf 105564055601216) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 9076653868811560468630) (lf 95662343880750) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769417) (lf 1004418178241675324) (lf 66526963769417) (lf 66526963769417)) (node (lf 909375) (lf 8560226102284798001212) (lf 909375) (lf 909375))) (node (node (lf 14698111115) (lf 954857684640038928) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 1116998268757803072) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 129757338239064) (lf 1892581) (lf 1892581)) (lf 3424553)) (node (node (lf 1581217) (lf 131951865233436) (lf 1581217) (lf 1581217)) (node (lf 57729259970569) (lf 1826824) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 8707745985290935238668) (lf 15906726059) (lf 15906726059)) (lf 3293523))) (node (node (node (lf 9740205152083120300038) (lf 92369915904040) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 25841409253391) (lf 963864884029063212) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929206032956583854226) (lf 13154115652) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130743) (lf 129754989428796) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 119859854393416) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 1008908577555300404) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675210) (lf 1004418178778546244) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8657969249)) (node (node (lf 103914386186381) (lf 589840) (lf 103914386186381) (lf 103914386186381)) (node (lf 565315) (lf 963883575726948424) (lf 565315) (lf 565315)) (node (lf 827461) (lf 12616957960) (lf 827461) (lf 827461)) (lf 3424565)) (node (node (lf 100617059377319) (lf 8043555127638289121320) (lf 100617059377319) (lf 100617059377319)) (node (lf 129206509461643) (lf 114355585286152) (lf 129206509461643) (lf 129206509461643)) (node (lf 15906726061) (lf 127553281785876) (lf 15906726061) (lf 15906726061)) (lf 3440993)))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 1138821) (lf 1138821)) (node (lf 12349415590) (lf 7822257249148155150376) (lf 12349415590) (lf 12349415590)) (node (lf 8781650092566125297862) (lf 1004418175020449804) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040714415) (lf 8560118003799113007142) (lf 16040714415) (lf 16040714415))) (node (node (lf 15944059559941) (lf 1008900885470511148) (lf 15944059559941) (lf 15944059559941)) (node (lf 837769598262853778) (lf 8265006130714777223212) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510330671253) (lf 15839518828) (lf 121510330671253) (lf 121510330671253)) (node (lf 8255332411) (lf 14093582418) (lf 8255332411) (lf 8255332411))) (node (node (lf 1499287) (lf 1117009268907638868) (lf 1499287) (lf 1499287)) (node (lf 9224227824150620029082) (lf 1008923970718318644) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832803997) (lf 945866978798223434) (lf 14832803997) (lf 14832803997)) (lf 3375377)) (node (node (lf 188431) (lf 94568469331996) (lf 188431) (lf 188431)) (node (lf 47834057990151) (lf 123159530176596) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 108857557303304) (lf 15503777959) (lf 15503777959)) (lf 3227973))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 129205167022219) (lf 123156577386536) (lf 129205167022219) (lf 129205167022219)) (node (lf 12396716473473078771784) (lf 990873288258060308) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 132507124957392) (lf 8707755008982864412714) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 5301739535) (lf 954863187500105782) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 136350985551916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951382) (lf 1004410481391730744) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846135485) (lf 8560136028093227171896) (lf 16846135485) (lf 16846135485))) (node (node (lf 3959660571) (lf 927833887449874448) (lf 3959660571) (lf 3959660571)) (node (lf 12953559227) (lf 7822284280641524072506) (lf 12953559227) (lf 12953559227)) (node (lf 106390194929471083827036192) (lf 122609640079442) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3408159)) (node (node (lf 1826959) (lf 7822284264148849655836) (lf 1826959) (lf 1826959)) (node (lf 40136939708425) (lf 9150593983432754987092) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150666052579048063144) (lf 107761535320076) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342667))) (node (node (node (lf 11208351879) (lf 136350381572112) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723149) (lf 6715398563727063498796) (lf 59927477723149) (lf 59927477723149)) (node (lf 102157552558725185994768402) (lf 14966669354) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2040037) (lf 115461069619256) (lf 2040037) (lf 2040037))) (node (node (lf 5570256915) (lf 927847087293972544) (lf 5570256915) (lf 5570256915)) (node (lf 66524279136309) (lf 954858784151896110) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398278219) (lf 990896933999181884) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056415) (lf 891820484265033796) (lf 2056415) (lf 2056415))) (node (node (lf 51129237069837) (lf 105557411659792) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564847) (lf 119859653066816) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 1062977062656868447) (lf 1876131) (lf 1876131)) (lf 3309867)) (node (node (lf 1400995) (lf 8265123215508996046876) (lf 1400995) (lf 1400995)) (node (lf 57730333745161) (lf 122607894986760) (lf 57730333745161) (lf 57730333745161)) (node (lf 16846250155) (lf 990868890010189836) (lf 16846250155) (lf 16846250155)) (lf 3473751))) (node (node (node (lf 5033271307) (lf 92369916067880) (lf 5033271307) (lf 5033271307)) (node (lf 11142328850567594819598) (lf 7084369473998944649260) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933972369477) (lf 13557555274) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781943) (lf 13154058308) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981046450943836164) (lf 136352529055816) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711622825) (lf 954868679756480564) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956382669815962) (lf 1004423676336767044) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3187075)) (node (node (lf 103914654638221) (lf 13825064976) (lf 103914654638221) (lf 103914654638221)) (node (lf 1614019) (lf 1008922871206674504) (lf 1614019) (lf 1614019)) (node (lf 1941733) (lf 720904) (lf 1941733) (lf 1941733)) (lf 3522871)) (node (node (lf 127005875364007) (lf 783718698971414568) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053962173196812426) (lf 6376062984) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906676909) (lf 7674692292762348781588) (lf 15906676909) (lf 15906676909)) (lf 3539297)))) (node (node (node (node (lf 1138823) (lf 3539313) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 8265006128515753967656) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 14966489108) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323242088) (lf 8560235097389424853030) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 95118293049483) (lf 102265520603188) (lf 95118293049483) (lf 95118293049483)) (node (lf 3825639475) (lf 954857684640268332) (lf 3825639475) (lf 3825639475)) (node (lf 1761367) (lf 882803389875388466) (lf 1761367) (lf 1761367)) (node (lf 2056411) (lf 15570108504) (lf 2056411) (lf 2056411))) (node (node (lf 14429642887) (lf 1117010368419266646) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026805) (lf 7822284278442500816950) (lf 35738222026805) (lf 35738222026805)) (node (lf 778331) (lf 990902975072010314) (lf 778331) (lf 778331)) (lf 3490065)) (node (node (lf 1319063) (lf 85766739230748) (lf 1319063) (lf 1319063)) (node (lf 98531217821732469624815622) (lf 123159664394326) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129453998121) (lf 81373255860236) (lf 62129453998121) (lf 62129453998121)) (lf 3162439))) (node (node (node (lf 172037) (lf 94568939094032) (lf 172037) (lf 172037)) (node (lf 8633913990596238000266) (lf 7896161319033439420456) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16107839694) (lf 1062930883168428052) (lf 16107839694) (lf 16107839694)) (node (lf 2023667) (lf 107764085456946) (lf 2023667) (lf 2023667))) (node (node (lf 11745222791) (lf 864793393975787578) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669491) (lf 8043735273822407524396) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106603593) (lf 122607895248952) (lf 48934106603593) (lf 48934106603593)) (node (lf 15906611389) (lf 891813887195267128) (lf 15906611389) (lf 15906611389))) (node (node (lf 6107389979) (lf 1116985074618007568) (lf 6107389979) (lf 6107389979)) (node (lf 106115557073053) (lf 12482838586) (lf 106115557073053) (lf 106115557073053)) (node (lf 123709957996704) (lf 1044950569250971730) (lf 123709957996704) (lf 123709957996704)) (lf 3195173)) (node (node (lf 4362346525) (lf 954848888547246108) (lf 4362346525) (lf 4362346525)) (node (lf 57730333745223) (lf 122604941836296) (lf 57730333745223) (lf 57730333745223)) (node (lf 1117024664621449384) (lf 120955675049996) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3490127))) (node (node (node (lf 13356032135) (lf 864780749122306076) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884109) (lf 8264925065921484406828) (lf 130304812884109) (lf 130304812884109)) (node (lf 120410953392339) (lf 1062972119015325738) (lf 120410953392339) (lf 120410953392339)) (node (lf 136355684057300) (lf 129754720993336) (lf 136355684057300) (lf 136355684057300))) (node (node (lf 12013707411) (lf 1080969474624847936) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542185) (lf 864791188308672564) (lf 35737953542185) (lf 35737953542185)) (node (lf 121510733439179) (lf 891820491177246788) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023615) (lf 8707908145663846449220) (lf 2023615) (lf 2023615))) (node (node (lf 51131384569869) (lf 100060390408208) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268288241696) (lf 8855446067257749012544) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990891) (lf 936830091722391560) (lf 1990891) (lf 1990891)) (lf 3359023)) (node (node (lf 1315106069726691332) (lf 6715389554328785485864) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 58829979639883) (lf 107758515421192) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129722662957) (lf 97866467393556) (lf 62129722662957) (lf 62129722662957)) (lf 3277145))) (node (node (node (lf 10403029131) (lf 1008898686447255592) (lf 10403029131) (lf 10403029131)) (node (lf 131403384938639) (lf 8264961094718503436332) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 13959422032) (lf 46734814781461) (lf 46734814781461)) (node (lf 66527500640313) (lf 114362497499206) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14295408787) (lf 14362894422) (lf 14295408787) (lf 14295408787)) (node (lf 32439015923739) (lf 116553870278708) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398294557) (lf 1062957271447494724) (lf 51133398294557) (lf 51133398294557)) (lf 3293443)) (node (node (lf 121508719730829) (lf 16107044880) (lf 121508719730829) (lf 121508719730829)) (node (lf 1613893) (lf 1080981565829988424) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 1044932977064558600) (lf 7047274567) (lf 7047274567)) (lf 3178813)) (node (node (lf 8486322021408760414342) (lf 819747494782468136) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 61028331806791) (lf 127550328922120) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584211047) (lf 8117450179329202356244) (lf 7584211047) (lf 7584211047)) (lf 3342691)))) (node (node (node (node (lf 1335435) (lf 3473785) (lf 1335435) (lf 1335435)) (node (lf 10994736881380184383498) (lf 963862685005971496) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 44535523123217) (lf 891794096455729172) (lf 44535523123217) (lf 44535523123217)) (node (lf 13577380161132188991568) (lf 114360618450986) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 94567463469188) (lf 1597492) (lf 94567463469188) (lf 94567463469188)) (node (lf 3825639445) (lf 1080958476085690412) (lf 3825639445) (lf 3825639445)) (node (lf 48934106488855) (lf 945860937054306354) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846250203) (lf 129757942218856) (lf 16846250203) (lf 16846250203))) (node (node (lf 101165808402580) (lf 1117015863829921888) (lf 101165808402580) (lf 101165808402580)) (node (lf 33539064504349) (lf 1008906378532159542) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827035) (lf 1004418179583852624) (lf 1827035) (lf 1827035)) (lf 3293461)) (node (node (lf 1269911) (lf 100066027552796) (lf 1269911) (lf 1269911)) (node (lf 1035945575865442498) (lf 136354072559706) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136905372803303) (lf 6936741460621285212172) (lf 136905372803303) (lf 136905372803303)) (lf 3293511))) (node (node (node (lf 13221601413) (lf 10939334672) (lf 13221601413) (lf 13221601413)) (node (lf 3020251149) (lf 8043744278822639026216) (lf 3020251149) (lf 3020251149)) (node (lf 1728595) (lf 1004406082137194534) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 120958225186866) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361882121) (lf 954865386523361338) (lf 44531361882121) (lf 44531361882121)) (node (lf 7010591510958326464662) (lf 9150548925446248644652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882121) (lf 891817742196850748) (lf 66526426882121) (lf 66526426882121)) (node (lf 1056863) (lf 882808886963765308) (lf 1056863) (lf 1056863))) (node (node (lf 14698127515) (lf 864785690750451728) (lf 14698127515) (lf 14698127515)) (node (lf 864795044787617948) (lf 12885491776) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 876647) (lf 122610311200856) (lf 876647) (lf 876647)) (lf 3326245)) (node (node (lf 6510092321) (lf 116558702215196) (lf 6510092321) (lf 6510092321)) (node (lf 57729796874309) (lf 105014769303560) (lf 57729796874309) (lf 57729796874309)) (node (lf 7181262891) (lf 7674692288364302270476) (lf 7181262891) (lf 7181262891)) (lf 3162451))) (node (node (node (lf 40134926016521) (lf 981874339434151964) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062952877763674252) (lf 94562832252972) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 133605361377491) (lf 12819333180) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 115461338054716) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 1597512) (lf 12013756563) (lf 12013756563)) (node (lf 12953526455) (lf 864793387331960884) (lf 12953526455) (lf 12953526455)) (node (lf 121510733373595) (lf 1004413780731969604) (lf 121510733373595) (lf 121510733373595)) (lf 1126035162746568894)) (node (node (lf 85837127663781805736280076) (lf 105557948629008) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106115624304824) (lf 14630469704) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047258181) (lf 828753594659684360) (lf 7047258181) (lf 7047258181)) (lf 3522863)) (node (node (lf 30239724216359) (lf 94569274638376) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175328513094792527882) (lf 122608834625544) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1639370194860933164) (lf 108861583835156) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3277149))) (node (node (node (lf 13624270987) (lf 837764099630121004) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664227982) (lf 102266124582956) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995510293) (lf 778328) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955258445145505848) (lf 114362765934666) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14295408773) (lf 981897979403911246) (lf 14295408773) (lf 14295408773)) (node (lf 103916399648939) (lf 14227767348) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890978005) (lf 945864779774967878) (lf 123709890978005) (lf 123709890978005)) (lf 3211529)) (node (node (lf 8117414157133615939724) (lf 756690504137375772) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 97926681115941660810297348) (lf 1117015860944044104) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 101160975794184) (lf 16040927463) (lf 16040927463)) (lf 3408193)) (node (node (lf 2751782921) (lf 954855485616848936) (lf 2751782921) (lf 2751782921)) (node (lf 131405666967755) (lf 1004396184787566604) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194347) (lf 97867675353126) (lf 16175194347) (lf 16175194347)) (lf 3342697))))))
set_option maxRecDepth 524288 in
private def p27082 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d760e88f5c9e7f0d3479f4f11807e3c4215cc1cd05711d8e0208762a0431814317427d83e207dc2c4827c8e5f1cbc0c94747903a1d1a80fc11102411f463f687d08ed320743b4501d809e06c280dc6050c55406608782f10249405e0e08120a02b071c1b15013809e401c0fa50118ae20e22807c1c9024d40362f185e90ab5402e36f82770361402602b858f074d401e05b80b300490dfe1b3837ea00b0d34333810f0585400e28a86eb0a55400628485349fff379473181511b6d3f9618d8fe488cb0dd42324fe589f23f927fec5690b651cae0dc87ef02ba1e243954ffb82ba093c0ad4fe5837e3f927fcc1370d22110426a4ff78d320c32297c5150a5d3fd626184b914813fce2c285b29fe318042ff855a9fdf0d3408782be8fcf1f9c40dc81d10353fb62c285ae9fd70d9c01c80f10e420dfa232c64708c93fa609d809702f1119607184649fcf3d7c7eb855a9fcb1454375852b1eda0d627f1c3730ba2156a7f0c51d1fc10c3e1a5830e9fc3072429a47518ef61d427efc6f51fbb07040cf817c9fb703642334fd98a3e14842304fd78b1a162436f4fd588e211dc6c64fd386ea03642324fd18d320c3a7e7c37508c93f3603287fd8ffa1c0e3f087029f97043c1624f19839a16140f947579e321d5a319c0ad04dd15ee2bd8633055615140f286fb0fed0c461a583109f930d2c34c83109f8f04f40bf4fc58ba2021411b427f869e09fa122cd9d1b5a09146dd4fc38abe16727e0c27b1f7f1834304855a86f70d9c1bd4fbd80da087a76dc967136a02445494ed59db63b541dd8ece8e97091c3a54edb878e0ebc76d4fbb878e157c1bf4fb98d961a227dbc111095d3ed601a8fae9f6706540cf81209f6301cc10f4faf8ac60e023a5c5630b7a0d9c0368035043e1d2c1c047938fc21e4a7d6c195033e049a38fc7e10e3d1c863ca877b0e412a3e2c78a8e9f5703ac0ae47cf8ad216147c143618692072c1b047b58a321ec43da882d10261c3c3e780c3030e128a7d4c1cb06c53e9e2fd8347015a09b27d2c33b06c53e8e28a86e7085a14b2775c0971dd6013c0124fa186ce158c1be4f9f9f061b7a7cec3710a4614841d34f9b8d0a1b7a7ccc223044a0fba3b0c8250ec114de28e81cb0a6d04a6324855a824b04940cb81289f2f038c23442af868a0aba37fc6ff0f19371601780291b893da61a08f689f2b00bc1be4f9380f60faa7c8c77d1f1f20b43ab4f8d8a2a14b40ad87e50e4b20a43924f8b8222049a7c4c6e70a2a17e41fd8f878c3a3e1678c87b09f071a54349855a9f03263c27a8aa8814b381c0ff8d6c8143028400780a483eb07340fa4a8f839a2a3a7bfc34906c93df62b586870b5d3dee0c680c29ef31a5c28386b89eef17ec30e4f758bf6077c13744138a4602ec2094f7380f60fba7b8c5690b8a17c27b7c515037e3da42968f6d8f0a1fae3f687ea9ed70d141688f69837e0d6a7b3c03d01a600927b2c10f038e0b7c0934f638d2204dc17d4f6186961a847afc5ff0dbd142e28e850b0a690e1e02083869ebb191c0718292830718dc2ad86630cad06060c0819503053d2e2a28f4b0bbd3d6e2b081d89eb315f402683969eaf1cdc37fc8270dfd3d56302862c9ea71a6436f4f51900a1ce27a7c20903ad3d36377878a9e97200441287f09e9300cc12681da9e8f16ec2ed471d838e048a37ac1c1024503be3c886f50e3a03ba7a2c09b02c205ac0d84f43860a06c27a0c37d0bbe3cee3c78805903220123a5cf3b0e953cfe338811905853cf60eb85970bb51e9e3d38f3b904a1e2a79cc6210dbd3cde3388119095d3cd639d880b0e393cce39d86f50e3a03c2383c7a7104a1c1a798c6810dbd3cbe01f83869e5b180c3164f2b8c0a09fa794c69709d53c8603c809a8bc3147429b45dd86e63c8215cc585041a0ae402981f68a77178429d85dc9e4f0474792c11b03613c8e2dd85de9e43174404283ec81ab1a8418640d381aa034c0d844138c1e104a78fc34f04f93c76291860f082d3bae0b0816b012e06c406981cd013a00940b0816b1dd53bfe0e88efe8e8b148c20946fb8df61d123cfc7e10f3d3c6e364861d10563c66416880c8f2f20943d346ef8dde1e5a3b1c36f0ec53c5e412874a9e2b1e643d44f0f8b7a3c3a789c11103611f1637a87c48ff715dc1ca46f38de61fea788c56d1e111e6637987988f871eac40c87c29e1f20042ef4f0d8bbe3c2e3d3882510013c261b783868ec715cc249838884f30d3c13c4741904a1d023a6c76310321d32783c7e90e2b204c38a4f058226045c0124f03821a042c012436386920d8a598c697027e13aa58cc0ad01892a3e02b81f686b30d041ac4a0b81ae0a4a501ca0305b20b2c16b8a0a9407280c58c82cd1431280e16782db14052a366ce824d1c512a160e6827104612a0e5468323062e2a0c54284f315012a367818b31063a2a342798a8e96632ccc2798b309e072a2c780c31d165d3bfe06b863d05253bf60cb819f02fd3bee0e0810f024d3be609d813f07dd3bde0cc81a102fd3bd61d683c70786363a778ce670c2a3992758ceaf0c2a3ac2777ceef1de23bce5b0842d12cd3bc6213841d170d3bbe5d0897708522d8a776c04f1dd7014c0d84ee985c6043c0924ee7807e0e22772c03d020137ee23784791bf53b8e1b3847d06f53546016803700663542770c24f048a367276fc1bf06ad) (q (ReplayFast.packedGroup 6 0x962860c2191c3542fe33486dea17b17f41fc46418c821b7a85dc5fd04d942e6123861aa16f167485ac6f30e6d42ce3c287eb0a5d42c601a8094a15f02b42fd8fbaa15b02b406150ab8fd21fdc38a87e31f1e02b42fd8f770c66080c06250a98b8e08ca789c5211e25429e3d287e8a14b03ec07a8024a147086417e450d8f9a128a0e2c1c50a1a14d2827c1bf209d40ee81d861aa127024484950a1807e0e1284fc1dd0421427607382c90249426e13c827f0c1208da84cc1cb0a69425e39f8794a12b3c1c2975093815a08640618fa721233e3c387508f8a0214d2846c0b107f53ebe7d780c2a1171a8c2775073838e41ca096c12d02b942262f5855aa10f197c08484a2a10b10b48275083821e0b0a823c5f9208d420605783fb0776187283fc0ad20f541f601e809ca0f70d6482980c2a0ef17ec83b507984423c7a83bd05720eb40f430d507385d23dfa391c7d90e4536961268da4a0e304dc34882fc9b4f369c1268e30a0df06640d381209ef73dec0af506d8b0a07d2835c571070541a68298358a0cf07142f05065827e13b2831c5f907f1418602f80c4a0bf163c1d2505d8aca09347a4905b9ea2177a82cc1490d4613b230fc6d30961186630f86bd0c31415e0db90558dd20d62829c7170f0941463758358a09f1bac8258358a09b043c178504b9eda14b2824c10f0245411e05783f8a08b1fdc30e504380f6028a820c69709d940fe1c683faa07b1e1c40b503ba06614ba81cc1c50a6940de1c683d2a06b14b4819c7eb102940c63028f1ea05f183c78f502d8bfa09ba815c56d070540a606290279f5e1872393c7150e4d404e3e28790a01703f409050019f463fe678380c486cb0d241b24fe78dee1cc27e5c5690b5d3f060e38f7e8feb064c3fa4fbb8186186c7d7c719102d3e6630186289f2b02bc0624d639aa635d41238d629f1b36e474f82471c4d3e26302827a9edf038c32382949ed707dc0908f5f801a00640804f45839a3f9a775c03d1dd53d061a7900a9dc700f47a241298ade04a276fc3671e8109f60e6827c96330d347e54831869e3f02417c1b91f1920b60e6901290570d047b7482988423e22413c51d2001209628b8ff8903b00bc7dd48198d2a3d7a319c3470c651f3e0e687ce90270d9c7d7481186ce3e52405c3731f311fee1b487fa8fdb1bac7b5435b86820d6a136c34704d90f8e1b583e28fc306ec58c452d8a2a14b21c8c36907210e5e1b4839685630d14158426f868e09ba1efc36b07bd09ae1a3826a8f6f0d0476f435786820d5a1aac34106a90d4e1a0835286fb0d9c1be478980723b8a1c0c367070111461b6845087270da41c9439586d20e521ccc369073111361b6844c88ab0db422a444f86da113a1fcc51b07f11e1e3c487868edf1e243b7475f8f121d7a3a4c7890e911c663c4871883271fb40c947298fda1ca23bdc7ed0f6d1c5e3f6871680171dec005473f8ef61cfa386c77b0e191c163bd87048def1f8437b470b8fc21c2a3e3c7e10f8d1fde40988108f4b204c3d2475b90261d6a3aac8130ea91d9e40e87668f9b20743e647a3903a1e8a3edc8290fb51f2641487c88ee720a43b9476590521d923f9c82d0fe51be641686f88fb320b43ec47cb905a1f2a3d8c82d0f611dc641687708fbf202c3ef47d790161f5a3bcc80b0ef11ef640c87bc8f5720643d5470990321c223eac8270fa91eee41387ba8fe320943f846ed904a1bb23dfc8250f7d1b2641886c88feb20bc36447f390561b222a2c7f30a891fc63f885448e671fdc2a247318fea15120c9c73303251cb639881928df31cb40c9400b8df2002a37bc6f700151bc6378800a8ddb1bb400550258082123c1c442fb86860bea17ec34305f9135628b84d48943146425044a38a32128a1fdc51b07f50f761b583dc87c30dac1f043db86d60f6a229c36d08a514ae28a852a8a5314542944dfb88fa37ea808c36f2021400e0df90029fef0d2c7fb4f298a3e3ca21b2c1cb06c93b9e1b78ee69f6f14847db4fe3839e3f8a7e8c34b1fa13f6e1ba8fda9f4706f47d14f698dd63da27d8c5bf1f613e4e1b98f929f2f191c7cb4f7386e63dca7a4c5651e91142e0e2850a9ec70d0c7b14f5986d23d621c3c36f070d3cbe1b78f2e9e570d3c79540d586960352598c507166109ee1a7827a85030d3c14044178a46105a118c1cf046108d60e782348467073c119502386e63b9a273c51f09cd0e161b7838487130dbc1c4438386de0e0a1f8c37307e10fae1b983ea87d30dcc1f44a0b83a2282a208c5230821103e291840e882b148c20a42c1869a0b02162c34d05890b1e1a682c688c30dd4230431386960c4a186c34b06190c2e1a5830a83ef07340fb41f3839a07ca0fcc1cd03f108de0e78236950b01f4542428f83a20a3a149c1d1052511a61ba846888c70dd423141f1839a07c21d2c371074912ce29084b28963148425844af8a4212ba15fc34d057d0b0e1a682c285230744148429583a20a5211cc1cf04710e9e1b883a687470dc41d1439f86e20e7a1d0c37107410fb61b983ec87df0dcc1f7446786ea119a255c521095512b629084ac86bf0d241af435d86920d7229ac51d0a6913be28f84ee89d7147c27544e98a3e13a2276c51f09d93be61b98ef88a671474299500986e24022802c2e720093f661ba8fd89f8b073c7e24fa583863e9279bc5211e6d) (ReplayFast.packedGroup 6 0xa168e382850ac2159c6784285a38e0a1461d4793a2d61d5c3194285a2ea0a122a2c037040a454a142c28517c246d45ea87930a8a0ebc5df8c3303521b5c2588d4115f212646288d34977f0ebc025803b0412454a2a2c03b17c246d46848209078e15123c9d1b517ea2f6c5ea879306960d341a783ad18b207ec5e481f103e6005c2a88239177e0bd45704bd5a36a335c6788bd5041200b41dd8c0b8096454a5f0cc0b17c2325414c86b31975314631d80d909163f3a5f0c79305322f2401d91b50d661ac46698cbf199e0eb4664847906fe47245e84bc997921acc6694bc984122f0a3c9cc0b236a2f84653879304122f223c9cc5100761e4c0eb4c5184764654628823d0d6632423c9c3ad0ade1cf439b87930de60dfc8be846b0cea195c31d86b1193e11cc6524c9ba1c6076262cc03b075a15162a281d8850b0a1462c4c6b8096019262ccc5918170d2c1a6834f05220a3c2a9801903f12f861a5834d17c12fe611c825a97c3464464d4285850a321a143c07904710a166058bd517f20a141438be08ff71bcc2cd4287807646d43fd81fb050e2f6c37783ad16231e2c1be47fba3a200ec8da8bdb177e0eb4120873383ae151639e879306f90a1e8da834d069e07c40f98043002e15445ed8be107da0eb41f987fa850b00ec1b38c6b07aa16ec5888287050a1cc439985450f261cfc4028f3d06f931ae8da857717b52c46368834b0db60d341a7823b19ea15442e981f9002e08c2143c03b236a076c39e879306fa0eb4635428586960d341438285162133d61a5834f047609041198c4c981708246054c1b8dde1e2c4084c0b981646d46354c0b8776012c01691cd19ea46ec1a583491eb6075c14d82990476306c65d833f049a05cc60551c9805a0eec02591c8a3a7012c8dd51d186960d3c8e7c5d1010a08e28e6c03b078e012c8e5c81123931e543828064a38f15cc8de51c5a376075a8e1c70300c946fe0d4819b069a0d3c8df8f18a38315441f651bf841a049a8dec1a903360e1c09050b78ac242dc7ad51bb9eae01928dccf5703ad46de28d80b10325460e064829b23051f1e3e3873ca36b0d341a791b38b1e015c0fc51b18aa2005c0fc4f738b8a3dca8d7cf511e4546b62b68386a357005c04e51a9a1ce05728d3c56d204946961fe85dca34715dc1c851a189ae3dca8cfc0730b7e0f828cec573091a3b9a8cdc56d1dcd46660018005043e1d34146519786960d3c8c2519586960d3c854519382e60cfa8c8c63d0521463e0368094a31b0bbc093518b8c7646262b58656a30f05d4772518580f208c28c1c0f11e6a3d6a8c0c3bb0aee012c1cb5177806e45da8bfc6d70d1145f61d685771f8545ee2c183a4a2f318d40688450a2ef3ccc0ec517581ce45b28b9c9ff05a22bba8b8c1a90336049a8b7c63b1fb545b60d4819b024145ae2fd861aa2d310c42f051678dd241ee0dd907aa2cb425c0eb5163839e073413d51618b5618aa320c6450c8143f6012900721f9457e01b81d4a2bb15cc797515b8c9a19547df51599e3e09fc11281eb0ab5455e32d84bf0cf142f605890bca2ab1b4c315515380ca3d5c0ec5151809200bc03286ff06f5453e0a486a309d5414e829835aa29b0ccc7e4514b886e17828a4c6eb229143960de842321c945260de84290a5d451e32f810905610bae1758f7ea28b35941048e54a2873c142584f6780f2073c7b35141849a36e289fc24d1b55366e0aa81571b3544f674c824d1b6944ee08c84b2a273196c33e513781c203740d8513582fe3f1c09d8236a267003400b80a2a2630d2c09e81b0a1e708d430390f2a25f183c05d8414a25b36b411f8e1aa2570c64838c21920e144a617e912906b1414610c83190d2204dc82882fd22531dcc3bf50d180f2171c11a4755866a43423a9c1bf20a1094610c831904a21d4c3aa8f8f0f0609b435e8358a24f2e942138b64a24b04f47e8495d85962572891c4930cad448631e8656a23f06ec7d386e91f1e1df41ad5103826213dc7d550d58d22440a2dbc7f321a916d62da85470b6d3dee0da87170e523dea88ecf070185202e307812d017609fc40581e903d60e9420b50e18dce06f4870511b81ee03fc012472d8e5a030a88cc457095d44468888143051d445e02481e4a213183c884511584f2069c16351119eba4444148511381fa05f2888c64509d5443e1418f628edf0a0c17d42af82120aba1a1c11909610abe28c83430cbe0a0c157876f0d914436803827ea2170a0c71a5109817609fa881c2191f4e440c17e50d788263f1409647b38bf21c3c38b87b1102a435a286c50d0f65441e0d08744a20b1ca43ba51038ee61d62880c03d1e4143fe01e809aa1fb088c78f50fb834213b287cc1df059a3802817c221025b02ec81740e981d204b287bc6f30f1943d601f9010a1e717443a250f18bda18b2877cf03024d43b62a485570cad43ae0e0817e8fb71f6c3f250e986b2057c873c7290f09439605780c2a1c7425c1bf50e18bf202bc7dd50df84963a3286ec5ed1ea9436e09c813b0049436608884b0a1af0fec1db861c8e5b1c5439650d5901a186a869c59700be40a2868c13d1f91433e07e8122a19b0e2c1fd50b98bf602b43dc87b10e321d7c40690b8a19717ec05687e30fd23e3c38a87f721733e9c85c80c2a1931b2c35c50c78bbe20263868808a18b1ec41fc50c38442))) (q (q (ReplayFast.packedGroup 6 0x34460b990fe988715e42bb8d11188615d468c4d1d84120762078c03701e114460ba85109a331484291839e9a23148429190090aee31b2685c02d2375341e03c809e99f305cc0504c9b8076326a66fc0790469301660286b1190930163848043180a33e466f851f1ee631c267ccc8f18f533be0b98ee499bf133c66f4ce7840230f266fc51f16bd334638287a0998311cc8ea4cb18092454a647c48b23d52f1e1048bc6989f15c479749b98a3e148c03d83f088671b6428e85230c5610ca417c0430db21474290851f0a462de44dc8b6716e62dd43718131105e10643149214981b0edc1d68cea97ff2ffc9038c0c98730a4c1894c31a40231ea553cd1d099e34ea224c4831fb1111e87b8fc2871f00740804043808632246478c4f071e30e42248447241234ea224c5210a4615e42bb8c30888f11249038c570ac2147c29184470b720fa2224d20718ae00cc39a8c9917f5111e1b68f170fe23ef431a82f3176a32aa1c7cc4f0b7a01b40219207191e315c0198c890ac2022412e851f0a4648241f583e918f6005c2a88f9d18da15dc1b685210a3e148c5548aa3154e11241c784471fcd313e0219207189d315e126823f18ad323e8f4804380861ac40198c890ac231c4647824d235e32645e3439587ea0e52408c3c7102132662b08f4e989715840eb4c319a1640246254c2d8b8e08da5f9c1bf0dd60d6c7b69002939f272427a8ba29397108c05781bd212a031221fc20918d5033602090108087322406689cb0ec630c421f8cef006a32242af8fd91a6601bc1b585210a3e148c4e78b8b171a2e041c0844708920f5c3c586ed0fe2010c1c78bf2939f3f64699846f1a7d10fe61886cf1932157c21f8c2d139d311628e851f09ee3112616cfd908f234ba4e7cfd90112273c6168d3a887f11cc21f4c999fb20224367851d033a069428f8ce7099e10fc5cd84f9138605fc359833d19f209345544c319fb202246888d1919be11cc6188d1d185b14740ce81a50a3e2e345c784f5185a26fa618cfd91a22346466f84730d9e147428f85d5049a2e345c78aa509ea47dc4df4c2d8d6605fa4e5cfd9011206740d2851f1862308c0bd8c29099e32644e5846d185932666118c311fb230a426786cf087e147428f8c4589f22e6a066c0cd182d30fe2678cf4939f00d41c0878f100a273a5f9c5751f3a341a5dac63d139b035c14a40cd8916124c235851d0a421b5428f80cd139a2ed46758ce719be33bc26785bb172a2e6c64f84bd0f5a2e7c3e2868905ce33d477f8c98976b0d9c7da878f100a32242ae8c71139f093479149cd9912147429086d50a3e34746a68d471a7633e4267855f006a2e545cd8381097a1e2c5cf87bf0d120b9c67a872f9dfe32aa066cc890d6611ac249848b187e0224290819d034a147c0bf80cd19d6339c66f8cef197a133c0ab89cd0ca2273a066c0330ac20e0401985610f161e543cb87bf0e1a1cfc78681d7040e0804104872f00de02545da8cd1198e133c066472f998a0a6439740cd99ea0334397cc4519623274067c2b31dfd033667a806f07ba02541f080930a8606d40578453019a033c3978bb582ae2fca397c513176a0a8c3b2872e987f00cc2b085210a4609243598cbd19a233346638cc5099e0e043c587410f2e1efc64f8cf50a7e150c6498453089a3bfc0048499054a330480491dd187d485e2b38f0ca37f18f48df52158a3a14845ba842116ed0e56026857d07291f9e3f3867ea4270b8c0935211835606743b18120a41f2c0c4cc84f5160140962398b8c93a315c481249cf8a3a147c4e784bd13a1483624491eaa4170e0484b8f0ca413148428f852307d60fa400e855708d1481e28f8523010a17441f852058c7a0a52901c0e70e114806290851f1f2d47fe17f833ea3fb00ec8b28380a17702c485d51fb8356067409351f989921f543c647098356067409047018e121c028fbc33d0d7147d637485f9037610948f9d04506b547c6373842d1f4640ce819861ca08b41143c151ef88d611bc8f58c0ea3db0a6c60351eb8a42147c8f54fd98c763f628f5c0d908c53e5e1ba8f96a3d3147c29191e78b8a0fa28f2c53906fd478e0e382ed1efd417e02b905ea3c30b8c16251dfa1ee166a0f1c04d03c5477610081e4993f01bc64f51db8a86114a8ebc583074510fe21f84f123ad476634b84e6a3af139c8eac4cf171947462e385f09ee308ec7b851cd8ba20fba8e4c33d04c5471e0378092a37f0bfc14a43df80de16ec1ef51b58b7a091c7de51b1856607da88bc579222d46662bb83bb0b3945d61598292a277044425650e98ce244ea79ec5490a8e0ff41d18f33802e0fb2786c03b03b5350603785bb1e1a0f7a684c0d105320a3468481da9a6b00740514d21803a027a684c7610e6934060db90e899f703247994cf581a218d4229467d8dca19f4678c35b19af1e1c4114cd38dca0d6a667c017013d3326008801d013932ee65d828488a30dfc8098450997f0a140ff8bc2997707f462e4ca7850a07741074ca5849a075a64fc4cf07c1176e7a885da876715dc30a83b30b3532563fe859a99230bd48cc4c59812a20247914c3b9e2a0f7a3a7c74f0e16463a619cf5722bd2fd631d8fce97c32f8468083cb19f52f861da83b91a410a1661d91bf05092f561a6834f1e32083462e4bc98e0a31aa5dfc34b069a0d3c11991b10461) (ReplayFast.packedGroup 6 0xc94881528b83be451a911c58724454a262bf85b0a50f180430186d324ca044493984b11fe2006c1d1528581ae461a931c1c90c02180c36990d90a6a492e9259262a50706dc19283569db306f4211852e93130b6476c49879312261c18d8a5a9e8b1b6c36686d90da63fc47a281cf03a24a0a4c4c325062e262208ac2c3058204540fa5283a5060b1a22cc459095d3eae097831f1f554a0e0cf8312a503100c258527f8b96337a93ec57f0b5949ee2e085f0977b182c5de42eb83960baa935d26b15322a8425c8a96a4f307a402c5277a4e6156a93ac4af0956045c1d1527386ea0dc4255527183a20dd4323855aa4df0b644ea526da4da2b0c25d8abea4db131c25f8abca4d749ac25f84b7157549ae55a84c5157d143620f80af0a1949a62c9859913d5499e31d8656a4cb11647db52638da60e7c1d18fb7203e00646a6848502ca0402930c2ef0d1124960dc8924a49b12c492684aaa4bf01f411a525d89de067c259525b81621436084838d0cbe143292cca931556106c55152578a0e419292ac6e30a5d494e08c82c6a417482c84d472b8e5614b2928c42d08422512927c6e31495143628683faa49b044c233524b801a0e8a924c3232405412e375904b0f6d491e373852ea48b14042764ed58ed20ac26c6ced51b19486e90d81b0a00700ec1c04ed9864a400a768ced9075e3b42921c1490282119a920c119058948fe01d81d88e6700ec39941e38afa078a91ec1c101410c0606f8300a47744dc23352398832178291bc485230d48d61d180b704f12556000837c929f2554167894ea467014c0fb523180f6027a917c6e323d148b60a48312a457015c0fa520b8166482a914c3571b2b335c33f4d8d9b2a3bd46c6521b8342486c13c430186020a52908c6d30d1129e69088a7905962a42913c2e905da16d23cfc7430f3e3d62912c03d0241480e0df9202a447100c02b83a2a4431da48a3521f886e48760e485e0a42b278490a89dca14f429c29747a58cfe1e9440f521b860a020484d5219860a08da90ac38d13c9484616782d914dd3b766a08edca41b06fc8f4520b80f209e2904c38d0945400e8018f6d0f6d480e37590b30f6d47de3078438a3df05dc05051e9898e1f9e3f3852ea3c3079c89351df87fe17728eec65d0cfd2ace2118ab2a3b7206c40751d581b60a4a8ddd1df06f93b7e2dd8edea373005c11a51b784e608ca8d7c13901c93bae0e68eea80c300b40304c078856301a684c6351a1143f68b190fca2b33efc8ac47b3883a1eca76fc5631dbd32d60dd8cb48a5313cc2945183806e460a3c9c5fb0f25151614f8544a2fb450474f50e1884a438283bc6e920ed41fe0dd907e9e9f15fc7a74c9f81be327a588c1bd162120be2b3882e82bf13d40af4d1d8ac23472652c03319493d4e1a58f52a2f3158c7915173868e46da8b7c1bb215942160de90849eeb0d1c7ba50f78ace43da65cc1151971454e1939056993300b464c51178406445a893c10f23c120760e48f8a86cf0d9c40e47b78dd61eda868c25521a14476245916e9663147c59850f780760df284ac013002a3fc2408c55f102142061e2847d06fd404684d8230a013034c08043438ce20d0a7f3c57f0b021b7a7e1c07900ea3c7a7dec01d002205c404e4fb5827e13aa767c1c12015363e02a83a0876b363c1e083b51d9d363e6c783a91b193e760cf819702f53d3e2e085690ab53c362c383a29a9b1b6c3698521022e12c46a3c051036134fe69f8975083e2e1a69fc429083625ba699cd330852109c4bb4d3392ea10ac5d04cb983da0b1265bce871ade02fc6da4cb586a63e44319406183fe46e40304cb39fae3bb40fb4c9f834a068c647c6410529114625e845093370c5c18d899a98d30a0c1514c0d8ba2021428383ee980f17e405787850f061c5c3bd87f7210203125e3c62f042218040fc4bbd8c0e156a5bbc6cd0e892c46056842d223a3e8a415c6eb105526e605784250bf20fea417c03b24151fc603c82368fb717e48f8415f8262057a294c4b5104a1f6c294415d837205720afc1b902bd11463719138887f1fbc3c38f688867148428f84f517290ece29089c08567484461e8369188616446068c690abe480c0218709180a323c15983b31822351c6978ca3007618d421987f1162110ce2dc85bb137234521d9c2b30b22480c3848c8f008631a42af8c3d181a0ecc6038c0f23de18d40688499007611421d9c2b30b22480c3848c8f187a30346028c69187a30342c887090abe00ec5bb878b0f2a1e343df87050de610cc1d9843f17da2f3424c9178876719d43848479076612e40ba882e96ef147428f837f08d614441d94433978e45f21d9c46f08f234ca159cc3d0b2231a49018709181a30146478bbd1dfe0acc36a85910d12157c6068b771a8e32dc01d8207086634941d98fa0886716442194b778b2210cc36c851d0a4216443148b770cee2de45bf91270932347a5bbc6d90b2218a42908cb5197232cc24c861516ed3126064829b1fd5311e51b84bd147111a6290851f0c7611a21d9c78d0de60eca5decbbd18912b768b98adc9883133c8ed8c9e977b30f41db8bbd18821484384920d188e12645ae4bbd987a0edc621855f00761c245de8c8f188d2ef624c846f06fe1e2c377839700962ef2636c00106fd30f6290852318da402461e4d3b81ae040268cc00d0711)) (q (ReplayFast.packedGroup 6 0x39ba973d2e7079e0f0c6b45349873e4a0c9a3c58b0dbd4d167f385aca6873ecc0bd5341a0be09fc3079282a66703ec07a834f200e06c409d90a4952b2a1c5508a9f13ba25049998a94a67f0734140533d83764c2a99dc1bb06b14cbe2c985fb265e455a99cc1bb0dd2301c1ac52d98bf609bc3ab8f358dc24b62780d0530185076601b81d901db3cd40764aef8c761182572caef15ca299418b8a8095cb0c8c18c8ae495df2a2c7808aeea66f164c33f5069a0d2031a99ac55325454cce2ca91f4a66310948b3532fa3b618726cacd9506b54cb67388e9108ee3792995c04107090fa62e683e8a6530ce480a53278d9a18aa96dc6e1084e4b6a778cef11cb942ce37281bf1ed2131c85951298b4a167c7c1426d821e0b1a0c2c31904321ba42fd818504da06240c69128830b1d647c787730efa0bf40c29054a64b42ec85e877b0eb94c8e2d085a71f050ace1598c88a0eb1ba483a8354a64316ac317531d82a6055c6ed52ef86e24c72840c02b210141460df905088b319a422c4b578dc22d5a922c697248942362fe908ca36f172c8db4d1d805a3472652c5651949495e34b9256a4cb19a493252418ce24902915c58f2455449619a9124a1a710ac8694ee19caa391c1d68e4896f33b849778b7f096a2de2974c2d116454a7e94f92e8a63f100c78652f18c424bc298ec5870ab54c6e4e78b9e9b87367c6e15319a6222a3411f8dbaa5df3b8426192ee9dc32dbc5b884bd16d5368612682411b411d1e10587470f01367e7708d9ea62f17241f44d9f849a09046cf53158afe1842987c5690be138c69878a309b4f369c71853138b1207ca30bc61725ad40d637390350c353fae7f592d69c1f383c6b24da584823692988c24115194c3e5178421144d38c6718823f1ba1185e81e8616a61b28444ee832712fd4c2e7f59054a613285c50482d314914c1e0df81b912f9485e72a8e47078e3592871c9db240627a27f5d03d25a1360690b85670076438a6aec2051ab9358606584771fd5018e01680631eae076a6afd3071abe081c0fe8d609abf357c6c05307840a383e10481ff1c1d3b5e2b085650ace3b5a982c58903e9357e1008d5ea60715e4980c201216d4bfe71182411d314bee70592fb1ae5382e10481ff1c154bf61038d729a6b004469a52fb841208046ae52f99ade07fc70452f79cf239bc1d78d6e876b4bdc1da50c7a18e4bde97b83cb077a35a297bcd6d078a39aa863d0c71d0d4bd674682411c3d4bce73c8d6f07763a5a978c57f0ad216c2977c4b916e9389e713823d1cc94bb69768d6d1d160f1c73552eda5da0efc1e68d68a5db35cc1e08e7280c3012403052eb9ade082474b4e1591f2109c47e4d919b2207fc70a52e9944a288425e8a1ea53f4a7c25f84c714812e962cc85971749369e1208da6a18f35bc1e08e6e9c27012c0248e12a0b7012c0248e04929f093482d46478c8e253a049c5bd048e01b48638092a5c709346d952e1a5c64b8277acd8d1dea4b9e6b983c51ce53bd61e78ef51ad14b9671382411d3d38761208e1ca5c7092c11e8e288487090c7708e28a5c3386c1208e66a08b1ba48229056a5bf1f8c7c790ba9c5713d45c64dc39b8608fc71552dda26e118a051c013003e028a96dd2470b2640ca96cc5930c39057609884f502b94b5e374835aa5ab39bc969c5670e654b46374861aa59f3a547378e8119823a3a3adc32706a509ae158875b04d540ee373903aa59b06fc375852f1eda1d4a965c72902b1185e3748616a5931ba430b92b7a07a4152882c1c90da64ada7b1c31f1ec6441488152c7867a3de293bd26524ed4b160cf81a7010e3c0a961c5c907fe0fa2853c6db0db2172c11c90a700fa06c2832c1cf04b1079602681e49247065c29a476b864a0c5c49145038a0641923adc75b0ed53afe6c18ebea273335c89c52c1837e14ba80ec5ef0ab53b0636d86d91d8240740fc47e78dc6196c25e87e692cb107c5a4495d821e403a4a7c0e308cd25364a6894f12c925364ae82d905a625324aec95d160d4afe69f8966a57b043c76052bb8cba0b4c90651e9837a47a2906c6e5241947a6371842923d14ae68d583a2a56f436420185e0a56b06dc1929228a5673dbc5da8494a563004c00f809ca35700348d552af99920a5292ec6cd0da64972956c5a70bd618c2595c31f1655429e0408ed087a7429c1e952ab85062c9a59ac6e506ad2bce27a8b4e936718f4149499d933a2bcc59a831f13652d5e37186e516ad48a637292289d83014c94d4d839d820f0c1e78d829d833b041e28d889d7f3b2c75f83c71b0d3b462e58238876b0ed47688d90a55313d427c8b6ca54f15ac93e52838b0e0e7a3b2c7650efd450e9399142a1cf073c12e48ef91de439c94184bd11c923be4778920a507131c8734b2185b22c82477c917097623ba873c913097e23aa574c589042126a60db83252506439c0ac499d9352267418d8ae893530c9418b89a8a5371b6c36686d925354a962e483eca52701dc03a81b0a4371b6c36c827304ea486a7a1c6db0db24a4c92f8f42883724d420d892ea54701441d152a18b9608d294fca490976291294ec0810361492e36990d90a6a161c925529b9fae07e294cc1a106254a5e0e781d111a648b445b529582060b1a949c5cb0465426e00b80b721354a462809098a51f142484c5115839e07340e89114a51b) (ReplayFast.packedGroup 6 0xe42099c419275a33ec099863b0c6e0e6c1d48b77095d0ea631d8513275e33ca1cdc1330c7633ec289841919e6101c9d8413382660ea49d6851516c104ce20c8cfb27560efc1cd93ad0266144c28a83b1121212346a543bf86ea0dcc1b8925c87632ef49da83b10d36156c1f28745035a102436f43a98ae60efa1cdd3ab19f64eb4099851508320ea488390fb06ea18ec22b84a5073624245b7840b09c21d12205c60725de182c1dfc56b077d0ea667d93ad026614541d481a10816138436584eb08ae2e3a1d4c6970a2633ec7da841907520f941b993ad026614548af855b0ae638545c7515fa75a04cc28a80130a9e24247848e149f6b18ec275819f03464e6c9b54e1599f64eb4289851508ae13ac0cf81a327364dac70a856b077e2d8270accfb08320ea41f28373275a14542ad8d4ba72223a267dd3ad273933de34d855b07ca13b266bd15f006e33ea099c419243a04ca5bdc6390c763ed2099c133273910be176835e881b11f46654133881a4e9c09981992471103609981990832178409981ad0a2610349b5851508321384204840f06e623e421783b08cf7335c33d44098d96129420444e1835a069c28984190dbe13841b8839b0a2a106447c869b0ade15ac3148d3316c1138625984e1081d103609981a70da61034258460b8ae60e24009855a8753182c1cd841482670ea467b86d302661ef631d8fb682671b4c939860708d6493420381330ae60e2400992ee8267180c28b8d4b177a15bc2b587bd077e04cc70a8b7a99ef0ea428984190e8a1054679839b19ed0efe1df939299ef11ac68d8cf70baa145c20c8f2d2751352e28b85150832487448c4d1b8ae60e0a67bc3730f7a15bc2e2934c8f7b11ac67b8d4508fa11bc61b8fdb1a711eee1b9856f0f750ea620c83a90e8a10bc3de4cf3a6d618ec68d47bd883210541cd874507ca0dcc28985150f7a33cc2ad93b71a3718dc0d484ae99e714549dc88f916fb07248b447bd86e618ec26b855b0a6623e2217c515083215cc2b7856b0c5210bc3de8ce919e60f2430a921d16f91ef62b9856f085e15ac28a8419077e1ef45b086150a66350c26b846f1a6d10be67b8d4508de11e469c84d71a950ea628a84192766346c2b9842f09ae101c29983a916c1385630a8cf29a3710649d9863b0da649cc303860b1c2a156a217c5730ad64eec0998cdd19d233cc1e48615085d04ce1df93bd07b6346c30a8132a77b1e5c3c590f6a77715bc64653b38da64ec4257840716ed385620c93b30c06145470a53b991fa236c2158840a76f1a6c36f87450cd20f942ad53b58aa615541cd83b0a767140429943b1977a103c20a83e5034e1abc2ad43a9876233a41d48d0287630ec41de8cd896ef067c0d38b7709dd10260d0840909dd4ec625684ab034e1b4c20a53af8a2e145428c8bb10da63eda9a6d34d0ab54eb620c921ca757106490e93a6a7532d7c4b9842b17394e9e28a851717354e960d084eea7471a5c27750fb881e104436690faa20f139c27486cd220d422e0a4908aa4bb4974207469b8d361a7c2ad53a18c061d121eec25707b94e7e0208388a73b146428a8b96a7371b4c20384b29c2b385447453998b0219a42ad5397807e01ec04e437d8a36145c1be5387a71a054c3d687df09f51eee2e2855a87c7146c28b80730b7e0f8a3d4c5510be110be28d851507b610bc3dd87a88f7b146c9c343dd807a1ef21bec79b0dde1eac3c583dd00060df29c6c51b0a2e4e329cac4851fb50efe1df83bd1a854e4e67983c919d14e469c88ce907962f5a9c8c3c1077a2fba9c7c4c900961f4c377839287b7146c28b85bb07b5468e28d851923454e3603783dca717145c28c80cb089d4e263328fb6a70f2d8c7cc8b58a087012c1c947bd82e6410a099c51b0a2a1ef2038cf1700e2087c09986ec88c7136c23384630cd243629c2c5bb07c1412e0df904aa57f4afc5b0842316b14e0e324864f17794e061a686670dbd4df632c86d30562077413f50898bca4222990c60526414d2e374934aa39b02148e64f6b80ae3daa9b4c5a50b3e156a690c0111a413e6e009801f013d3bb677681f88397072c9b4901a9ed7163c1d146af8cda12c20e5c3490a3a18141b28fa926ee42640e5937d0a123e9435786df1fce3e6c9c09383041a0ae415d8f6aa70718147959373a6e609ea9c0d07326ff15442a485b2a6fb0cbc7d4537b8c820a429bcc3ab1ad54dde19c8fa884a7094c050463f8c8618fc36f53758cd21b7c32184b2816702cc78f5373816608da3ded0f70f7a10ba9b8cb5b17020e345c552a3a3ae160c95180571e554dbe2c281f69ec70a0c7b1536d85da27223dec7bd0f1d4dae31c86370dbd4da67d481cb0d6e14d29b3c20d1fe544e60dd86e522720d6a9b2c699062541860dd841f20c140b6058902ca6c717f40ef8632a6c315a42d6535f8cc619842ad501d8bce40729aec64920194d6e2fc84250c35414e0dd90528247043c0e4900505ce2ed40915359837602bc37485f9084a40a29abc2e716314d5628485328e0f471c38383dea0a7414c06253538cce47829a7c4310c0618ba7bbc4190c5d33c6373934e88a31b8c16c8cf108a13dd62ca86e1015a3ddc3ab8f74a6a31b0c30e534f837a10b4297534d803e0fba157c665096101a616582ae80cf01a40008066a69717ec05690d2a5cf4b9c6b78e97078e)))) (q (q (q (ReplayFast.packedGroup 6 0x4c460df930aa5170a6c0ac5273839e44b291fc5d521cd48962f692b121cd48260e881cf06663fda8fec33923e7073c9e44df783a2073c1978ff6829305246fb51e98dca414a8a4cb8108422e423e5c38d0f621f2c1fd86c3241123ee47d9148a3970cec35c5139926e24cc25e8934a1f7173c66f50af82ea422e03d907c9feb188c9b54c479fea311a7ffc5790ac208042ce40ef807203ba7fcc42d128503be077837e9f571bac8294f07a0fa407a76cd22501391a8600a869d0d424da2769d0e724e533ce6798ffe9b7f36fc76281531bdd37de0e881cf0d460c4a6fac1b7036a20f26e6d2b120c9357637491f2980f301c96b4c0b85da070a490c1bd123710b4857443f8dd610fa220c44118f5245e27c8faa922702bc2118ff91db1242e04882191b3907f60fe8d5c920b1f84848863291f73c1c3f048ef85b244e2472c02f2395237e0488dcc910f10b430d42d58b320b548f4486385923dfa21fc43f25811566301862a86df1b84997435d9c32090472b4023837a4cfa00ac35d27c223943288c0b11be3f84485855910c6008c00a8887123613dc1b748e591ca23ea475c2cd2515239647783758392209a1b7c10111be0dbc1ba88e19bf637dc2388ed28ab3156446f903911ca237c81c88eb11be40e42ac88e091f7237c47d890512250cde2fc83369227244c25c8fe11241244e7f0890a8ab3237c1b783750ab123ee46f88fb1fc2244a487c46d1be90a3631a828c920b12d425e890e91f72414261891691ef0bbc09248f58dd2187246fc8fb11ee237c25b850911e923ae9ef84b511d5238648584bb11c123de9f088f691cb24149ef88e49a0346a499d48fba7c223ec605c8f70976237a3bfc7250efe0d4a455c2051935226e0488d0090eb388c11f8db490e3069436f474d8ace48fa160c66705810a3606882f5051a1d347d844558a32145c22a45db8ace47f22acc0fd0929153601685458aca176c0eb43738d6a12521b8c66721f50d766b7836f06e24bdc2a681fb1cde00bc73c804b06ea159c4388e510a8a378c43a90e911ca0dcc74083751d1e1564011889b052e38f414a82f306ba133c2208e950922238243ac8ab10ea0b2c60548719ade0dbc1b892f70a9a0dcc74083751d1e226c4388e3d0532398417188ab05060d7426786b51d2921c62ac802305c60a4a2a6c54d10e207fc10482051c123a5c72886871fe5239e2b381d6919b3d341bf457d821e0b9c80741e58afa079245cc5d52621227e04d93188e4f0aec0fb435d86e60dd445c908b11cd057e393815e8387070c19d835c90eb21d4466488786e60dd48ec4875913e41cc43a932903a6221a96dc4c725b54f8e3338688a7c30dc41ba913aa7bf0dd426084c5096e24849c4891297f302ec5fc53dd8c06103a9edd0e5212242ea78ec0bb1e394f662a385530b3e371a321c64308c14f5e850932b02f54f561739048a4df276c93789eca263070489853d38d2e194423353d19a66286a9e7c63f08cd4f3698c886487a71b9c2c984c707a51cae0dc84f50e552b062e7830704712ace2e085c30dbd1cde2b387369297252c5598ac088b7038c79b411388b6044c9e053c58c76119a8b2c0b527891fee324864f0ab51cde01d91648a7f1cdc29f87faa2cb45941bf4a45898612d452253c78b8e4f1a8ddc55f0af246ea9e5c26300f2096a9e4c5ed04b54f1e616823300fa09fa9e2c3e70e89326e2b38c9aa787199434453c18cca12ba92ac1b909ea14b2929c585048909562e382550fe12b5e16a8ad6a36b06f492a4245821e48ca121c31504860912408c24b049236ea3a7c67124a5111e1e384471021112e3a791b486db012c1b686ef0dda112c8c053af89064eba9dfc5cd09ba0fba9ddc3fd1ed54ee62d2935ea76f473409683eaa76b01fc20083eaa767334463551c18aa6152c2d643e989ba0fa2247c48f26553cf679e83fd1e12003400791c107454ec62b98f08a75f18ec26b8466a757079c13f53578cce4d5a9d4c4f9105541a60dd8327012241a299bc65b097e4cda9cdc2e906bd415e18d90569b07360c6c6539380de055c04a5193a2da0d2c1a4825723254e4626b911ca6a31a1c10750bf8aa6152c2d94ea185063a823e4c521217d0d8e19c8362866f1094985418983860cda063ce191c660bd472240c181820624063452b8dc21e043c1881b0fee4d4433f44818a5612043e487e4a66302bc998529d86720d7a91dc0bb0c7e48ea118c23100fa4a729a6c2dd1ed107f60fe81ff1ac935766ae8e00a06717ec3738cf1085a40ca99fc6e719e210b48655093836a424a105c59504154c762e283ee8b53168c2d4855aa4e7073c92ed3191109496e06c84aea47315442a485aea33315542a785aea2bf073c99f5107868648ac9205103869e181436f50fb8b560b943444e2d8ada160c2d94dc79fe218aa6d0cda11c5a08fc6e34fb58aca176c6524f6d8af2166a70ac5fd24b5352e16881df1c0133ee2de85de99e74c746cb81551b592dde290852308112da603c8d108e67159c1e28732904b15841048c99216a466238ec2e90e391eee0e481208e4733c47b692d68ca713dc88187231049192e33284aa8c17194c325855a89c30d3c30686de88173fc431744098b060e7a099d3ad0a2a04cc28d8d3f16d10cde19b8362877f044480b43b1827e07040bd43a98d361eec276439b8dde) (ReplayFast.packedGroup 6 0x247600a8eea8f9f00543e7491b802a3e7a094c0150251060e00a8182922b00547c14911802a3c0a476c0151e09009600a80248ab700542ad48e98b26455a059c5dd276e4c5c0594883911e131c44148e3922223b447484bd11c5244648884c709762452488c91f097e2442438c1a310e1245e0dc891691eb17ec47a42d58cba0b52483c6e1266d1c8e0df8722920734fc95f48e783764d2a46bc0af20c1235605b92788b13486c2c445d983921762462c03b11cd230e37592c0916b18149d548b383764b5a453c51d220522963039164914704cc6124897826631da44ac13319c122460998be6910f04cc694487b8266349a434c1331a55214e0998d22909b005413282ab200d1766882924a8b13172c7a142f985b24ad217bc5891d810b060db928c855316ac9304267853638fa128c5630bb1028e15581cf04a2231486080a3039e4f2444240a381463e941334269826e4352133c1cf0582096c2ea82591082028c13381bd0376214a133c1cd04a2380c0e78e1b1166318404480a304ce09a437386e910a509a605188d70dd6071448e42678556099c46282f904d20bdc12880a3068e0aa442688d7116a41fc458841920ce2472426c0a30556246c7dd841920ce23e2160c25111660b0446282ab068e07440e681cf106e224444080ad0bf606ec37490551c36380c630877d05ee0be437c82a90fe6040c9f5887c8583231412882ab039e4302128c251109a0b0418c831723e621ea160c2c1109a09448f98881063a2262433c1bb0e1e1c547c787830c661af41ad484d858207440e78ff704a222dc8f9886910fd15ee11e8d9c84a3028c7d2825085833e9405142518146071443382ab04a2213443381d1039e3fdc155883b1186225c46081bb0bf60c8c216887f0af64b5c16c82cb0581213643381d1039e3fdc15588871076230c44b88c1037617ec191884d085a21fc2bd92d6910f219c1558251839e0c6418b88a3107221ec452888704a1219e05181d1039e3fdc15588b7107a226446b831d1102419412d80890baa071446a88578dce2482429c1c511a909460df906504b6022444a40a390ae028c12888b28147215c05188a71bb50946128829b10a5215e0e881cf1fee094442a80a310ce214c18b937710ad09466e68250914f00840098375020121de07583751089094612881d1039e3fdc00f8013120620dc9f2887684a3028c7d488a7120e007c0098dcd0136342444281b5055602b40e780911b3e0942684c1d1039e3fdc939887e992314047f048a79b9a07440e78ff7116e007c009809b114e2202483c903120e0c6c1908dcd1101241e0e881cf1fee240c45b8dcd27c1240e7d480a291931d4c7c8826e910f1b9c45240a39b9a221c0e881cf1fee0aac0e680a310fe2144447812f037223244598e0305f209a4133890310fa22c480a888092070a0c43d48c983a2073c7fb886691631454155834703a2073437587530f0a1df40c988b10fe5028e0e881cf1fee219c0519272910f405446288c9110e0c6c42c48c583a2073c7fb88ba910f073c70d47578bf61b9c7d38757110d229e19092728583229c16088c48af71e0c3fb87850e2e0aac0e792d10af645ba47fc31711fd0bee3be8f8f0f0a0d1c05681bb0c660ab40c9421b85f6086c17e48ff85963a82160c1d1039a0b9416048b383a238d2458c6592529227e31a8c911a110b860e881cd05c122562ea891a8af71754044826085c30b84160421b843615ea43bc09b24e521ae044923e90d30c8c44b486790ce21a443f832910a921a618e831f10a1219e43d88970642214a426c2d7062e21aa157c111055d1fd60e692fa86271b9c2fc902721c90c2e11d801f039e004c44f42ab855622549ef914b27de10e2155c8950fea0aac48388b308464fbc42642ab90824fa444a81d1039a073c8b182790da61b340d0911506260aac43588690616219a155c8950556458c369911510ee41cc45448ad896222c243bc89522c607340e782ab20e60744366827903420c4c45b889906170a0c71c42ab8fea145444a93df039a073c18588ff120621dc8b182790da617cc0539115055622b2481c30b03a2073c71c82f51c3d23fe9f788fc861722543fa830b03a207340e791631f1209e43669299118522ce9ef81cd039e3e24481430ba7be0744185904f10ee22f40a488ff09ea449442d4877a672236a185d3df039e0c5418588bd10ee21fc832825b0112175487048778492092c87047f5a29622549ef890127d221dc9f7891d0bf2146c0e881cd039e458c13c884b120e1b4c36680a70342445418988b311820aac83988d485570d140e881cd039e1ba40dd8e391c3e381c17b82a985f20aa415587f4a7df07340e78f88a7d322540e681cf1f124fa29f6d365067d4fae32c82c6a7d322549ef93e927d6241c426842312054fae0e680a4a7d3452c0e6891d120e02929f3c0af20a5241e8a5889527be4f9c483884aa7cf452c44a93df085a109448053e5907a20ec18d88329213421482789078842210a27bc9071232218427b8908920f241c42f84f310b9241e27a84f9120d301e0dd86e9180d4f869f08851063621fa9f0c319064e21528afc2dd0b2a3572185c1d1039e0c2c18681a10d9a457a19bc1bb066d4f7e05d860f22bd452e44a81cd2212073c7c482790332452a99fc5f908424b42997c4292165)) (q (ReplayFast.packedGroup 6 0x9ba000c5910aba15dc1db87f51e46200440388030dde1c2c379918f0b3a000425e8396855b0f640de80ad0dce17ec7d393db0eba3e3c3f58717101a4954062916b0c3a00a42ae8c588047007c04981bd00161b9c29285150c260aac0e78023219614b426884d302be022413484391b4909a61c582ab0bf60d1c0e881cd0f26186c2db88150cb212748b98103030b0ab416388ac82bf06f415580ad0dce14542fd834721ca0c4c396870f0f66164424f8f8f0fe61fd413782ad0f3d026e049800b026a007c04d82ab0bf61d747d390470dce20548b5861d0aba09040a7ccfb1e16467a09ac0a30556233c19c833b065e222442d90931179026e0de82ab015a028c38b80c30136233c19c833b1112024442d409b837a02b438b80c3018a1b9c3f5852d19e214541a39047137201bc1dc809b093e12d40c9814f09fa1f743cb9385233e1d5a04dc0ad0bf6026c4068f8f1f4e09bc8cf8f151eb1026e2fd916b0c3a4e1478a91808127002c00f86e701460aac4218093107a0cec19c832f106620dc41d8839037204bc10c90bb0eba1fac394877b22e6491c92a8917211a040c24f8849108a0e2c42384570959024e421801f0556002c2fd80a3062a24243a981bf26161e143be87830ef63e3c3fb90bd217623d41ea855d026a20cc0af84f51076467c10c87971e1d007e15580930016007c051831501360cec19c832f10c2214442a82692522217a04dc093003e216415580ad001617ec0518315039e0cf437d933d22ce1754044925c8127007c00580a3055620cc421884b06760cd419e86fb107620dc10c8185264a1a2c34883d50a06212200fc00b0136007c421884b10760bec41b812f055617ec0518315067237d441e8839208a1ba483b835910ee15743c2877d0e523e3c0ac90bb0066024a17dc12f0556028c18a821921761d647c787730efa0bf482b8691107a4a44424401f8016026c00f81b5055602b417d80c30e1e3e3c7d382ab110a086445d42fb8122221200fc0a3029a007c00986b32229079615580ad0bf6028c18a933d10d6459a04dd2090556002c0af814d0bf6028c18a801f0026026c0f2832f11024cf42ea8ed283cb002c0af81b5055602b40518315012242b48b387110e4a007c0a680130136028c18a81d1039e0cbc9b2812b221a22620afc14d01460c54155801f039e004c199832f013620dc41e88b920ed002e0f2800b241222ea005c2fb03ca002c88d86c911f221640de80a3062a0aac0af86bb012242b438a87830ea622dc34c929682bf028c18a84f502be413c44046c983ca37dc45d46bb90fe0524446415f837a028c18a82ab0122057c85642fb83ca002c88d80a31066212c41d8149109213d419780a3062a413c41e41e583ca002c91288fc83cb0794005911b01460c5415588331086212c41b81b9025e086499290bb07aa1d743ac87eb0ef645cc3b9908d21461aec34586910a5a14bc42484f109f2127c273884508ae211a0f2c00b22360aac0f28901111e218410c81b5012242ec84890ac83cb007c00580130136079415581cf10b6242c44441e5910a0aac10c93db01222162005c0a3067623f488d80a3062a0aac0058843109620f43a987850ef642f41ea813581460aac19a833d24ae20ec41b90511091002e05182ab0df6002c4808335067a23044478219264a42ec1ea875924ae1dcc8958918801723c415580a3062a1bac83f87530f0a1c5c3f080290efa3e3c3bd904f259a05342fe90bd211a42ec816806f001613445e481e480170ee4025836b01460c543a987870efa1bac0de8515055602b41a386c9093a3d643d0879b00161eac8cf813509e61be445882fb02063b3c45746fb81460c5415588cf066a0cf445b888104324c9485d83d50eb2495c3b9907111a507960148089055607340e790bd211a42ec8168073233e1ebc37d870d03ca025470580a50c4e4c625e4d0bd211a42ec9b183b9233e2f243d7511b91fa071400f80132236452c009801f01363b4a8a5c0a322531adc7f0511b8bda445604e90e6a21b4a2c6d451059222048257ccaf915f612d457b4d4780aa351a881c09120f543f67a1817aa1df02142e88234a18b030c35e90c50e1d436e7b983ef0b9a1ae286ac1c120913f5e0ee8fd70b0a0aca860c0b90049429604c809711d9400621681bd200142262e285710b063c24006800f07460e941f784071e8a1a6c36f50678ad6122c31d86870cad4196245918aa0c300fc04f44538196114a813c5550a9e16ca80ec5550b0a160c02c8024a01b1694350869b029501862b28060a00f156c40c85ac9fe312d49664fbf867a06023cfc79f03c93eee31d84871f9d3e7e2c281cd0ad63cc49b585cf0ab53e4601793b3230100ae01580648ff7161c9a34015802a1fea7c4c01520393e0e00a93d89ecf00548864f4f802a4ee22d4c0150b51182e00a860a875300541d44cf7802a33da34dc0150d353d1600a93989b8f00546e3440b802a102a7a1c01521b53c1600a93229e0700548944eeb802a4d72760c01526bd3a8600a93329b9b00549c14d9f802a4da26cec015211134fe00a90ee9a5700549624bbd802a2ef2694c0151e89349e00a8f4e9a4700548ad4d09802a43f2670c01522b131de00a90a498c3005488d4c25802a3d9a5f3c0151f7d20b600a882c92430054806491f802a3fc2418c0151061) (ReplayFast.packedGroup 6 0x324a1acc26f0a3a056447c8aab00d21b7436781ab034a1b5412389c50c9a1acc490832919260c3c7eb8b3d058e4aaa137c51d02b22aac03486cf035e06941378bb51dfe074c51788b507662714359832906b20c448688c08876701a40d788b509e206740d286b30eaa43440bf426f8a3e14847cb83b30a3e148c8f3851d02b22aac4e286b3065230641378cc4876713c40ce81a50d6605f21b5c1bb12e90d6628e836a868f2bcc4d641b99a2a133c697415982b210cc1a381b906b2263a1cbc7a507a10d1e0ac8347037201a40d5819d201641cc36c81af0a3a147c15583b3138626b432885fd139e264425e88b504fe267c0ee82d3228e1db43f587d111860fdc843415980d213c41238397088e147c0ac83d8868f147c22083d9068e056624e84f302b22aa224ecaa503a628a21a3c069068e0e5c22084f1088d112e0ce81a521ea03340bd44478a3a06740d2852327ae111c481844a888f07ec33a85ab05de32246578bcf1886111a225c1a5033a4f5c28e8523086a14742908be919c634941e28b7888830d1c219c1ab1d9d0e5e16481c300d2147c1cb83d9088213cc5a582d905960b5c5c98b23086628a2220c51f169e0b6416582d7173e2c945168433a6ae16ac0ee82b287b32c042798afe87af147c6628cbd1982331a1cbc2c90356067486743478372091c32889c9068e0e5c4d682d905f50e5e83982fb05b626021a3c1b900d2263c1a389ad20e60d6617d81d313010d1e1a3832305f50d1e0df83410766091c32889c90cb61b8c25e851f13861b6428985232452480c3db859108321df431487f323ce134468a41b980d2147c0a684f50866091c0dc8b4f072e147c25e865b1602147c55486d905b20be492485911eed06e628f84f51552053483982fb02b3074c51640698a3e1c240738069029a0aac12382fb06b20b8410d84f503722e74554832907ae2d3c3288159173e010c2c883470fcd0f5e28f92cd097a0e5e3288b9e82b306e428f8651173e12f492387e50e4a05640978b3b065e33321acc51d01ce2aac194839706b20ba40e98a2e872f147428f8b9b02622e845558b5122a606dc3c2872902b20dae048897480d30dac1cb87090a460f5c07e80690baa0f642798aa517222e0457f9149169617e4191931087b3147c5548b8d16022d3c19183d880d31c2407e84f1072e0f5c36786b9062a0cd403483d98a42147c29184f3172a2e745c28b4f08423fc2034c5210daa147c2918aa517222e2c5c68b8115fe2d2c59c81d30dce17e4348905100d228a456991e116450f5e28e851f173614845cb80fd23d611045c743978e1213c436780fd2396302c1b6c2ad0ade195a1b5c247076619444e4851d138a12f46404359833a3dfa1a3c19d10c50cee28e851f067e0bec14d8ca105fe3154120830b9f022aaa17dc51d0a3e483a170c421138e13d45ce42478a3e091c17084f91c550b864e184f3137d0ab62ab854b0be10aae28e851f0a462e145c384f5137909be28e851f173627142678155198d09a6024804b1879099e0068cce848f14744e2851d188a2e3a10dc43307650796173866726ae1a242c281f5024a3bec7af41858696147434c87fa82bf183c291834f247504d6956891f081618b42d08d9c813748ac1a140938afe15b494183a308b23462011c0b501723182010c5fb25910006000889c803f342c64c400180020084301801f0136000401086030146024c09a86b30c56164401181cd02be083c1648185107a47f419d830b106d06160de907311b21f9c0e881cd118e2344917874f0cba22a20afc6eb01460c5496685250556073c359818520fe0224873931902bd06160e681d10a4a028c18a92cd11c61d3c1a8884f107e2534859415f9106224a04dc43111f1024e43987f501261a1c81340218046028c18a82ab039e0084359809b02be21e441a886d0dd241fc0f280892799057e010854f0aaa16c43fa409b8042028c359855506720cec18588650fea46647be82e1013621f20a4c43d082904d60e681848043028c359815f06161ad401180210026086c12386510202099c27b81492562439c09a885109f2223a133c1d104ce3792123c54f039a15542d682108437028c35a8fe0830b4d44108415f81461acc051833d1f363b4a09ac2ab121a211445f885d2126222a011c4190046028c35a853280471064000802311fa210421688f881370aac0e690f8812707340fe40238c06007e05186b30c590006420800111e2107c46d400b8d0e4622000c0a3062a0aac00585fb003e024c056807100024cf48b392cd0ea623243c2877d0f061c5c7c787f70fc23e9c47a8029009216f4123802280e306f405686e70bf61ee43d890b90ebe1c643f1880d1f4e09bc06280c319e245ac30e8049005216f4011c55d079e080c2ef91c3100d00060058093026a007c0de82ab0dce14542fd90471372026c0118001206a40ec26884d304d1000615582ad07ae0f641b580ad00023e8c8008b110fb61f8c014804b0aba15dc3ec85df1e962004346807106da1352000c2ab055a06f427a84d109a60004872815f0e2a1fa4923400186d606f415580ad0dce14542fd80a3062a0d1c0009033248e244c2ae87e3215600a40258f8f0ee21fcc225821b04dd00061c586e70a2a0aac2fd834703a20734000861d1e3620544068659093a45cc7c78103030a))) (q (q (ReplayFast.packedGroup 6 0x1d362d9937f093e0d2c11c46a186961a84159471b9bc60a6c71e42e18196054c01882e10e3603ca3a0c24b0e5f09246e8472d853a0a5c71a472ba4da2a8454c84bd1539106e20d841f085228d2392c4871a351c662fd8f348e230b440ef88668e1310a421f470586324b3237fc34d021e06c237dc2ef12b91b7e7a291428d3f0f9434f93a5082d1b7617f8f6e89b7129426c84db0566002c98f46d980a6013c0d846d5878e082464d46cf8ace3122364c4d302c206c235dc491230d1a4604081b08d1b09cc76846398c6e18e431282b28d17280c4fb8b0705a627e2005c00b1a8d19060058f9e8c7f002c3fd46298016401a30dc00b2111177e0058ff48b6f002c9bd459d80162aca2a7c00b279d152e00591308463002c11844e180161382296c00b25b9149e00593748a47002c647452180164d1228fc00b1d41147600592928a27002c31f451180164daa281c00b269113f60058eec89ef002c9c044d380164022268c00b1965127e0058fe6893b002c7a9446980161902225c00b184911260059136888f002c7a0444180163b8a219c00b10310fde005891c87b3002c48d43b380163cc21b5c00b1e710d660058f6085f7002c79342c180163c92069c00b01a50ace00586de8363002c0d84247840a4bf20d5c2fb147906960db83250efe0b020cec00b1a8e0e8a0acd0ef20b101a625d8bac801732048fd83590356002c1238d1b17b1002e0ce800b0cea1a1c64482b3034a310c7ff90b702b21ffc01d8bbb0e7e2f640058069190a46744e88bb71e922fea123c377048d06ae0348c85092212345dd8bd90356091e1d582468357159c0348c8508922fb40058d60834b32240d282b2833b002c0348c85035606745838121076612441b543d782621caa1d9c00b0a3a148426184b9161d0dae005851d0a422c3425e8b0886b30d640348c85035606741eb836b07650f5e005851d0a4211ac57c43d1897a2c1a1d9c00b15ed0d6628e8523079e0ee41e58c8916ee10d467e4341805a07fc658433b8e0a00aa198c5530cad091e1238c8916ee2f7c1e28cda8437334410d4269805a09a41bd42478786091a134c6ff068d010e12692d2803f3d5c1a3400b867647ec1a08069190a007c5e98bcd054218f45dd849101ae461c5db800b0085007e0348c8506b2007c1d9834100d2321413480430e12328c9428c1084d30a84666401f86b20f4464483cf0566080c62183410ac21c240738331180a007c2ce87f90ffe1d0439f911719320a94125872e803f0f3c101826923f60d0428e8521188e0b8c77f801f049632aa1e8c069190a0ece248870886d71244090435983560674090856b23f61a1c1a08069190a12448908c5a86af11bc1e28736868f00b402481ff00c90d0614c8c63067701a435a8c84866330640348c850922147428f80430a22302217dca4514910b863cb87bf18810aae1208cfa84df0bd444f424799d60f3c5ec421b89323d620dcc74d0ace425c80141a583ba339a0acc037260104de25f8baa80d313c4367851d0a3e148c034813702b21ae48f385ed0372149c0d282471fb2112c21c8d0d19c6330468f41a589e205640ce81a50ca2444c0dc81370a3a147c10d84bd263506e628f8137037201a4367815909e21ae42f682ab05c2148c28e84391a4906e60dc815909e206740d291128373147c29186cf02b213c435c91e7048e3f6422581b91a5e4094675415980d20cf40ac41af83ba4d5a0acc33b062a04dc034851d0a3e0d0419c8347263604dc0df82fb04360aac03486d90a3e12f432d82d92452480c2c8841905c217b4314413786ae04dc28e81af16a22c0c1378b3d062e056428f8b9b09e206740d2852302fe331c7c9833086af04dc1a0c33d00d104de28e826f167a06bc5a88b03048e27140db81370ca22e8a09bc3170682148428e8b970cb60b643728b35026e1df2137c51d035e2d440ac8b030a3e2e6c03481a504de2714199914d064a481c6638331899e3312137c51d02b2147c5cd806909e206740d28523066205fc7c9835918f5056628e815916a206be034819d06c5056628e920104de2cf45818521172e0d040ac831707662e8c32d86e5026e1df41b58356826f147428f8b9b026e1a442918b87035e144c3b887f305fa17e42fe8217174240c456a43b38a42147c3288aee86771944123426f80d21b3c0d28333061d05660d5851d0daa0b241618b2705962c0a034c51d02b22c0c28f852104de3e5c034851d02b22e6c555852306763e4c6188359899e31c2137c52109e206740d2826f06b231442348d2102f50d66034851d0a3e05645cd8aab06b20cee19d83b3240e315a1d9c24d154d0d6613780690a3a147c0ac8b9b1556148c7c98aa704960d642678cc7194205cc14d8c2886b3331464e81730536308a19dcc13181e09042678bfe84df14740ac82470ca22e8c0348aab0a3e148c19d826f240e3e4c98c433b82b214744e28247091611a469a833b02a6305a19dd1ed17f909be28e81591556074c51790730a3a147c0ac8b9b00d22a9c555824d138a04c436784f10d722d4416c86e513520a6c19d84cf193901a628e8159155601a4278819d034a147c29191e704de0d648928b3d063a0ecc31d86b30c9a05f406683d68767147447c83d107662c9a1e8c6dd0d9e06ac36a82c71fae24821d9c51d15562cf418e82830d66) (ReplayFast.packedGroup 6 0x2f665c78971085a2e425e9c23f106e15ea5e8c5690b6215449874bcf97ce09fa018cdaf00623772124cdb9049239925e6ca1b16ca16545b14bc9938e16544e448838ade220a5dfcb93145216545c847a98a8e1ea25ddc82f1ce52ede6da82491cc12ebe5d782a1053237b25d7cea5053637ca5d6cde7053639025d5c66b0cde36748aa4ba1832e05e2077c3c501dd112e5df844a930f0ee463548ef864e440a210c4b911dd0c4e21083128d271a4c9e9451f8382147a186c98706460c32430c27110c11c662158718855715941554071885a01c2474c6e111d12dde8b18f6690630004670469f800220c2303c6070d3d2dbe01d837a9683109482348d5821a23524e7c1dd139d2cf60da8d0091370c9c44d43d3884e0f4a329c24d1f69118e18f865281c303842314451837e114259dc1c126852cd60ef8cb480e739e47118e871d0201cc70441ef9e7e07bc938424b84963982599ce75049a36ba597cde9049a365a593cb8f1702108c4b84b259bba0a6c71b474b9d3239bc711874b1b6923ee21488fa915b2b3c5a08d4b16390afe45681cd057d006e312801b05652c8612e8b1104712bc65788b3e9627005c0fa4b1184ba0bfc131437386663dbc1b94835906a0b2c5904b0f87723aca586c513095d2c26199823895e3131c5aa4ae781be06c209bc137175d26c600e814518711f8e2f287e29233246459f49a7a2aa1a224cdc9a713362bc418f8b329337266c1928ae6934f26c44cd89a69603155c2e788d105652be647684ae85ef0bdc1084af78a4a2de4034c4c1098e01a2579cb1515922d3459f8e1516912b5e224854e95ab2a1c55082d914bd248678282b28f9317a449089150f912b0e34d891f056523c647892409097212c1594abf8b3642d44624abd8c0a4c4a559cec1154f1a941594a9185b628f45484a9d81060faa53cc6d903e929de53b81df14ad299e1ac8d9e948b14448c449939326291454e84c51585291626084c3154128f616b82dd160d28d636686b8935f15c47848697001e4c721e6cd871d960f347614207935e081c1028d88935f3abc1048d7886ab1b941aa48798d9621e24d4c9a9135e2b0c25c8abc935f26bc25a8abe93532aec4d48ab8945b0a140ff8bd0944318f448f4a03897a441c4f249f985a642ca4fbca87153a2a647f88a96932b19544ca49d183ba07cc4e7c2851fad0f4653583d114cd26be26189a9897a2ad24cac64d123d264e54b8abb098e2ae24bec60b1a35026e04d874e86432cbc19089ae92f71fec7fe431986422652186c319064e264a0a0c31102821d7c186494d879e35aa48ec4f516c1091e123914492372d7448d8b648a4f149c357855a923712f45b049199596286c6a58b1a8e830d2c0d8468b94061a2a2dfc0a300290fd64c2897b05a625f21d3c05502220e9a1cac7411b8101ce2df807307ea30ec1ca49178b9e08ca489c5cf05651cbe3978ecc921b27ec50882cb140922e631585ff1171242e50f8a1d096a2882484d2df11852406600824d191523f63a788f19ed60d0a345c68b160e0b7456b48e396c2413c59f42438486370a46cce1d1ce9234e73282091acd23462c08672919f31945e183c7190d092e1258e98919308f462648c7847a38622bdd12d049215ea11fc23b232a08fa460ce45049236aa45fc5e30bd2245442e4811902236b41268e66917b17fc00a48bb8b560bbc10a48b98c02005245bc6af03f108fe626823f180115de2af855d1ce915d62ba85790aee0e8c70248b5967e10fc5b048b18a3a3442457c5a10c42189c2b480010ab6240c2e28744915b210c16148a99086420a44fd099253d22762d2859f0d0a0f62040c081243122661c38124912712941594885910a083a447c081046d223624f8f7c91171b8433f488980f6105a442c58509f9220e2ce85f0910309cc107445b88b63cfa43fc5830d5d1a761a582b306b21a7243ec6d7035212c243cc5d31e8921de3658876907f20fc8be43078b9e0c1a43bc5d310851a8e351922c90e705cc092486d9e7e417a183c307046521ae2898fce90cf002c1d240bd803a02f20d5cc47035521967eb84fc90c32efc0cc925f0aa213f242fc56103b11ab62f185e90d5a217642182b290b71b2c18182c290ab0d3c13d8f1f009e213a428c04f03ed213e7eb81f68d3b1a742ad484b8f9219b42ad4849834e0664093484788923f3a422c63f0745210e337866b0ab521062e682b2907f19dc89e483d8d060aca41dc5c70ab50c16182833e9073020461648378d5a0aca41acb13059e2d1a419cf050d71206603e80bc900f1a4c2ad480396de4aa44db47ffa4224582393c58d0e4d1e560d0819902f90cee0b88169036103be23e908101de1e54004833a889701e487f8079088205ac029844a8fcb070478945df8bd2177c35287e48ff73b041ec47f9838a02823fad2110c5d027e28e809e8fe71a642f48ec10566180477547e59fae156a3f1c6890ade3b023eecf4303611bd648886f48f6729e452c8a5d05a62c1a170ce9d1d0636ec1708e928f574b8c74647a5a1b21caa3d0cdb3049239723cfc6d30c591e6e89f8e568a773d4429d477f91da12b23b9c033238d1db612685bb1f691d7e23482928ebb2c649ab85810b65006e00c801b002e167c80647598eb2372411f8e2e8eb309041268da289cb139443847478e8e0d6a3abc71111ad)) (q (ReplayFast.packedGroup 6 0x484451e867713d227ac4bc89db125210b427b865113aa275c4f182cb275119de970870110210f1e1178c6083673f041e383150d5e28f409281b313d227ac4bc89db1252421435a84f909ea0cfc4f18c5713cd06ce7e086af024a0f1c18a8029109228f40738fad09021a2c37f81b30cee292450c8985149624dc47086eb0ea623bc0488785031a4b2a33bc6770e0220fa33bd2ff0cee4b92240c79b08820d721e3ca3d024a3eb41af83c725c227a44f6897913b63f243ed89d913c6130c7f243c786be1abc0148a3d024a039c380881113d227b44bc89db260e2d5c3ed89e3098613e42408e971d3236d46b783c700851f6e3ed89d508a227923edc491091643247db47019092110409246af8d5e180c014862a8d5f00a48aa86891f821abc51e87011ed6436494f913d0fb51c0658c8c990e011f6e90a8e788e0327a44f689db13ae277492c89f88d5f0494424802922e228f47d691550d123f0405083139df61f9465842f982220d0c35781f6805321d45e880288293171c352849f002900a643a82f90b2228f47d6814923c600a40968983263227a44f5892913b6274c21681bd0bf623d48f88815102e13c438b878722de415418a815721d625e2014c2f923c6052443a8591147a260c98c8e3113d227ac49489e113b60c4c37381bd0bf202bc9ac87db005218744148815102e1fac3bd878719e22d0482a89870e024e4a4c1c149024a28f4050817325c2277a189c9eb12520c4c4f04149824a21242208875140628f451f85470a9215b460b898302920e949a091b8930738c421d8982947f0494424844105f221d450181cf147a28fc52190ef0ba244242c280149487049451e8875140621242208a3f182e16c42c18416947f38c421d84090f56485473b49838f561cce7438d6d0e6639aa1ebca4313060f5c51f4a41839e312251bca37148212dc51c4a378976130451b4a0390ea044443f8c9c90eb0be48b88874917b00048028667176a18f453348758b3e21d400088bc90eb000465747e7800204940888f8b0cca4f040cd863b1586447217cc7e716061f9c17c8849147a40c43138a03220e2edc642929f10e9280e7e087e70c4e049451e8a03196202846514cb181fa06ac3458e50940700043f3862102223e2c43f819b0f911f9e2da82f9109228f430990310fce32cc98c89e913da280c7118e99196236d2659c7e7176f3bec05047e79f820be43098a3d176e1f9c98c89ed13b6275c1698e571b563864658c5bd0ca52ede5db89e913da276c4eb89e505a612f47284bb78d160d723f3d23d1f150be62da8125109228f422082f90ad23ff48ca86271fe616042c1849f1e564364183929f176e321217cc125109211047e08591147a1f9c77d8cb1253e44f44f689db13ca25e432d82f913a932c677d8fc1147a3cfc65089de8fcf049442484411f82164451e87e7022221fc2d9856d1962106464c89e913da276c4ee92bb13ad32c63cf84b1151e3cac863891899471a2c7288d651b56393405f91388fcf3f042c88a3d1932328c4f489ed13b6275c4f28929083206ec3f34441839e00f403c919712221102651ca3d193232164f489ed13ca24a425e8cb68fcf0b4c3f342cf944a281416789fa947b091c51e8cbb03fa07342c28c850ad24bc465785b0990b07f42c28c85193b15ac2d84c85824a07f42c28245024e06640e68a3d0b4a321481881f3200a199c5da863d1a521a82642ca3d196232746428a3d03fa32ec3204c9d824a07f42c28245024e07040cc8ca3039a478c6509005193a3c62658c12503fa16141228127038206646518cbb147a20443208c858c4a180c92c8c8489a33eb477d81c109a132be2d2859f189132ae2c1886687af1b9c1eb4a3d9956091a16dca3d168e0b6c5754cab83fa15ac7f94ca3a266112c818906c952328f45488a5c99432044611833e993b0cfc115801499331a2c3cd4c938a22448a647c415191302e48364c859ada08147264c81893e156a63dc56d1fd90b16920839f1b1e162c16242818c1e0a02638c66507490a0605d828098d700447844c6396660f146ba824d1aa5316e2af85631d79173e2e585cf076531669ad8f851371315e245914e98ab1b648364c498d020f62623c573188b12341c14c439e6e2a3c25584ad0b1a48ca620c3c5075635f208bd10703e248ac0f981170d5d30f62fd903a9877160c2d84ae781be0c42487cae705292386524842d126d1cbe6fd88e108f6243a1cac72f049a0e5261ccea3053637ba618c961084a2d22614c6a510b92e860cf8ba082df05bc0b381b090ef1b4c43b4ae781b62b9a094c6a5139e04a254fc699093d16564ee8aa10b2a2a7a5e6c19524892b5e2728ad6974b26cc31e874181be036c3a0829094632f345d28a310b2628ca612c5c907dd30661508c1898474c6417f881098330a6c71a4c178ad64a22420cdd9053638ca2e4c5c91081304e359857a982328e451d842d1261287611d8a1c806300c401c80351b2d0a7e14f8de0909f13dc4274c0f8c922f9c55946178bf6185a605c64f07b130265888294980b173c2e5883c97ff2c449024b03a4724c3a30fcb0512a610b458145278c3e149a170c2e11bd121f643e884a90bb0d3442e4bfd9d8a372c0a88df897f7373c0a88dfc97db04b47e28f1c97d3021412f4bdf955a3fe45554a1da1de4c62456c8ad1439) (ReplayFast.packedGroup 6 0x1f434847b7960e2b641698aea8f6b298455782d915111d7628e90fe8a47035c291474d873e0e842a88f328e5b084c01444a7a42e129a380c001106509fe6bf827f1d691b5648f862c8d5f198c63846778f6a423230ac981012224b208ac5ab0229166e03a8888822f045c40945799ada3a2c36a8e6a83c3391c0f08d64894f391c7008e550ace15e455f43c182ea41f215fc20f022909fe1d78eb684a3465c48987f083c30f0472641179e76094208acfc1022e04548aa868903c2406c9158d8d05b6394208bc115264e45540f081dd050a3eb408b81c9114e08aa08bc11522aa1a240f0901b022e091c94f41e1822a45543448fc116321a2c4248f2b022a455458c92171c1e184c4f78a051c8e35947008e5503c2316c01780491f9a166a122c64d0caa156a0f9c51d0139045615f82450b3e169400081150c2a07cc1b2827f048a16942538fad22e207243ae8cab03fa1abc486883f096e28aa253c2450b3e16943f3427f84fe0afe0f98245005240ac788825d0b3e000430585090a6a066c2e7427f848a167c2d2800104fe04560ee8115050a1894624427f848a0004253862504fe0d3c657427f83e60d9412285a5057e1d7448c424583e600a4122856d000242fc7f9891f07063cbc784827f001e09741318ac10e99091612281f306ca3eb442481c90dfe1a2a122c1f3094e10c433b85471ca21854380884903923cac12281268e030d9440e8fad109245c40e4839f0dfe3154380467783e6129c85f937f0c4a0d9400085b31fe6160c30a86771ca221243ae8f2b0e0307f42938a25143e12e445646778b06160443f924d095621f40cb84d90a6918561ba81f284ff09fc0cc8826894f48740f943dd90fe156c7a28b0c83e70494424917107ba161425385a5117a04540f98625148240c2253c56b1fe60f7609283dd0b4a0e1c00083dd1f0616943f38125117a3f048b88fad094e07f448686150cee1c0400c83a525ed1c0635783a5195600340e081008d5f4bdc48646778ca20f7230ac0011f0616943f38651146e242a253ce5103fa00041ee8f830b4a1f9c32882bf12150f767e083dd0ada1854253868a8c2b185472843dd8c2a04947e080291ca20f743458b191fde4904335858101ae302416d92f723560e9230ac1fd253e044443f856b0b6514ee86c8b78822b16940008f831eaa1e7c3168f1914420452293cc41161e35ea268c60516ed129e7f9875c85b70b6c50889fb05b22892240c56d273d0fd62b2853b03ad0f7677d868a864315c41c34029805205263b18124805300a40a4832086c3165c5624321a5ce091c4ee402980520c4e2b68898805300a40a4881d1f5a21248b881c9024e1bfc655810d26de07f44f289dd25ee12dc41389e2857f359472383c51ca106ce0da846282bb15c46224149836600a40a48689057e05742b887f900023b042e38c1282bb0afc01481b302921a242b7815d25ce091c4378ec10b8e44a42bd4149805206cc15f80010ff245c47f081490d6e15ea162c573188a426215fc029024a3f8406686b5102106ce15f81b3225200a215fc02906ca3eb442481c90dfe32640d98cf9024908be495809112fd08ae4e78a788387129c42341b380520d847d6884903921bfc0ae868b118105763fc8028819b05d405040bf9ed60b12014cfad024a28f48b8802903663f0405f86b3019a028c2b78fb924222acc27b85c71dfe3f2411740cd83661acc00081b3005202fc2b781251f72484433a8fc122e2212451e8fad02ba3bec3f280fd09a23bfc628830f15661ac45158b310b8a171c71380cd259e4b9c0e18ae5118e12d443a41c39ace3914701802d0e5a4c0a0aec1b3005202fc2b7921122e200041158ab2817f28f40e189ed1f82276c4f48929064225e418981c3147a24a419082bf062a25e44f68fc113b627a40d9812501ce3eb44ea833f05b21a6435b87b70f0a1ca40ae89e709da453c1ee845713ca12f46bf9203017e36f2190ca3d038627b47e089db22e221240928fad0fca03f44f289e30842275215fc1c3147a27b47e089db13d204944bc82bf0627278c26184f91312275215fc46b13aa0c9416c8ead0926131c39b8eaa838706cc3598fc122e2212451e81251f5a0c4c0e181b30642043c2b7912104560afa190c00103863f040d99171147a04947d686a50ade1ac477f830f04560f5c0d58e511d2a398498483f509f20c9c19043d78222212c29386d30f7a4bba0e1c1b30d66028c09280fd1f8206cc352856f0c9a070c345822b0ab6210c4e78b188457171c050857a8387049442488c11c8a110446341b3a2e2212451e81251f5a1abc0d98efb0fca03f40e1822b062a05cc1eb89e913d6276c4f289e3125210b47f843d7890244f441f8875096a28aa115c1c3036604947d68efb005228f41158fb91dfe0c3c33b822f93b6275c4ea88ff13b108ae0e18125036603f442491711f5a1f9477d86af005228f40d5868b04563ae475d89e913d6276c30a843e8387070c0d9422ba5c21c041ca41b38366478c09280291f7248443578849147a3eb400087db062a194419f868909ee193c35a86651d823bfc62893651e521c04115822f102e0f5c4f4897913b6278c27c904e87af039c240913d107e0f5c43aca09142e0b2c50043d7896a0f5a41fca07142a0b2c4ff4817883243cc71847db8366478c35780291f72))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5f40d1890e8523059c37f829094ef35cc1dc8e7c847b16f411e452b8b2614aa34ec9ed24d227721e8c3d10cdd148e34e852289c729dc4f443eb89c60faa570ce6b15c23a1a581c5670ac239ca580c8c918bd282614c8dd6928b079c88448519832376a3afca090ebd0786050803d03c119be52e8bf314d509ee818885104f502c605680b11289138633784e095cf3f8421c4ae188fa378256fc5150a32146c5d44913802a3b0427047f98d4a179c2b788a90ff218f44894ad9939e07e2150ce5d0542378240cc271103122fe32686a5122509be1a688be847b08f41374acf8e8249da480c001179d08fe11f890090c3068443045558aaa3e0a13ac5cb04e920ee0e7883a92f74bc44bd48798da621e2563c5cb1601006e0d1801a8bbf07342ef46c9807a1b22562c07b21b52ac61db8f9084df0a6413743a98ade0ea20f7c1ef2481129e1a584a69297252c9288949084a2ac24d0cf4302fd0c76194830d063a2682561c29315ce0a42515ca2b17f912a625481b081bf0a4c14880df1f910c661868adf0632297213ac27524bd26264e68a0b021e152a1fbc1dd050a0fda492c50f131123860de8924911323b44704485890a2222560c09d00ee01d417d43c987920f3255fcc3116a5266e2b8838713352abe0d686db0e890f261e483cb1b1103562e1834b01aa0504548c34d056e16720f5c1eb0421299e139906c93f32a3c78e89f8882731d429040b9882648ac05c4a2b945636fa525d06b04ad20964128e9a82af055c6dc402380461052521c1e91a1120966b888251cf528fe68481f8851b388c7308e811c7a0a34747477f81b21dfa181c2b706060aca51ec7371ce5288e5118a3b9bc23a1423b8e6a9447176c7354a0986960a3a12bc2570d3e288c2c18a0926c1288e973825694130bbc46045538aa646ca34fd2f70d3e0f149bc469f9ad20ee47344553825a154a05bd341016e02ec1d045538d3e3dac2a3923484af095c50482ef04ae154c3588a23033614d251bcf4521b128b672d8e63099e397a515c15502ae3662446c6a51119288e2b48a178d4a14822a9c2570aa6282634385b48aa7261421e8569047607ec34393610aa639ac39b846b0cad016602c8024940330e415082991bd527d63c388b284f3213413c49838d3e48aa12bd32904ae22d63588fe0817b3d7c26980bd02012226289888890fb442421b476b825a473478e453b8e5e4cb474784731cdd095e12b8217059214ec43e88b50ed64bea45aca11144624ac88f89ee90fb14ec108876b83ba17544b38b6116c62cfc4c28acb0dd61e4a29dc53b04ae0d3c2e381cf0bde303a29dc257145609cc29d85ef04ae171c0e78c2905e114ee12b834f039e08440f582730a223e22208c9f5142a28ec88f893085f31cdc7374259812e02640e08c772209095e12c82f91456095c05181dd050a026404b81c1220a03d41fb440f95c22bac18d899685f328ac12c840f05f2095c2ea82c92356332421e841105c607e42a991751fee260c43e82991c7110462f385ef01464c1461481f085f307741428259081e179c2f7825701460b240968c0f0d3e46ac66482f903d610447728fb320de3f2478f876b0da614ea208c0a304890be61648eef05f222d2207c25904ae08ec20782571cc2095c11d8e651ace39646ed820908fa1cda207ccc91dca41f408e811b08d6280428e40b98822103c05c93048d3f04b47b5869f266a09e24ceca09142d266e2878fbe8ed7266c4af876b12a1266e4cd899d0e4626ac5958aea85cb07e417281f494574bec1088a1a944306840cc8178943f11b47364a199d1608246b64a17a5a639c2504ce9b041235c245ac91b116909663598258940f164c30c91db1115280e15a82b7061221c40d84a01945a22b24fcd22b03e24c4c0278416892b3bfc7ae849493e702d486049a395da26b418f8b2c931303f47df4987862e268a4c2cd331de62d8a4c1c61f13362674216876b12c125e659f8325136909b613682f092eb131425b8bb2923317ec2fc89f29227273c7c4487d958e2bf44a8887d15d5242e2fd907491c31d0425748c782da0482460c569187505b60b68165036122f6567896916e23dd458e4889a72a13644498888915b1cdc63248a7893e3f2a43ec1bb10f9130e2618b069133071421e430983620c2448746438d2e190a444c5131fa5211e0e0884690ff4e2479b82f090fb17ec7f5484b8d961b4c425486f94160a4c0858120908f06047e389cc826f04dc5bc47e39f6e1d0636586d30dae212a15fc741052504de034813684272a4493741e182d6027a08ac1150426078400087e3057d1fce43e8630894f178c3f942138e5a04560f080010b3e084c08a86211b3a45c42884115822a0782109c1e10b5600a20f0c1e1108e084c7e0886f108e078411d86131abe129a43ec559086921d600b8c2c90df1a2c0008bab1631211e0f0872c908724b42148a2e906b25d404889c4845f08bc4ee4833974612fc5cb482799923b92021ce571c8e010c6d54817a35645ea0f0c1e10c4e0afa335c00b0362067405a802480b3244402c41e19f82083c3f3866b0d160782335c001163219ac2c08d9d0f3d07863f3823b03c11fe64218b1883c307f40f08e471aca380400fc01f11891f9e10780288fb72cfc210cb5b12ce2d945ae842115e91ef604c80970de91ede41a87b68d23) (ReplayFast.packedGroup 6 0x6b62b480b70002179451b85e50ad23c2400680b7070e189c310800120de049420a8903035a029494f859f12f906b62c291b126de40149b3401f8c4e007c0cd85e10c4202dc63a81ad077b1054481401f8c4e066c2f08c7d035206b42d5801f232a31d44578219047e23248c98c5e803f16840fd8627050a1884000823b1b3a007c5f28049077a144c1e58c648a2715a48de43bd98fa0f145f0851318c9007e00085a11b3a08ec0fd8627033617840d68621120610542898c7d18ca0ef46328285003e2f0a1e5c567162d08663958459132502de31385ed016e086463e8bc3079631d210cc5830ad216cc3a28028816f160c2b485b30bda00a434280b70b06189c2b480010ab617142ce8aaf0c36099c1d140b78b0615a42d98621000217b401486850d42155c05b82330e8a32fc4ee8a0d13de086462647458c422fea30dc23f197e2772289c5830ad23c24835800d23ae0e9422c81a70352186c3a240b7869e2f3c05b85131885076600481d89013168410a47bd988a16d237ac0f51a691b6e0b9811d02361d720c4d0ed0cae060c31d8af882d301bc8bc8809216104d60c4833d0ae61d8c8e4919d02d204d22d4cbe71da1097e31e898882e303d48d740f98ad6104c0b8833d014603e42d18687122a1ae43de80f908260cf405181710b521a1c12f91710b9d03e607c86db124a289a36dc0f90db6143c51346db81f2025c04c856b0b5a0cf40e086f51fba1b6c0be46f581fa289a209c17101f20cf405181c50bde179c352843d130a104c2d4c6490b5106260c4906a82e320fc04b809901f20cf40b8816b0b6a028c3288911150d05c619e883f0132025c05181710d0e1bd24cdce6b1d1a378473f80391dbd20fe19e883f0ad2098a41fc0f9038a4724944843d130a31d455342cd859a20fa11cc6a718150626627899a82e303e42da41699fba3b3a09ac099071103e62f6833d014608ec0e280f902d210d4481817103f61c042d381350a1e0e0c31d8a2282e305a40c4902b02e10626287823882e305c40e28169086a43742c28f190bda0cf4051856b0b6624540c484f682e304543438baa82d317b419e826301f22b14287860322da2c7407c8ac522da05c40b480970c0617b419e80a30d321a549df8bf90362105c8528caa97ab01240ff8b16958b180c2f692c7067a028c35c8fbf0ad6245456285830f2a105a07cc5ed258e0cf4051856b17aa28d435c87011e0624542c18c5504c602645628417175603e44f94c5584722f560ba85ed23912eae2b583310b6508e62b58239070e2eaa11cc33d014617b435c81c5120610d4864856b122a160c78187011fe608e236dc1a10272407211cd0d9076a286c48d8d90831308e40c4833d01461b6c51a85ff0c020054178810f239205d4837833a84730cf45ea86db0c0a28d4300823904c605c40b48a79022908e619e80a30bfe180400a8a350a1e181412d93cb0472449431e918904292f5619e80a317aa43c431582630e023c140ba916d0a1e2d5a5eac62b0ad63154287862b03120cf40518c57122a316c42e8bd498b718ac62a850f21da45c44d54bd581460054522868b17aa045262bc58502293156315833d01461ae42b58f03188b3fcc08a47bd82ea1ef2620c6491b8d30ee78193269873000400880191a4243f2618c211146102063f88080972b146428b8b94810302040bd4c298da61b6c4418a349827463c4048cfa863b0d2c18e8c5e9407070459d82c122690afe50182be929b06044a6898e981f15ac35285e30c42302e2888c8097fb3d748a7911097f7000444e4bf380d231848374bcfa2124a8a5dbc11b17412ece0ee8285039a302a5d5cf2f16752ea60ee91088a5714ac4594a4988623e623e5c0af1f2a1f2c3874a478b221a22373ca470dce493a523ca470dc229225bcd2b711e91d4e47a903d0ea52dc62ed8e46954f17bc2d88581154d2d5e3128b1d876629123fdc5690ff64d8231ccb411cde31f45ab85db163a11ac3438a270c7246225abd2f90ad61a1c9b34b41a5d64b9c96a4b2b88924eba1cbc4bf0cb60e341cb4b1da18e4b524bac2b3056e16da09bc5ab00d240ac5be840920e61a7c3ed4069826e2de40348974889709c42254b17805a4712587c1cf122208dc11a884d0a952a7e2ad8a9f0fe12c365b18967084a2d6253bc5ed04ad262e6a982091b711c9e36c8726929b25346cd8bfa929b37c46e081531d911a8e361922e860f0c1c2c482b282b30564351431994ee0edc4a6430d861a0c744c583188abb2a248258aaa829f15740a742c182c60b0256eca6909e629aa4a7c565129e3292543c1270d0e0cc47be4a2fa13e0a124d5c6a7076520e640888390af503867f080e1227518fe31f83a490df19244374987878a3a9a207c40f13560c944c34a27a38246224f8d0d91351242650989f1144e24245174a39a39a27e2166cadd05ae0b3458b497992f22bd2507cdd31c2e11dc708452993b6278c4f489e513b2279c0df85288e0b28e450a8705141d221644282148a8f0b5c1668a6e8663151c198476b816e1daa4d5cb2b1355263610a802886530ca44c68325150d2a766ed8e590d9e38d23e3c69f22f64b9a194c323065226aa34ec7c719e916563ac8da7075636821b0c69d0b2a49a41b0491d89be2a72471c8e3136a24745af498b94f60c7c4c5431d863a0c62148c54b0522)) (q (ReplayFast.packedGroup 6 0x14360278818837f06fc47044e18ad63122209c23b194103562e080d482830d2c0a043378ae6324a196c19515ad0c26322830886330c5460c430783361d720e1c1a703850b162b58a408563198c34441e38c5e007c316415d8596255a094c6030869041e05181c1134100c6018915d02ba3d9483981070c562af401892fb0c02180c0e3812902420e9c0f191e304d60c1c89e82c5253d09ae18c92f28063041c0ae862b0c02071c094860302420e9c086810303c63d948398abd0be6406c7e082c923c640543098ef505620cb411d92fb140a28944f7865d0062085c93f826b228235448dd8b32806308ec31586030c2600c48f7889f25fd00c60188d631f1a416c03285770aea3252196d2fb060f0d8c4ee42b19d3e35d47098e0d1bd215dc1018f6d0ffa00aa094c1e3020e057483981c71eca40548f18fc1023618ac55e86030be6406c1a482b1065a429c094825c85634bec496915520360c1c458931913da275c4f089e5056212fc3a242b19c1235bc74b850d0ac22f520f1c10702ba18ac9318603086a18c20efc1df050637fa0aed07323c615ac1a490150d52127c2d94129807a05cc0f941078d664052082c61513bd02362b791d08043212c010815d011a104c4bc408d91b6179c2f6884b167e00840ae808d020a286c09481071c1d041650d8b65146216d416e8e54804300842ea85ed10962cfc12b8135136a06dc16481e3020a2bd42f78f0900220e1c1c188db0bce1acc35282451a462ebc270875e83c717b412b88db0b2217bc1c185ed0ca222fc618415d8d663914083c84b167e236c57a82cb0ff22c6a046c5ed020e0714046402183c6212c59f8413136a06dc2c885ed16c617540ae80211595078e209810682bb212c59f8413136a06dc2c885ed16c6236c2f385d5069e041c96485f30bf21fec5ac85852211041e4258978820b2cfc5b1861715950236046884b167e2d8c4b381bb0dd207ec2ea8b61130a10f40828acb015a17ec42b8c3d22d61e4c99e90350112205418a871702ba0314735847922a104164258b3f1c9a2d840dd86e903f6175413281052212381c5ac90e1267e0cdc62c8089102a0c5402681e30e2e05743a18f950e063714032410590962cfc0f38b1b05962bd2046c84b167e2d8c4b381bb0dd207ec2ea88dd05920d6c3c087850f061da438b87f726b62d644378985087a3fac8b586190d862b2c4a29109163607741588d6d031e04140838561005a01940618b170dfa0234376486f85c62c6c1778b650cba212c59f8b630dd2259c0dd82c906b61e0c3fb87810ed2175490e841922d62b2c43e81dd038a0dd415889b520d6063c12b88ef1525212e994884a82bb15c41c3815d030228ac4da484ba0e62bd454981d31435162e25784ad0b160e8a41fc02d006e355a40bc8170dc61b945a1481796fe1bac5a34809968610b45a247cf84c62c2412e40ef81de3a1a3a2d2fb093308444ee4449a342135c2ab93b508ce3ef4224428589322daa029c1dd050a46ac02780530675177e2f181dd050a177a390c7450bc61f3c3008720900f41cc59f47cf83ba0a142f1801f0bbe18ba3e4d0bb16b11d1600f82108e43000412246f58302263a13ed03104fa20240fc4685a36622da310ce631c7e0bd4712461b8c36287c737461b88e611e474745c5a02a21fa188cfad0621170e43b90828ad3432451a83d8863b066c01e8ac083134e240c441a981b248da0cdc28503360c742b48c8718ba2f0c0d48c7d0cea0f3c7ff87fd068d15a618e819b069a0d24164917f0d150e063b18114863b0c743439170863b066c8b881a9869a3bfc14281dd0dae0d24136419b850a07741078a2f0ad207ec1a68eff0352066c36b83490d0e419c2e18c7d095e1bd435d853500d23b3c18e926d0701170e8cb81a3069205cc9f6456983f608ec3b185690702233c11d876318ca07ec2b48c7d07020f141d581a90dae122c2578bdb1d9e205a2b4c6d7194e31f4517868720ce289c7db8136870311ac24988ac82ab36dc1268e9c81e703240aa847f007203cc39083808a6715bc6078a168a274a9c2b5863b123d05e63f8888f02f109660008258895712ac23f847d1d2912ae6f184791bc912a60e08fb302f9106e0e0841b27aa21bc892441b883644941738efe88373bec77f9124877b3e343ac83ad1b410e5e25482b2857f11a415f436ba4222aca18dc2b70ebd09be37282dd1b2902de4d180b7134a0c5c4cc40b786360c9457140a5873e3bd200fc3bd014a09bc2d085ab003e18842b48001016e0e5c1b543cb86ea1caa1dec621000202942d0801f0f910e5e288867284df000431080a50b4209ba0d6c84b095502de2e18806814b17b43138569072e007c0d686ab0a661f3c34c8621278e00044bd85831e061b2c34b80b7076a0ef47b993dd1206029450d43bd97a625043d28cb6872f007c2ce937f0d0a00a205bc627243a02da0d6c56900020dac24f8f4f0b6502de3138c4f035a32dc05b906b072e4be449643978bca15a400085850c163fca05bc0b70c4e313c0d68cb706ee007c2b4859100520b241de83cb1ffa3fcc24f92f9135e24ac4998935126e4f7420d86e3072e24ba1e5c3cb00510ef601480b70a2506b600f86270c4215a40008f09016e003400781ad0052144c3a28ff3253e2fcc1de80a48a2715a400083cb26fe28da1e5c01f0e89) (ReplayFast.packedGroup 6 0x15242ab85c70d2a371a442c1c100023fa488240ed806e03b40ed486f83763c02111c001109a088c43747bba09a1eea441c16f04b521f607e932a90df24440d8486ba032405a433cdcd056519ee2f485e30c8109be0dd826e81c304440e483fd080203840d8462f8dca19ec31745338d66028c29947a58b061e92432c29b19ad06de4c781b7036a24fa430cd1d005a474a196c927137a10944e3406d80da0cb20ccc06d0331112603684488da301b4368439780da0e5a13ec06d04f90dae036836a8ad301b42b4453380da14ca348c06d0d21216e0368c0e835b01b40d6485780da2fea427c06d153d212e03689748c7f01b431f42bf80da0afa423c06d165521160368b56858301b4160483d80da231a41bc06d135520c60368884860701b4181482580da29e2291c06d0a451ab603686ac83e701b40f9481980da229a3fec06d11191216036848482db01b40b640bd80da02f21eec06d07b91fee0368a44867701b419d466b80da19aa0e1c06d03850cde0368336845701b411543d780da0f5a270c06d09c11f96036886a8fbb01b4487479380da32aa162c06d05891de60368c248eef01b4602416f80da05ba2e4c06d0b911d7e036884e8ebb01b4441474d80da227236cc06d106d1a560368ac68c8301b4559462980da219a310c06d1089173e03688648b7f01b441e45b780da1f9226dc06d09b516a603686d8833b01b40ce400b80da002a2cec06d0c81153e03686288a5b01b42db452980da1672290c06d0a9d08c603682308a3b01b4296451180da1482281c06d0a3913f6036851089a701b428144af80da13f224fc06d09a511a60368f12886701b424f441180da11a21ecc06d08650ece03683d8871f01b41d942fb80da0bea069c06d01a50ace03682b2836301b40d8431180da0004219824484e701b41398640846f276c82589e8846701b405f80010ca2193c324868905920bbc17682370d9a37345f389d125f60c4410b8c0504664a8493f83d70836003c00e8145020226cc18783150d661ad47f08e31071e44f40aa8b2f08f61042188c68905da0bbc05f82370d9a193c324800117ce274497d8dcd05921944188841b1362037c18a86b30d6a3f84718852926ca067c92184af071e4c642d48fb28a530b2400089b31eba004469a8af926320e3e4f190e313d212d44f240df81be3fda188c06d0d120bbc05f82370d9a193c324800117ce274497d8dcd0be6220c05f919105da0bbc1648251062a1ad419f8fe1029a38c4188843b25e90c464ed892913d6274c83a86e9223e00cc83f4251a5c2276c4ec89d513ae0c5c885423780da1a2417682ef0c92194405f883d0d4a1a5c34c86a90d4e46447f08237122e4b8412892fb13c627a44f389d909e61882128cfe1017e19d40f88a8f00320abc7e7825127a214a211bc06d0d1220f43538fe10d521a5434c86970d4a0bb417786490c9e194405f867506222a3c1578bed0c8608dc970894b0a52094641284f91506234a11bc06d017e2184128823714061bd4007838e86234dcc48040bf85ce199c34480bf062240141738358862301b49ab858505ce1a642df85cf06210d665da8124817f1acc05f810f26ae401417f8a85236e0d648ff81c1061213da1acd005038e327c37f40bf85ce199c34491e3200a18f405f833f052a273435a874c817f199c9ab8585200a18f4000856b0ab6043c173841b10b60d64050865109ee373498c8d1b086e02fc1da8a928e9b070461c46a3a5b6164c21386a28e8b01b432093c28e73003c00e87388e8706d40db89608cd3083c0f482150b4e18140008125109240c4418822318c204dc33487008e7701b40e087dc883b10ac20e896e8e73290c5bb4727a042007c7aa470b8bda4554380c06d0bda2484315423980da000421982388deb204467986f48db701b42e586a9076630144c644f994ca29ac27c84f3131e2cc453444ed8c06078a195c3fd0e99039607284ed15dd027e036809e843f00c4178400385ea0a642b285bd06561ddc3bc8f170e76087c00181da8b5f01b434085a30b3a00522b3c8471a750d3e301912f191d0ca696183ff0a0210d2193c32914be2bac193899684df1664137403380661594609434b8d0e4a9a1a4c5650ac23a7a1a0c211047f4bec4ef41d78c0a47da094c1290879066e2b28340812b0844136406da2da1d8c03681d706960d3c62680952152465c1198c8b180216e465f894e812b0d3c1a591cf18de319411d916d0336300401a806f047e053404a870b0e7a319465f88c4847f317c1a58349016d01b68b6821703ae31941a4819b197e2c0460088c500da1cf438590b1029a16ba0ebd16d03ae1acc64541d798ca159c65f819b180200d411f81d70e7220141a5834f0dae31348e7917918dd1b5e2b3803503ae1ce44028cfa8da3127c34446c9890e499a361c3cf005519160a88db28c5f06dc66945af869602dc62f43eb803e16bc12b87a8869b0d34338843284730fac2d38238847b159411e461780fe27cc1f6461582ea332435d428587560a120ccccc9278a2fd426c832d033214c421e84350c06224c20b432d8222147478341a383460cb22eac19b0d9116a60cd86da839f073c2d445c18ac63d1a2bbc6d70e4d07860cd81e08aeb073445f43098da20c221f5c01f0e01070e0cb81c286371b4c18d4171821605c2041c08307d5))) (q (q (ReplayFast.packedGroup 6 0xdf43cb83930f162552194d3bd07b5038663380098ae6001401a8ee708d6121c2068d2c800b00d48ae8009000a33a2004c005006a0024235846d08e203843b1861519d9002600285190a2a00243e087d5065222dc2644329a2ba00d2004c0050a36145c28c938b089e1134004854107321e743eb88c707720edc194876317ad0ca601a8c1d1e2230d2070c03521423072002c51b0a2e1464070846f07560ca4227844d000a0eb2194c51b0a321f043e287990f220e441c9853918d9038601a80e108ee11cc61586151a790386070878b0dde0caa070c5170a320f7c227844d000a14f41bf83af17dd00d627580e107d20ec41948035185611dc9c583df8f821e64195c7d917dd00d619483e90762300c27580350a36145c28c846f07560cac227844d075b002429e88cd07250cae27583e907620eac194846f180600d428d85190f821f143cc879123ca0e42194c3e90762225c19483ad065614c41ef80e109d6309c696847d081b23245f543e9912e0ca41d6832b0a620ff448e83e9001618821d8c3b11a050f7e26b93b5108d0ec627580e1183e11f41d8832b075a145c1ef84ff16d90f7e195850107590ec61948897075a0cac29884eb078622c21d6cfe106550de623f8d3c86530384275837918fe0ca41bdc47d08f230ba194cc0306f20ca49c687970f1631fc07084eb006a0dec1e288ad17710ca663f837901c213ac60185170a2a345c610832902a613ec3ef87910f120f144564379865614041bc83ad0656225c27581330d8a146c28b818b03221afc5c68b85086213fc5ce897307860f1481443ad86f2300c27580351a261e9c3588d4486f30cac28b8379038a270a194c0e109d60ca461043798d6a03841d88ddb18061ac41bc8c37049e0eb21d8c4eb1806054420643ad81c2300c27580350a3630843838c3686f303842758c030a36145c0488b5f06f20eb40a88c211a8230da1d6c51b19aa3504661432ba74e0f7c282889707be146428a8b970656146c5c3840307620eb45b084df01c2300c5c793a30d2e1ad4438866517461314615815119950ec626c84a505650cae1d6851507be225c195848309b22e3c35881290a2a2d8428d8519172e0ec444b84eb18060acc21e88350cca184c6468ba30b82131468943ad8a2a146c5c383df112e135c1d644df8a2a0ec44e243df876214544e28c0307be054c64143df81c230521d8c0e10a2e14541ef83b117350ffe1d58c7e87bf145c28a850717350ca623e8d1281c30ca431d84df1fa60ffc1ef80e1112e146c28a8b8709ce41040cf84e50c763f4c369928089cb068428d8515170e105c25284e489cf0ffc1ef851501c2300c35886b524ae20d41318aaa8653137c1ff83df01c2300c28a939d171e476435886a709de067c28a93c117460ca45b044df87fe0f7c07085190a2a124424584e709d21b2c0cf9119172d03463e280d087ff145c28a83df17350f963e180d087bf32440e480e1180644745ca93890a6a12443588517171a2d7c5cf8329898a0f7a070c32901c23f821bbc1c51ebd0ca628d8515170e225c1fe84eb06ee0ffc88e83e50a2a23e49ce90d90e8215ac19443ff912e0eb61fe832ba2764e72194cef516c1097e49184ac81c3225c248939106560ffc1fe856701c21ac412f40e1912e13f40708d03075a0ca46a140e189d6225c070846f0a02233a12fc89706560ffc27e93910922097c19484de8acf146428a8b97112e0cac1fe939122750cae9c8856722760caa2b3c89706560fa448e85670a6214049da92c3072d159e21a889689bf300c27580351a7232a46a28d4f01a211bc80989008657146c28c8b8284bf225c77f832b04be4e4428d851909be3cdc5b344dfa722145c28c851508020ff48748b7316ea137c29886fe84bf097c44b43ed976a18f469d83350acd0cae2758377112e0cac12fcbb51dfe200424583ed001e01fc12f8d3a87db18f477f8fd30ce204641f683fd09610fb62e483ec9003146c28b914f172a2e141fe90e8865718f477f849127220ca477a8f3706550ca68c48329106d0eb660184eb006a0eb445343df9a260f7c6a244eb98ce13ac2b98773870612347f044eb8a3214545cb8c670ae63c24009800d0706123439287730d961d049d384eb09ce067c1f2858a8ee7319c3928fb68e1b15ac1c784330b650f7e28d83df0f2e20043d7873f0e1a1b140c581910d7e15941268ca50ee6434c7a3490f81d62bd227fc51709fe2d7a46ec47b119118d63b18cd888ab468c46e8bf6873714e41cd87d281a318d4068845492030f0c2af837e91c347e41bf48dd8a36146482148c580f601e446248db977230841be87d8807300bc01c8bb891630f141d58bf717ba0ff42c1891d0339204e28d85190a2a0eac26487d30fae1bbc3c888b08f4f0f6c3d38812919f146c28b8b5f170a0eac1fe8cfe81c3146c28c8b8b01c22e0222bc51b0a2a2b7c22b8ba69193146c28c851507724e3a244c489273d231e28c85150991229e4538fa0918b314c1f18cdc917f33a445bc3b917ad22c66368392915f188c93d48ad8a2e14545f1938717e1229e7a691a28b830f7c78585c08fb3146c28c804b075e0e4a184c6cb06120b0a26ac7b10fb20fec36084d4913f32445a7489d859200a2449d06f082901f607d80f5224a1d544c4807d161d21f643e8b3a911f070407a8c38911b) (ReplayFast.packedGroup 6 0x1fe005807d009e07040008a35219201fc0b0809d0166110437f8f1f106102ce0b080fb01ea070403a884d065631da04ec07d009e432403f8a35016603e42b580fb01ea03f400581c100023e940e282ef02360274833912121da140c06689f31662449463b92e107e201444f8828d1cc22a0c74a40f982c203ec07a80fd001607041198331042a0b8c04e8211109a12ba059c2390c5501fe03e84a880e7261421e8a010af1013e03e8b3b00fa07040058001038a03f407a80fb01660b8c177811b21da0cc4066931901f21b3451a82c102c621344f98611009e12bc00b807f042215ac8339189108a1f8c10c87630f8e45ec039404f81f203f405982ef21da0cc407d80f5038201f451a82c1109a00044f9861102c6002c08d80cd263231dc0278d4d042204dc995863881f3002c07a80fb0166046c07e82ef21da033498c81c50ff60cdc4c98b40819b07043488b0e8167033435480fd01f21b4c05940f9819a058c35480fb00fa03f41f681c10002420c1598215106215ac302860917ce244c8e040cd81f601f40e08001020e005c69f407d8a1e1a9c06680f902d201f4059c179042901f6287800b0da602cc05f908321da18f403e8bb48167059407d8eff224a1b4c35381c1001600041078831236e02cc695844682d303e40b280fb0ec603d406686b5038a002c28788110d4e0704000814d05c60bbc5db90ed0362185c42689f30b9e496410881690ff6211498a40f9819a1ad419440cd8016033407c812482f30e3c3fd40f98016033469086b50a1e13c40e08fa5038a0b8c17790ed136644940bc92e101f20482111c66f026b214418c8a0881f30b2408889a90e360f42005c367067a002c13140998a1e43b2005c099067a22141b38135038203e419e80011f4a071407e80f501f643b41119257223a472435d809707ee058451a90c918ee244497d8b7704b60844005862b03624f4410b84b313e606ac48442238382185c77c81b11222025c5f441358c920d9c07c80010c9e371c19e8f79038204d411d81c506d61a0c44c92ed04463fa43bc89851335088e20d81c101ea03ec131825b02c21ddc111828686d719241b380f90002193c6e381c5087a19241b380f90002193c6e3833d026a07144c28e4d1cba0a749768af486cf03e409a800114ee179c2f7836b0bda07144c280f9087a04d453b8e4d00021fe47d292ed0f6d0cae65c8830849f007c10a41699cfe39747358e8d1b66093c0b440b38a0e303409680b2865328845d081c11079084e07d873a8313084c0c480bf0a8e276c16589d684cf070489a420582c204f441c41f7888e08aa0eac35d21061a2a0d4c9d10b1a07dc43a8854833330ec27b419198761d7a0c6cfa510d5062652e89d504260b4405f8a5882672a241658a7081c323bc0c6889a81a3162c1d0409d823604742ea4039805e193c0008c40805f007c01a802f0fe900d634185290ade0004324891f0c8100be017865121e900be311802f0d4a16fa017c5df022900261338ad8800b31fc5e2800509d611f41e2802e800b00d4004800522ba3072002c009006a00140b5803900f601e408e8763118a2f5c6568cdd18a61ebc01682050ea21cfc050823b1f6207541798297176a325a01cc03502d641f2002c009000a00d40008039013a05840058c76813b002401a907d007300d403a807b00ee1bfc2348eff18a200e48ce88c519ca0f9464b40398a2e146428a84e90a6a2ec2002c0050c69002601a80090c7630542458fd30072072404e8035007a122c00080d906ee009204ec07500ee11a201cc0350916036404e803902d63b9204ec0350002036488e803d000a01d44f9802508ae014423c83c11a0900e601a803d007201dc0b0809c8073122c31d84691fa500260048c2700722ee41e280e08013002409983c517d62fdc002803517ba062400b807b00f245ec5f18bc11e6e0f8c77f87ad01a22f2a0c4c00517ba160c0008035007a06442b5818922f5064683e818b80aa006401e816102d619aa0c4cc61031104ce01d803501c200bc23c8d31215e1ac468783291a7100be28c8515005d038628c851508de132428b85190fa61f5c3df8791089a14f41bf40098786146428a800917d611bc017d1f916dd00261e1855f0a32145401788e1006a11bc23c86151a61001628c8005026603840048d2d17d634dc1048ab0801304cc004838b1dea1154377878b01c200d40c58853110e22440cc8367114611e406c86bb10f5062e099800907163bd407081a907260de427886b1032206640c5832b1a8906460d4839306f204cc0708c350abe06421bcc0e1007204cc004838b1dea1154377878b06fa157c1bf837b06f230aa1bec13306f90e4e0708039026600241c58ef508aa1bbc3c5846b09060dfc2af837d9a8630d45fb88dd1a9106a606c911d0c76122c7e9838b006a436400086cb0cda33bc77281a902c20ea435c419981c2146c28c8515075611f4264839b102504ce0cc837d0c7604cc43480a38d660e4c0518d26872714cc352838e872315ac45787a90d4a0e3c9b0437d800a31e20ccc13306fa002444a88910ac6306c3ec413386fa1644099419186fa00d422488db02ea06620c5c0351a7a11246894133806a022409986c50a36062c0c886bf0a2a2d845ac843116c6259c7d7861c86fb00241ff88be8657146c28c856307b6)) (q (ReplayFast.packedGroup 6 0x4494038800b00e6027c3f840738da61b2c0388035000201cc04085732046174c0c1408180e205dc31b80030066070429d81c3023d01ce038816702ee18dc0018033038200240058fa5014e15dc17886570e9e15cc29d888f17e9000e89280710066070401a800900163e940e280030c76020403980a705e2462408780b30d52059c06686710576455497d89e3182206ac38240cd83ee09b2059c13525c22992053c6830d0e00e411940818c76002c0008fc50fe2495c2a885490b9643b4230807f8cca0eca039c033006a00240058fa500e60b34420835d14c901ce01990d48007002c7d2912515ca01c401981c1006a0024598800300e6412416640739c8a393c420817714ca2c2c729835d099e3f147254003806a002c00080030d061a1c07a400382e2002c7d2912515ca01c40448033038200d400481c505e243b408787f10006029c0d080730aee1b2c36981790c564bec6088931142a1b9c83d407383420cc4136882d104a00fc13b81070ff63afc54e4003829a0cec0b78135000501c601981c1006a00240058fa5038a01fc038854b036204fc09c93c500e648140408315020e162498c8189019a21040598a81156e2a2c55c8f690efa1dc48878a7505ce2aec2288fb7156903d645c8232816700cc03f81c100e206c409c854b240a020435a813f278a02ca066c00b006a0704019807f00e206c403981390a96481404081070b124c6435a813f278a2994059c87d0a75020601a800b010101ce019807f038201c42a58035001618dc3ee80730103204409a8a6080e71ad4019807f038201c42a58035001601cc98c8081013f1b6c87640738d6a070431b803300fe01c42a587dd00123e9400580350d961b4c0bc862b036204e409f93c5038a05340c4807309f221045d6868306c101ce6f28e911c7e0d2414d81e080e3068451086b502f500ce0e080350012002c00080f501f6027c01984f10d6a1a9c0b2816d230e204442689f3045601c43698179047d01c60e2800b24b200247d28189056609d43aa8a6114fe2a2418b855c8067002c004809f01f603d40e080351f4a07140a6807307da449403880b3146a3bdc0bf813f027644740199135202215445d990ec806720440eb84f91506399c6d680331c3502ce89280e7006a002400580011f4a071418a86a9020e058c0fb85f30b1206c413c82c7263227cc0c480b3019a29745298a7b03be29ba066c0cd1292138c65a8a56819b3da43be8f8f019a24e45268a6326c62962066cf690f021d9c15180cd0506294459a893c819b3da43be8f8f0dd629cc49d8a4f08464f9c0ff8632816706244ea89e913b6275c4ec8f690eca31a2038c0fb00e60fb4892800b0012027c07a81c1006a00047d281c50d961b4c86481790c560c540b181b1014e21344f9822b04624bec98c8e311252278c4f489db13d6274c4f08189046e1d4c279891900e2242c88f814f07f101ce0058009013e00d40b990c900e5027e08d802880e705840b980fb01ea070401a8009001600047d285030baa31dc42685a900e61d5420d90ed019901ce8c29205058e09440fe92fb0d0e09b201ac00b1f4a1ac435981c1006a02cc039817d007a046c04f417da1ea07047ee879502fa152c09f8139240a4f147b9853b026a2b945168b0a80e700d40e0856f0d661ac4004800b0002071423580fd0c9a19447ee8795052207ac2819061026a27f403992fb0bbe102a059c009001600a201ac1c10d661ac4004800b1f4a07140c0817f1f8e03f409f813b040a2ed46168189006a031c7298e451506296a01ad11d0d661ac42e280b313521a0c3438035046507ae352885b1031000e97081d703d6397c7498e3b000638820f5d2e103d637a47338e431c5211d417a8a8083d715940f08dd71bb6000c6ea41e1819603b20ebce911d3a3894731823d1c7d0026004804f0d621acc2b781811dfa075c31b81c101fa463432b41d7809e1acc35881e10eaa075c0058fa5038a07ac31d86490c9a2dec7db89a9016507ae02786a5056614a42b780010ab6349c57441e1809e1acc358800b0b8e099a0ebc04f0d661ac4005800903023bf477b8205038206c2004c04f0002002417785af0429002602786b30d62002c00482e3021e07847ef4009809e1acc358800b00123f7c12780fd06d900260eb804f0ade1a94005800103d60024108885b0a210026352800883d71d5402786b30d62002c00081eb03d208643ca903118523c7a10cc11b0a3d07ae905909b034e147c3ca41d7809e15bc005800121a209542e391250c7a20ec42781ea8327390c14d8de8800b00140c94169800a1be2083c6a9056503e609a822315ba2992059ce951cc22a0c27c409d849605cc89e407f97421ad47ce407d9dde10e451d404f8382013c03f8167013a02cc07c807d0c0a041a03ec0f9001602cc369807f066a0274027816702e61aa418a807d038200047d281c50432041c304860d1a460204108844702220e9c0eb8eef04d605a210cc2e30c1e0bda0b4d2f513ed041e17182f681f302cc04e834b0002013c03f817301660efc2bf856b00161b4c19a807d038207ec1ec86030622247c312915d01024a0c09b863b076a4bfc29d82f881670704027807f02ce027427e86a9056602cc0d8817320dd02ce17782e302222344339858d04210276027887300fd00ee01d80371bb9) (ReplayFast.packedGroup 6 0xc42d585a726ce021c03b8ad5014e3942059c031010e120403b80750b56169c9b3801f01661edc00f807504c608ec043848100ee16ac2d3936703f601e409b92d4816707ec021408780ee01d42d585a726ce007c0fd8087070e010a043c08700ee01d42d5801f0b42000401887b715aa07b412e8c6104520912043c07700ea16ac2d39367003e000411d879b10224c6401880fd08261edc19f88a903da0f1a03bc0750b4e007c03b913d070e318a03bc075003e07ec30980770902029c8638087012d029e2d585a726ce21247d68075003e168409b881d0b6e264c131825d0cd201e47af81f8812f36d474c876d1d01021e9dd869e80f33cdc36e8f3e80ef01d42d585a726ce16840008fad109200c403b8c61012e021c03c8097000201dc63080f701fe01d405387630769029e01885ab0b4e4d9c4248fad0b4218940598343014d02ce31285ab0b4e4d9c00f85a10002031c0598a3f04523c1442e40b381661eca063c25d04fa02ce39581c90dfd01e62d3846b03f60e1c03c40a7947e1eca043d05f1ed62b3c45283fd010e08a43da40978b56169c9b38e51000201dc63085ab0b4e4d9c42485a1014e025c1a68ace812f16ac2d3936720be025a053c00103f209f411686050e722b3c1e540778b56169c9b3805700ee394404bc7630a4d01de00085ab0b4e005c02b81ed03d200c403a801f0f66097403b888d0f9d01e62ed8e6e80ef44ec244869e80eb025c8d5809720fa16ac2d3936700ea01e413e807700f201ec2d3801f000221dc2d593670b42148c2e1407780f2169c00f800100f621dc03a80770b564d9c48f86ff032e18f41614097807a16ac2d39367003e1684000817302d605842d480a701660fdc04b90a504b6036422d8889044a1a12053c16b02c216a40ba90390b56169c00f81fb001605cc1258387014d02ce0b0816b007a000405980c708b6046433540c78aa6112c8d940b382d605842d48001068602cc30284ae813b08ec04e910125fd02ce01e834303f23f0c3bf8024814f1f1c96a403b80762c9408b819281030e544a6401d8d661aa4040864f014e13dc00e80b300fa0972059c0a7017e020200ec63d05fe46fc00e81ce814f020432786b50d521acc328863d052600441c49191066600647ae91d5278218fc19782ff17fa3bfc00183151fc201f4053872f016636842ca8759050a200c4b488df136d02ce4c78a75152e251c55b8a6515162ae416584f50852412a053cda70165020635a86b3018e46445fe833506660cbc066808100fa44f40534081818e1ad43598080819b031c31e86b50d66033432b808181021252066c0c723220ccc17f86b51eba3bfc359856b0caa15cc03e872f1fc2264c6d08f8d07862d6a063c0c7020e0adc15e80cd0ad61cb40638107056e0ccc1ac40cd8d66020435986b50c7a195c95982ff05e6038c23580cd00fa308c1e5874a818f033435a86b30d5218f40e8807d0102036c07a891f0a22195c5de80e32566134c17f832f018e308c77a8a9481eb1acc040807d000618f418086b50d5215ac32a84651e5203e431e8295003218fc77a8b3712ce2d744da8af516be06cc5ad40db8d66020403e8003019a18f435a86a901ea15ac32a80f9176a0a5400c80db0c7e047c19c8ef50fb5047e38e833e81f30ccc17f82f308ca308c9358e950c361d2a07ac1fb0d66020403e80cd0d6a1aa431e81d1123e144432b8bbd08d6134c07192b3065e308c77a8ad505c62dc2071c333176a0dca066c671020e0d0c79b8f6f0d6a18f407180cd08ce416420386b31ed6195c2b981d10666144c03e8c2325f64b9c24c40cd9e6e3dbc199863d068619c408381d10a261acc32a8bbd1ed601f46118340818f06241de82da8167263c5448aa914c22a9409981a4814f1ecc4c78a89155229840d28aa4810315cc31e808118d60a5204fc63d01022ed42b986a903a2247c42581248103020400893b08103027c31e857303a2029c5de80810d6a2b9a053c63d05260ccc0838303057a1f9a04fc63d052615cc35481d1123e13dc18183370249020631e82930ae618f40e886d500060ccc03e82ff2632263c2b987630c7a0cbc18086b50d520c540e8809f09ee217487686c91e524d545ef8080813f2ef45448943155a2a8c21293311d12054c6f0408186163a2203ec00300fa0ccc050407d8c7a000c95740738ad610cc2d84071939e07d201ac0ad10dd00ce201839e801703f403440098002247a001c0030ca203f4004818c800701c4005800300661d546909204806701c401981c1001601e401a90ed0fe21a6409e8d2113661bfc8248275056e0aca01ac63d0016193c05f841b039e14b2001c07100160004892807300061fc42a885490b960eca001c003224a01c401980350012002c7d281c5010204d49708f7914b629ac0c480f900fa031a040c07301020f640388033038200d400480011f4a05343548167020e1814300822b002a09b458c81d50d16395c7198dd91082159406480ec8103000c8928071006600d4004800b1f4a071404081772142027c2558b24813f298425588d8810304d4970818914b624e452e8a6b14da031c391807d814e130a039c003224a01c401980350012002c7d281c50d961b4c0bc862b00e6432409a8f7909e24674690861f278a01f404092e1031229744158a6a8103461421e90d680e7)))) (q (q (q (ReplayFast.packedGroup 6 0x1ee42c8878711660b249e14093855e0e2c49389c70392024c4de89b9012f3e2c3dc82c913e9024e7f081c927120abc088860f090a0482043c9b5243a10644e38927037626442fd88e713020bbc37d899f13320b2c0428d5d0b224f0a042c9b5243a10644e3892711661e143c187170fee02144c888e70fc223d44c083cf05de3942042c927138e22cc3c087691382183c05d8085056613dc4cf810926f9021605d81c9010a267c173810f0611021605d860f124e22cc3c087690f9a3f844e0914703ba0a04042841709ba4732042c9b513820e2c84384b701070dd44df4081936a4e243328b7d138a0acc46184c1137e044c349407b837602bc03d93e71f2a47a435e870f13921ec486682ae80f7107c4da407980f23f546c5847d1b2501e66aa8d5b08de356203ac00b0421014e2b5885b0da900d6325863b249900be01a802f00161ffc1778035805e014c3159211005e014c31585ff0aaa406c01a800100ea46ac17292fb0c16428477a8a1a80eb014c01781c50fe5014e3128f11000201e403a8625000200bc0c88053207246aa03ac6250b4a167c01a8001086a166c03d806101b6198403a8f4e80f71894788800100f31d3408a407580c217242e684011fc6199c78f89d080c3105c78e8c8880ab1b9443740518956377423d8e6e806b01443b180550c4a00d418e805500a2167c0b581610f260674202846880ab014402a802f0d12185418e90390fe5015600086630d5e062c8d54051805e155402880550a1610c495c4055805e000409487f31e221d3401a405180a2332400c82591a410146000805100aa167c2d2862522f61abc159869b0a423eda02ac051005e4c7c315405180aa405c8d5404f9e1a475c31540358b4a002c08a859d130500b6568803512d5009613180808017007c0fd9073004a002c235802d1cde176c0dc823b25fe0144125871b009e47fa016c5a7070e00940168f111b6a007c74c8625001611ac2d385a10002184c0fd8de3227a194c43285b9010e38f2016c0250b4e007c1c38f2f024a083474c8d6f196e44f40308e088047008c449400b8b4e0e0c005802d0c0616ac3fd402d886a240c03c400b804a39bc0058de30b422df490e81c90c4a04840858111074e1f9473c8e8f08ee4dc2005c025003e184c0fd8051005a025c0058db51d3239bc5be86d70bba388a016c827003e013a012c5a70b5600b43b98025038201d40348481203d01d60e080fd0242044401d402580ea00942d3802d0ee616ac0f19287007501d6012801f0b4e00b43b985a10b56000403481110f3e078c796854f01264362012c5a7005a0e0c016848d003e00b40008f0509263c446a88fb31dd211ac2d387730b4207ec35c8025013e121c89d8f291e7a01d4059824d047605540718da880eb064c170402d805a01d40e481110242169c90e862500020f742ab8fe1038a2df41ba85011fb63d7c2c54075805a0dd409b402d8b5600b401dc91b106612ec2638b98805b002c08881210382065401685a10b4e000456785b9250e499483985ab0b223ba409282c90a9e196401d8b51174618bc4e2403b8b562bc4235800b0b4e168400f80010c26078c20c8435105613c424a8cf70076483a016c5a70b5600040348f0521da0f5a012c5ab0b420c4432688d0801700942d5807b001604dc03a846b003e07ec01685db0ec639d203ac0ff00ea03dc268820f05c6047408d85ab003e08ec1838083263100b601285ab00f604dc07f807501ee134410782e3023a046c005801f005a08ec1208307151a020e3488695046900b6012807b026e11ac2d081fb0bb61d8c6b4802d016501ee00f81fb0c263a640288d6f005a0fd2012c0750b4e007c0fd80010c26009474c805100f615346b7407b8b7216ec2de87411d02388c042820f0c7212240208af880a3027489e402580ea007c000802500a201ec00b91d7016a4e8420c90730222084c10782c9063a047417d8691028a051c98c825d016e0c2c2ae407b80a216ac00f800100f63edc369879f086a0e7463087fa80f7007c02785a10b56169c0288083094a036403a807b23ae180c107811d019a10140d18468819b007c7964083894a044400084590a9d01460888051003e03e4258407b801a0402028c0250c06105c0d384ad20ce2122012c5a7003e16840008051007a01ec47680250dbe450c2ab879f211648c40668434804b014403d8001007a23b400f808307fa0e743cf925b0049020e02880010b420e8c0c5908a80a301d42d385ab003e168400080ef179e287407a825d13262b3c028801707ce475a028c5a10002007c03a8c61073a014410782fb010649d407cc4350f3d03d62d385a1000202147f185d10fc6117c1f740ef8b56419489d40e3a41e0c2c14d8b2e81b70acc34d8778819b3f8c2008882818f000c05040b38002184c12285b90a89029e2088c08810f10442ad407980f2007c74685a70b4207ec00086131e220e1c8158db31bc211ac3298ca50a8616e42dd85bd0e6a156c73f8e1f0f7e4734266845d08a63a1203ccd6d003e3a342b281fb1cd601e411d92f50f560284683814d007a03bc6f0407983f61cca03bc04b11ca2ccc58b4075810e120403b80750b56169c9b3801f03f600c403c825d26322b5402140798062021c03b80750b56169c9b3801f014e44f43cd8811026e01e43db40a78166) (ReplayFast.packedGroup 6 0x45e0378e85235a39ac2b581170d0e431c08c8b6f1936360409981fb1cba0fac86f4119822e46b4735806f1d0a35b48638b6f0266397414c8e39019e0462099c78b0f7e007471c8cf5099a04cc61f8e1f239a39fa099c78f100a1acc1558e8c822f46b47358e4d1ada431c08b88aa80df01bc7448e87091615ac0998479027104ce2b5848b20ce393408b81331d1a04dc72e90df105e04e69cf8e6a826f15ac31d848b1c9a045c06c8cef114241946d986810006041c354905d0da204046e6909517ce16e43084117852e0a7408b8e38826b1acc72e4133803e028a08fc23b018d04661348e0680df1ac43b18e6b218e01ae9c88e7f1d1a16ec88e84cd21ee1e2c3cb83e100d601bc1e08db2822f007472e411381ce0a8414d8111803a38e2085c5830199040e01e81f281fb0c8497640a3814619248e040f781ee09fa07cc0b720d903de8bd852681eb0ae4929819f032e043c4188111001607ec2c281cd0ad616b409282730b5e1d8c628835d1aca394472383571c9d03be2c281cd09c21fea071c1bb015e431483d409d8aa21524066407f88660332012c0250625019613186f4804b15b47848013001a00942c1931f22f601fc066402580ca15b4784801307060e1c7888c470e4a1a1c06685510afe16040d6810704c620441e5802480cb15b404e8382809b00dc6198064805701341dc821b0055034620280d081b710ac4a140cd8b66002c2d640b78016049404980b58ad61d8c3de40b3825e00143ba82fc8127024c00f860500020664049859f00161814162827a812718140008092813f0d0c79b84db0c8e026c0af88fc813b1934051409780161c32049c67b1171021e34181070c92193c5f34083801618c2040c0970102020c0498981010e270432d8927136a09bc07b4083810e27040418080812f021c4e08081012e020e25e84b90106271204bc0810cea024c4c08bc9138e025c04389c10cb6222c4118787013a03bc4d6409d812e22cc4934093a0e626b404b8081010e270432d8093138a06fc25e867c8127020483989ad0dca025c04389c10cb6249c0dd835b0f02206c4da84bf0cfe1f340e480930776421c251899f0206484a049c081010e270483989ad013a26d425f8097124e06ec049899f05c635fa049c081010e27044da84bf0212024c90e409da0e626b404389c1012e0204372892703760d6c3c0881b138e241c4da4097812e038c4d6409781660202043c087135a036c04089b5012e27142638087135a1c244934097810e26b404b8080810f021c7b2899e810f021c07b8927136a020404b82d3265e2712043c927010219744da89c701de164c21589ad012e0b4c90689c48103027c1648081138e03d429289c905de0b9c1768981133e26644d687ed013a1e044e08769228e23ac05b8086813f02044e380f51392249c216809f016a478c333935726a626b40ee89910bf618cc7c7880d148e23d205ac9c9016a478c4d640b5933e042c04089c701ea249c05a8722813f03344d6898101f2272404089c701ea149406689ad013a27044938723096a027a043c081138e26f42fc80f5124e10b40de81090cbe0b443f68d5d010e1e041018ed4819b478c4e4408181023f049b68080816f2ea44c84081810203344de8603135a249c07a89c910b226d42148709259a02dc07e800b0d42260433382d1133d03f607e89b5010203344de8603135a249c4e480f522c2406c4c0899100be23ea07ec0f5135a249c04089b508524b3405b89c910b2129a040c9ad010202d64da80f5139212ec05a89c0810303344de8603135a249c07a89c905923da43c287eb136a10a425d8081138103364d689c901fa03341b8899f02170b2c4cc40cd81fa249c07a842307e626b4375852513923da421f93e70f0a1dec4da843507724c8406640fd924e03d44d68981136a02bc21186eb00be272c7d584bb01b6270207ac9c900f62712049c927083210c43e589bc810f249c4e386e9137a0cb49f3407b810e01ec4d6808585da4a74014407b80f6021c4c0809301ea26f407c808481eb01ec04989c1138e1ba449381bb010e260490e84190bf215f44cf82d125ae35749f387810406488203dc0871302487420c892716fa26d44de805f01ea26440e589ad11ae1c3c38a87b10f0601ec07cc2d7133101ee49381bb015e0d6c03d86bd207e270207acb7d137a26d40438981243a106407a80f7806226b207ac5fd124e017c3ab8905035e267a043cfe105de0bac4d680b5010e2df4154800b136a1b2c2698c471de9021e04382ef05d626b405a921d0392423c3b58436810f0bac4d6921d010e10da077c0e3136a271c49380ef06ca27140de86a281df26d44e3892705be0ba4913899f1302197402f82d5138a03bc41187490416077497d40ef8b26222c262928f137d038e0e3886281b70b2405a80b3139102d600086652712024c344863b07b2367a04bc9270222072404b8b7d137a26d429a80b500f6017c0908981091e002c97340cda11a264205ac2c905a623c44cf40b385b2266204bc81d138e249c16489b5085614ac26280828127249c4e382af071602740e4921d012610644c880870bf602b44de809707f502764e280b30fde1e1c49382af071602744de88590cca1ba41a8933b016e1a6443340b3924e27144da842d1186130404fc651137d027605789b91052)) (q (ReplayFast.packedGroup 6 0xc17187210e4e3d7c5e3411f9f5a18a2079d22b151e417c0f78f3680a312ac0288e708147002c05140f190f221dc46840ab8bd2178c76086d8813b28a416e8b9280ff002c91580f080a7014c005821f003e02ac08781c9038a4f2c76c826280a71a1c00590bf00a601fc21a40538002014a03fc0ab0bda098c12d86870ad6027403f93670d32442414340ab8006028405580250b2203ca055c01f023e02ac81581328157007c00080aa8267431c549411f823e2042079c0f30ad61a1c09986a700fd04ce09a826310221a1c37a90c9146a419c31c803702661fec2c1825f079504d62b586870d5201fa099c7a5006d03ce079801f00d21ac474d86b31cca29dc00180810142055a079c0690ade095c35280a30be2474415686b301e62a4456140f39cca39040348e730d623a6c12b829901e63a5c23c8003177609248808e2681e73a6c7398e651c82379c58180f2825f13c47f041198fa21c5c250818f030e030a08bc067005103ee21e80fa8227007c9734111886a042e481800681ff3eb425740fb930a001a07cc3250646263a022c31f008901ee0e2807a81ef17b452540f180160d3a019c587006503b6215852a81cb20dc8c440d58b8e035206ec4190791035e4218a1a819f2bac4a88afb210a2bf205ac12d14724422059c5ed0c5502ae4ca862c814f1f841e78b78812f016c0559052812b10f400340779206180c424841480d3311c2b883871e5e018e00186b319e60202021c61b1d223a542378e708083189404b403d92b2109c4ad402782ba257a010cb5308562582009c43b1dde001a008c0210476010401e80270022003c07d80ff023a004c19890ed006e29dc3e7932925ce098c12e8bff0d6a08843548fe1012a18e44ce86d300d219c417881fb042201dc13884a5072e186c0a584cd0165004e0108041007a004c0078a7704ba1ddc3e7808704c5008601e802104ba010c0338215041e161407f806311020b14513406380c6010c10a820f0b0a008401e800f001a07e4802809d0f9d018e021820f007a0084008800f16220a3c60481e700c5010e0218247001a07f401e802104ba299c00880a7019d010e01e80210082035c05a8043059e3d9416d40b5804200f40088bff016a010477a80dd10da3fba06ec0b50082485c06b929d0d15035e05a804125ce004401e80410042010c06b8bff2009035e8f1890c816b00f4010825d0082003405a8a67022a305a067c00d0082032c2da900526dd032e07c8114816b00f401080b504c61a04083402181960104064801f11821a7c01040cb8192019c05140c980824b9c1238215143502ce51e92d31c6e39b434e8c4a80ef4b4c6b48e751cd2159403b4095820e1a3404a406f85b22bfa035c0f71dc1019e005821480c7155c590404d8b461382025c6050c02180c58992a480932c3420e8b89083e25da023c46b07090116097876e806f15ac066402b93f6284450288ff1419001e003806b009201ac6f080cf006e121c74280cb08d600ac745856122ee00ac50c4037800e012c015806b1bc23a1c50c80371d1211ec02489fe806f3a1c0158e8b1ada0f3c0358de11432158406785730d6a3b9c72e82a10f4236cc026815103b1001e025802b1d16033c2b9806b1bc23a1c6398e3901920a6c01b8e07039a01bc6b68a1900c60f3c68e885f08e2218439a873d1d0a39dc78b87610e063b9c31d858f24562a3c36180671b66156c13282a5000e011c02281b5012205442dc821d05120a2c34780b280df11ac031c02b1d1601ac6f08a19230500de71c802b1d163a1c01b83cf1ad900de0358de1053600ac745803704023d6c39e8703068e35b2025c04b03f600ac74580cf0ae601ac6f08e87006e15846b680631cba0a847ad873d0e061b0c0ec8ee70c89018e0fd802b1d1601ac6f08e87003a38e48c1847b0d6a3a22025c1fb00563a2c067806b1bc211ac2438e85019615848c180d722ed012600e82a0805701ac6f0802b213a3932015c0cf00d6378474382c902261a1c6b6883f022200ac7168e7706d2012c0248c7b01ea01bc00f834f1c723a34064856501ba076c07680630e6a1cf4376871f011603c46d9847b233a3a2206ec0cf0476437c97a87ab1cba143401f816f1e4101266b6802b022201ac6f081131c0e066c746801f0ff900ae0888e8700d637840678d6d0d0e044c2b981fb041a002c7038049009a0d1c0cd86fd1d1a1bbc7b886a5021639dc7ac802b092e3a1431d84871f761ac42328461028603740724111819e35b434385731d0e0ee406685831ced033e0358de11cd62b8486380cf0af21b3c06bc1110541033e743806b1bc235b48638ae11cd609a43678e071c7201bc726829f027501be31e81cd0ad61a1c10680531fd901ae3b1806f143201ac73592ed0e6e08ec06790df25ea1eac5b48e5c819f01ac735806f25da286464d80cf1c720a6409a40cf822e01ac735806f25da286439b823b1d162dbc3c686f30ac2035c067831b1c0e3db4309875c822f01ac735806f25da286439b823b131901ae0378e87022e39ac976847908de3a24742806b022e3a1c73584790d623a2208bc46b265501be743806f1d0a045c237846d023239aa08bc1171d1204cc72681371d0e04e47358d6d02770f144554139822e046209bc29d0d6a3972099c1171d1215ac24886870662033208cd1a71d11) (ReplayFast.packedGroup 6 0x13c77a4039803e00e451a862b00ea01a400f80390d7200042b58f0322ba1ef203ac01f007228d400a862a80d3007c01c8a35001618aa01cc06900ce00e2034c0390d52000c8d5801f00ee01d41718ad88073000c8d580a100d20ce404c801f00fa005401c808a8133000c8d5825300d2045401f93970002007c1c285730ca226543268dc701e2041a034c01f0d5201a4038408ba2aa09b2034d01b002a02da01dc031167e0076003801d00760b9c016806901070dd40e4809f1fc1007600e8b6080770074003803b08622d8201dc10f201e044200ec0070106022c21f882b09e20d44016801f000200ec00180990c0a265451a801d01362bda04cc525093a0acc207869711c500ee045843f0a4a19c401d408b86a200b400382c905b6022c9f14083803e000404588b880d30dd4210402d814e000c04180990156106445d880706a2035418a80f30efa3e3c005801f005a097410b80df14921f24565402d862a22ec403835101aa0cfc76d8069102e00b441584f1003a05644714069900e0d4476d88bb01aa002c00f8a4901c201a44b34099814246ac00f800b22aa000403a806705c64a6c38040838016007c04c932704c6020c31586b90c06185408880750a624af40904099900e03bc00f80b325c222ec07490fb19be026405040f386aa0d4c0dd896c816703a404488bb100e25045508a550dca02cc83f40ef86a2000c19340e9900e0d4400581fb0c26000c1938e650ac236b40748ca50a7e184c3294099803e026435c40e9803e399a034c1bb00d221bc06186e50e2a26ec3c1875a81c32504550806900a9037e00f800b0fe50376005801f22a9036e00f862a81b3007c3f940d7803e18c206ac2db0592019a066c2c912ba1eda05ec01f00163e62059c4190157007c04140a7803e01de005901a803f018c0538419003e01dc9d680a780c617b401480fd000d01a605680af1599007e00f806900c62632034c01f014e17942f5806300d1029e031821480d303cc0348114807b00f4214842b1651028e001811d017902760248006812f181407784fd1b3a406a02cc2b5174900d6631913c8033199401a40179dea3ee4269400d8002003400b80191092016204ac0230249023e6e683b2804715ac343801500020334513927d0b060dd4009843d0045023605785f91f0e418a029d1ab019501060008f03071d00560318014806f007c00ac041000218b42ff8601002a00da020c08b00821aa4029808b001615ac01287bc8117189c312800100160664049874d1e32009408a406d839201b2042cdcd020d01ee5e6908e80df037406c40638006018c03d856f00de17c40e286b301423ea404280d5061a36b476d839101ad021603786b3038a02848e880070af62ab406d8a9280df01bc051806f04ae41ac2ba821080df022c0e485e1011607141ba80f7014202ac1568bd1000210dc0478fe1010a0b9c3ae808d1b9a1adc35580df00de06a497d408f81160dd407b80ab06d901be0828db51b5a36e4037930c811702ac03dc43d000e02ac4c2406f879e354a026c2ef055e4e2400193c30c76193c0268bbd1e1a3d7c092404596b601bc5c8809501662d2c3748971085607140408045154a04bc0704045812a01bc059807b038a02045c88b930b262d2c4b881bb08561ba404e808b05920b8c1ad8c071aba2bfc591877d17021b042fd877115a601148178b3881170254059807b17262d2c57f82d91ca212fc40e8b8a80f72bfc04e80950df62c8c7f084f100de487c03d82ef0cea02cc5a5897103762e4421586e90a4a23cc165832506b6025c72887810f0a1da439487171ef603a4045808f0de21f54265914703ba44240538ad2816741cc04e409580de2e4404a8b8e80df01bc45d809c80df02748398b4b12e22e4c0598b8f00de4cba059c09d20e62d2c5c986e500160714089810b01664d3c57f926325060b649b88ef502063922085c081169625c404e800b0215044e04e89710016044a085caa511de02bc0854113883e042e9a78b80813b28a45ad809d00be25c204ecb5b013a042c5c78123022625c48f18b4b026623ec0498ad2826702748f18b4b12e228a425d809317162b4c15787e124561c449ab8b2282472e3c5ad8b91012b109c04a410b96b60274514921d23c601ec4b88419169606d40858b91086e165c47386e915a641a430780bb22122a940ee90790e8e048c974410b813a478c5a589711452024c5be8ad317021d5c0f28b22813b28a45c9810b12e204cc0038b5b00be04d45c78431170202bc0188b4b013a47a209ac9710dc606f4263852f0fde1e1c018934d169504ce4b881331702107c5ad413382162df4089c41909da2c9a085c10b17b24eb4085ca2902162d2c57f932903a62a92085c971012a071404081b517262e443708bbf145202748af91f50bf62e04569910916b6077402f8746820702ac3188001086a02ac31585ff0c0225f480d81c900623f842478121257a01d43dd4101a43a042a06ccd851d8e0f3c1e640ab8006018e05585ed01421ac403140d79ace39941e78e60815717b406c80d70c46007c08e80030236040c0188001064e040408980ab0d5a087a089cdad11a608ba080c0d701fb177c03a40d98642044a068cf5f093e040406c80d081af007c07e921d003e0474001811b020617b476d81331316035c0034133803e))) (q (q (ReplayFast.packedGroup 6 0xb2400980070e860c948d4835280270ba4045832f14623afc14c8ea9130e35da008c009000200340738b6312ce2d9400882e905be426429b8a1b1636106421b8f751596140405a4011838a0724009812f0021004e0408131211e2d7a008c00701022d8c4b389790dd22cf2006c0010012487420c8fe1091e00c4047869f001a1764242887f01ba3eda006c009243a3f842478419011e1a7c0e491690066102406d4009801200340e481c500364872004c00d006220740e48fe1024e25748b4848f021a363c00480cd0d16002c77a400d839221240e28375093e03240008a268013045403580f5005a011c0f8400780122d4c00881c91fc245a490e84f116921064003908f169d001e59f8005169a0e344b080af000e284c02f8011038a02043a18f950e1e1ec41fd86c70e261e8c09884d502d2042424d8b15206e15f42cc8b548013000459f80071426165c3098005169a2d542da84bf1d2d001e00881c5010200145a6800d16aa196c4b08375008a12e459f80071512024400480a700164d3c5648b49015a0e3420f8676801300440e2808112c2001c5448091000a2d341ba8045167e1d0c0068b5511962d4c01088e90b2612e432d8821103e1c5c08c87f70182030c22284431e6a186402d805d01521bdc2fa85f70bae1cc2003c00500222cfc0e48009014e00840038437211e202a004c005169a2cfc0068b55159200245a9802106dd00260028b4d00220dd40228b3f001a2d5425c81c50102002c9a7807501562d249418aed08320e340758af31bbe0b8c004400d967e004400281c91fc20bbc6238013023e003446a87c6801b0bbc00680138b460ac2006c011000a15f47f08c4705de072408f80ff001a1f1a002c011000a15f400b8b3f000a19c4008896116aa0d0c89391e1002607747b58ac916fa02b496c8b52802f001400880832439004e00889610026027c4b28b3e800b000c0028b53002200a4005926301b5001630980050027008459f4005802200e4022889f010204c43a1896100262b240568b15068a00045aa86e1167e164c38c92d9098a203c40a881b000a0a9c8ee4013807e004c0088029014e2d4c4b08b3f004200ac00b8b550dc2164c0468b490176012200bc0a7167e00840038041086d004e00883d5002601ec5a7401380220dd401480a7009a2afc015808112c2005c3a18b49015e030c0488a8901122c540228013008501360158011005202ec59f804116aa00fc024c375169e00440e4846900da0114262804900262a2440e8063072a0c146d3404981021d0c58a8043965a3d8c57640418c1e442409682ef0e8900fe6488010802f00e40228b530e26206c0148b15002e01345aa865d167e13142c9867880730dd4008402b838a0042014c00105e22074008401982920452008c00116a2258459f8b55098e1b8c00c8a1300be272c0088b49004f180c01e401981f625845a88b3f16aa131c21491b50fd21c540de81110c06029c56480ad0186000c040809100ea2a22008c96116a22cfc2638429236a1fa438a81bd018a02b456486e313962d240088b52802f2d4c370800116a9004e19990c280230f4c1c580388013045c1c08f5f0662019c04381f48003194432780b30002002404c80110d7201c434b85830032190c021848123360192008c00900821a0404280110025002600480010166026400b86a900ca00fc02840178002026435c80110082005c34180850025005e0048124802300047f04009808200040598fe10ec6025c00486830466004435c8697223a010a008c6510d0601dc04280110145002632880010ec602cc32493c31fa6010a000c6490c9e000400b80090d4e1ac435a80b30c92193c3288003086e014c01385bf071e311c15986651d7e3eb4217806909ee23dc4248f5f14163f4c30a863f061e181c20b91cd04862bd413081b715322a6c53e8463131d009e3538017086e014c1c78c470d6a002475f85bf09ee1924327842f024a081c0148a0b017a00aa00bc0170d4e01cc35a80090d6201bc7788b62802f002435386b10d6a13c43288003002e13dc15985bf071e19942178c47243a23dc7af80c7019e2d8c00380271d61005e324864f009e0272004c6490c9e005c004804f0092026a00bc6b50d4e16fc1af86a70b7e049435385bf09ee1ad432880031dfe3d7c6238fad061e1a9c15986650cc60e3c2df86510006103c03e8016818f18fc6c140bd89ee0acc0a0822700d10106324864f000300240208000816719440224001803e0002050c01f0ab1027e21880bc80db07140364047803e406a01fc03f008d01d60058074813710dc0034099916a025e00f80fa807b007c01b862a807310f489740278072009c01e84270596258a01cc42b007101f6324864f00a601f407286af1de901e603c820903fe283a047c613007600bc10f408b8062489a000c0011b8d02160008084810f000404b407d8002023a026c001009901de000808680eb00043854071800215a2034c0011d81014e0008dcc809f00045de401b803e269c049801f0aaa00940058115104a032c78c8667003500e65b18809085a0b2c58f402f805a2d8a00ac02f007200548ce800b0006014a017c0d7018e036401c853106c6007c01780032356013c28490a11992406c9938071022a461c3dd404f8072036428490a1000646ac00f8a49005a) (ReplayFast.packedGroup 4 0x4440008037007a498c10f81030c02035c20c80a50039000e00780030032002c004811113f204a40a4801100c20032008c00b00220064023922a8023006402b800b0292032a004c0090249003e001800b003202e408040038022003c001800b016e004c03f8f1924561064012869f0075004e007801106260452006c419001900460508002801f000c0508011001e009400183fd08321a7c04740118006180c42b400f89da000e2ee8003002a007c12e81168007000c01180310016007c2ee801504ba003c1ea80d70832004405f80db157a4bec49689e1020a276c4ea80f901c5004606b84190062002c00f85dd002a0974164800f01b6181402592fb125a274c08289db146602c402a400f802a007c98c800f04761c9c877400f801e005400f9318801f003c8ef823b002a007c06d8025006a000c76d400f8476002c44e823b234a43bc20c80151b56354c6d88db501260ee4047400d9dea00ea005c00b0422035c309802f04d6488c01e40058022000400681c50102002408d80630592039c0e483751fc2487421b908f06ee4cac02284f108320fcc34f840307fa101424280d101a60bec15f800f0256052c0c28699074a0acc79b86590026254c5828b0715b606d42c986e1098a47740768a0710420014394808b02b63fec76b8edc8027)) (q (ReplayFast.packedGroup 2 0x311c04a800106ea0cc490e8fe10a620484086901f06ea1404837851d1f661bfc0928001083207140fc800f074a3f4477a8003001a002c6ed400d881e4e6c0064003800601e445e400f834e0162006ca0d12fe0c7c4fd400b8102243c022400380062d8a004c003086d001e07d80038062009c00380030016) (ReplayFast.packedGroup 0 0x7000a3f8435a8001243a3f8428085310012407c3b540019fc2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27082 : (runProg 6 (evenMask 217) (s27082,get4 s27082 0) p27082).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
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
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  intro h18 h24 h38 h68 h72 h76 h82 h88 h90 h100 h102 h108 h122 h126 h128
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s27082 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u18 Z974 18),(R Z5231 u90 90),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2007,(R (R Z6046 u24 24) u88 88),Z2007,Z2007⟩,⟨(R u127 Z2837 127),(R (R Z7308 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4270,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1181,Z5356,Z1181,Z1181⟩,⟨(R Z2162 u58 58),(R (R (R Z6384 u24 24) u88 88) u108 108),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u122 Z3099 122),(R (R (R Z7541 u24 24) u88 88) u108 108),(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R Z510 u90 90),Z4634,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1479,(R (R (R Z5554 u38 38) u90 90) u102 102),Z1479,Z1479⟩,⟨(R u126 Z2377 126),(R Z6582 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3353⟩,⟨⟨Z722,(R (R Z5064 u38 38) u102 102),Z722,Z722⟩,⟨(R Z1737 u38 38),(R (R Z5789 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2622 113),(R Z6826 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1051,(R Z5273 u100 100),Z1051,Z1051⟩,⟨Z2038,Z6139,Z2038,Z2038⟩,⟨Z2886,(R (R Z7405 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4394 u90 90),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u18 Z1305 18),(R Z5380 u100 100),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2212,Z6428,Z2212,Z2212⟩,⟨(R u127 Z3165 127),Z7567,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z4716,(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1508,(R Z5615 u100 100),Z1508,Z1508⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6634 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3420⟩,⟨⟨(R u79 Z748 79),Z5127,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1813 u100 100),(R (R Z5811 u38 38) u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2680,Z6936,Z2680,Z2680⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4014 u38 38) u72 72) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u18 Z1083 18),Z5299,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2084,Z6256,Z2084,Z2084⟩,⟨(R u113 Z2953 113),(R (R Z7498 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z376 u24 24),Z4498,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1389,Z5412,Z1389,Z1389⟩,⟨Z2253,Z6500,Z2253,Z2253⟩,⟨(R u63 Z3238 63),Z7694,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4789 u72 72) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5710 u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2515 49),(R Z6678 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3498⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5159 u38 38) u102 102),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1831,(R Z5971 u68 68),Z1831,Z1831⟩,⟨(R u113 Z2727 113),(R Z6987 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3699⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4174,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1127 u82 82),(R (R (R Z5331 u38 38) u90 90) u102 102),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2130,(R (R Z6359 u24 24) u88 88),Z2130,Z2130⟩,⟨(R u127 Z3045 127),(R (R (R Z7517 u24 24) u88 88) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4564 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1427,(R (R Z5522 u90 90) u100 100),Z1427,Z1427⟩,⟨Z2338,Z6543,Z2338,Z2338⟩,(R u63 Z3269 63)⟩,⟨⟨Z702,(R (R (R Z4850 u38 38) u72 72) u102 102),Z702,Z702⟩,⟨(R Z1655 u128 128),(R (R (R Z5757 u38 38) u100 100) u102 102),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6776 u68 68),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3553⟩,⟨⟨Z935,Z5200,Z935,Z935⟩,⟨(R Z1896 u38 38),(R Z5998 u68 68),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2779 u38 38) u62 62),(R (R Z7088 u24 24) u88 88),(R (R Z2779 u38 38) u62 62),(R (R Z2779 u38 38) u62 62)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3817,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 Z986 18),Z5243,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2016,Z6060,Z2016,Z2016⟩,⟨(R u127 Z2847 127),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z247,Z4282,Z247,Z247⟩,⟨(R Z1256 u17 17),(R (R Z5364 u38 38) u102 102),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2171,(R (R Z6392 u24 24) u88 88),Z2171,Z2171⟩,⟨(R (R Z3122 u108 108) u128 128),(R (R Z7548 u24 24) u88 88),(R (R Z3122 u108 108) u128 128),(R (R Z3122 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z531 15),Z4658,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1492,(R Z5566 u90 90),Z1492,Z1492⟩,⟨(R u126 Z2386 126),Z6590,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3375⟩,⟨⟨(R u15 Z728 15),Z5076,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1763 u102 102),(R (R Z5793 u38 38) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2633 113),(R Z6836 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1059,(R (R Z5278 u38 38) u102 102),Z1059,Z1059⟩,⟨Z2048,Z6148,Z2048,Z2048⟩,⟨(R Z2906 u128 128),(R (R Z7409 u24 24) u88 88),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u15 Z302 15),Z4426,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1355,(R (R Z5385 u38 38) u102 102),Z1355,Z1355⟩,⟨Z2235,Z6443,Z2235,Z2235⟩,⟨(R u126 (R u122 Z3210 122) 126),(R Z7624 u108 108),(R u126 (R u122 Z3210 122) 126),(R u126 (R u122 Z3210 122) 126)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z4768 u72 72),(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1517,Z5647,Z1517,Z1517⟩,⟨Z2476,Z6643,Z2476,Z2476⟩,Z3456⟩,⟨⟨(R u79 Z752 79),Z5135,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1819,Z5824,Z1819,Z1819⟩,⟨Z2688,(R (R Z6946 u24 24) u88 88),Z2688,Z2688⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4030 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u18 Z1093 18),Z5308,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2096,(R Z6276 u108 108),Z2096,Z2096⟩,⟨(R u126 (R u122 Z2992 122) 126),(R (R Z7503 u24 24) u88 88),(R u126 (R u122 Z2992 122) 126),(R u126 (R u122 Z2992 122) 126)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4518 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1394,(R (R Z5455 u38 38) u102 102),Z1394,Z1394⟩,⟨(R Z2264 u12 12),(R Z6514 u108 108),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u63 Z3247 63),(R Z7723 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4795 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5717 u38 38) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2526 113),Z6691,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3515⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5163 u38 38) u102 102),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1835,(R Z5978 u68 68),Z1835,Z1835⟩,⟨(R u113 Z2738 113),Z7007,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3708⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4202,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1142,(R Z5335 u90 90),Z1142,Z1142⟩,⟨Z2135,(R (R Z6364 u24 24) u88 88),Z2135,Z2135⟩,⟨(R u127 Z3056 127),(R (R Z7522 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z465,(R Z4574 u100 100),Z465,Z465⟩,⟨(R u76 Z1437 76),(R Z5529 u90 90),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2343,(R Z6551 u108 108),Z2343,Z2343⟩,(R u63 Z3273 63)⟩,⟨⟨Z706,(R (R Z4861 u72 72) u100 100),Z706,Z706⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5764 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2568 113),(R (R (R Z6796 u24 24) u68 68) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3575⟩,⟨⟨Z949,Z5204,Z949,Z949⟩,⟨(R Z1918 u102 102),(R Z6004 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u126 Z2790 126),(R (R Z7093 u24 24) u88 88),(R u126 Z2790 126),(R u126 Z2790 126)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z5258 u100 100),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z2025,(R Z6084 u108 108),Z2025,Z2025⟩,⟨Z2855,Z7359,Z2855,Z2855⟩⟩,⟨⟨Z261,Z4302,Z261,Z261⟩,⟨(R Z1283 u90 90),Z5371,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u122 Z2181 122),Z6406,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u63 Z3140 63),(R (R Z7553 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4678,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1497,(R (R Z5589 u38 38) u102 102),Z1497,Z1497⟩,⟨(R Z2396 u102 102),Z6608,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3393⟩,⟨⟨(R u15 Z739 15),(R (R Z5093 u38 38) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1786,(R (R Z5799 u38 38) u102 102),Z1786,Z1786⟩,⟨Z2647,(R (R Z6864 u68 68) u108 108),Z2647,Z2647⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1070,(R (R Z5282 u38 38) u102 102),Z1070,Z1070⟩,⟨Z2064,Z6156,Z2064,Z2064⟩,⟨(R (R Z2911 u88 88) u128 128),(R Z7481 u108 108),(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩,⟨⟨(R u15 Z320 15),Z4446,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1366,Z5393,Z1366,Z1366⟩,⟨(R Z2240 u108 108),Z6464,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u126 (R u122 Z3220 122) 126),Z7641,(R u126 (R u122 Z3220 122) 126),(R u126 (R u122 Z3220 122) 126)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4777 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1534,Z5658,Z1534,Z1534⟩,⟨Z2495,Z6659,Z2495,Z2495⟩,Z3464⟩,⟨⟨(R u79 Z757 79),Z5144,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1823,Z5853,Z1823,Z1823⟩,⟨(R Z2696 u100 100),(R (R Z6950 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4126,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1100 u24 24),Z5315,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2107,Z6298,Z2107,Z2107⟩,⟨(R u126 (R u122 Z3003 122) 126),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u126 (R u122 Z3003 122) 126),(R u126 (R u122 Z3003 122) 126)⟩⟩,⟨⟨(R u1 Z426 1),Z4530,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1399,(R Z5469 u100 100),Z1399,Z1399⟩,⟨Z2303,Z6520,Z2303,Z2303⟩,⟨(R u127 Z3256 127),(R Z7749 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z688,(R (R (R Z4816 u72 72) u90 90) u100 100),Z688,Z688⟩,⟨Z1606,(R (R Z5721 u38 38) u102 102),Z1606,Z1606⟩,⟨(R u113 Z2530 113),(R Z6713 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3525⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5185,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1839,(R Z5986 u68 68),Z1839,Z1839⟩,⟨(R u113 Z2745 113),(R Z7029 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4216 u100 100),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1167,(R (R Z5343 u38 38) u102 102),Z1167,Z1167⟩,⟨Z2140,(R (R Z6372 u24 24) u88 88),Z2140,Z2140⟩,⟨(R u127 Z3063 127),(R (R Z7527 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4590 u38 38) u102 102),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1442 u90 90),(R Z5538 u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2348,Z6558,Z2348,Z2348⟩,Z3319⟩,⟨⟨Z712,(R (R (R Z4869 u38 38) u72 72) u102 102),Z712,Z712⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5772 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2573 113),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3589⟩,⟨⟨Z964,(R (R Z5213 u38 38) u102 102),Z964,Z964⟩,⟨Z1923,(R Z6015 u68 68),Z1923,Z1923⟩,⟨(R Z2802 u102 102),(R Z7123 u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1025,Z5266,Z1025,Z1025⟩,⟨Z2030,Z6128,Z2030,Z2030⟩,⟨(R Z2882 u24 24),(R (R Z7399 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z290,(R Z4378 u90 90),Z290,Z290⟩,⟨(R u18 Z1293 18),(R Z5376 u100 100),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2191,Z6412,Z2191,Z2191⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R (R Z7559 u24 24) u88 88) u108 108),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4694,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1502,Z5606,Z1502,Z1502⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6616,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3399⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5106 u38 38) u90 90) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1791,(R (R Z5805 u38 38) u102 102),Z1791,Z1791⟩,⟨Z2667,Z6894,Z2667,Z2667⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3994 u72 72) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1075,Z5294,Z1075,Z1075⟩,⟨(R (R Z2080 u72 72) u102 102),Z6164,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R (R Z7494 u24 24) u88 88),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4476 u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1375,Z5399,Z1375,Z1375⟩,⟨Z2245,Z6488,Z2245,Z2245⟩,⟨(R (R u126 Z3227 126) u128 128),(R Z7679 u108 108),(R (R u126 Z3227 126) u128 128),(R (R u126 Z3227 126) u128 128)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4785 u72 72) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u126 Z1541 126),(R (R Z5673 u38 38) u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u49 Z2509 49),Z6667,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3491⟩,⟨⟨(R u15 Z762 15),(R Z5151 u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1827,(R Z5959 u68 68),Z1827,Z1827⟩,⟨Z2700,(R (R Z6956 u24 24) u88 88),Z2700,Z2700⟩,Z3688⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4154 u38 38) u102 102),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5327 u90 90),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2112,(R (R Z6350 u24 24) u88 88),Z2112,Z2112⟩,⟨Z3018,(R (R Z7512 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z441 65),Z4546,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,(R (R Z5511 u90 90) u100 100),Z1407,Z1407⟩,⟨Z2327,Z6535,Z2327,Z2327⟩,⟨(R u127 Z3260 127),(R Z7777 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z692,(R Z4834 u72 72),Z692,Z692⟩,⟨(R Z1630 u24 24),(R (R (R Z5753 u38 38) u100 100) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2537 113),(R Z6742 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3538⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z5196,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1886,(R Z5992 u68 68),Z1886,Z1886⟩,⟨(R (R Z2774 u38 38) u62 62),(R (R Z7083 u24 24) u88 88),(R (R Z2774 u38 38) u62 62),(R (R Z2774 u38 38) u62 62)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4242,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1176 u88 88),Z5350,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2147,(R (R Z6379 u24 24) u88 88),Z2147,Z2147⟩,⟨(R Z3092 u58 58),(R (R (R Z7534 u24 24) u88 88) u108 108),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨Z492,(R (R Z4606 u38 38) u102 102),Z492,Z492⟩,⟨Z1465,(R (R Z5545 u90 90) u100 100),Z1465,Z1465⟩,⟨Z2361,Z6564,Z2361,Z2361⟩,Z3327⟩,⟨⟨Z718,Z5057,Z718,Z718⟩,⟨Z1726,(R Z5777 u100 100),Z1726,Z1726⟩,⟨(R u49 Z2598 49),(R Z6818 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3602⟩,⟨⟨Z969,(R Z5224 u90 90),Z969,Z969⟩,⟨Z2001,(R Z6022 u68 68),Z2001,Z2001⟩,⟨(R u63 Z2814 63),Z7154,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3811,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z980,Z5236,Z980,Z980⟩,⟨Z2009,(R (R Z6047 u24 24) u88 88),Z2009,Z2009⟩,⟨(R u127 Z2840 127),(R (R Z7309 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4274 u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1236,Z5358,Z1236,Z1236⟩,⟨(R u122 Z2168 122),(R (R Z6387 u24 24) u88 88),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u122 Z3101 122),(R (R Z7544 u24 24) u88 88),(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨Z512,Z4638,Z512,Z512⟩,⟨Z1480,(R (R (R Z5555 u38 38) u90 90) u102 102),Z1480,Z1480⟩,⟨Z2378,(R Z6583 u108 108),Z2378,Z2378⟩,Z3357⟩,⟨⟨Z723,Z5067,Z723,Z723⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5790 u38 38) u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2623 113),(R Z6829 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1052,(R Z5274 u100 100),Z1052,Z1052⟩,⟨Z2039,Z6140,Z2039,Z2039⟩,⟨Z2888,(R (R (R Z7406 u24 24) u88 88) u108 108),Z2888,Z2888⟩⟩,⟨⟨(R Z298 u102 102),(R Z4406 u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1311 u58 58),(R (R Z5382 u38 38) u102 102),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2214,(R Z6432 u108 108),Z2214,Z2214⟩,⟨(R u127 Z3166 127),Z7581,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4756 u72 72),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1511,(R (R Z5618 u38 38) u102 102),Z1511,Z1511⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6635 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3451⟩,⟨⟨(R u79 Z749 79),(R Z5128 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1814 u100 100),(R (R Z5812 u38 38) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2682,Z6937,Z2682,Z2682⟩,Z3654⟩⟩,⟨⟨⟨Z88,(R Z4018 u72 72),Z88,Z88⟩,⟨Z1084,Z5300,Z1084,Z1084⟩,⟨Z2086,Z6260,Z2086,Z2086⟩,⟨(R u113 Z2955 113),(R (R Z7499 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z377 u24 24),Z4502,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1390,Z5413,Z1390,Z1390⟩,⟨Z2254,Z6503,Z2254,Z2254⟩,⟨(R u63 Z3241 63),(R Z7713 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4790 u38 38) u72 72) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5713 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),(R Z6679 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3505⟩,⟨⟨(R u79 Z787 79),(R (R Z5160 u38 38) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1832,(R (R (R Z5974 u24 24) u68 68) u88 88),Z1832,Z1832⟩,⟨(R u113 Z2731 113),Z6990,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3701⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4176,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z5332 u90 90),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2131,(R (R Z6360 u24 24) u88 88),Z2131,Z2131⟩,⟨(R u127 Z3049 127),(R (R Z7518 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4566 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1428 76),(R (R (R Z5523 u38 38) u90 90) u102 102),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2339,Z6544,Z2339,Z2339⟩,(R u63 Z3270 63)⟩,⟨⟨Z703,(R Z4855 u72 72),Z703,Z703⟩,⟨(R (R Z1656 u88 88) u128 128),(R (R (R Z5758 u38 38) u100 100) u102 102),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u49 Z2547 49),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3557⟩,⟨⟨(R Z940 u17 17),Z5201,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1897,(R Z5999 u68 68),Z1897,Z1897⟩,⟨(R u126 Z2781 126),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u126 Z2781 126),(R u126 Z2781 126)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3823,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z995 u24 24),Z5245,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2019,Z6062,Z2019,Z2019⟩,⟨(R u127 Z2849 127),(R (R Z7317 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z249,Z4286,Z249,Z249⟩,⟨(R Z1259 u17 17),Z5366,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u122 Z2172 122),(R (R Z6394 u24 24) u88 88),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z3124,(R (R Z7549 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4660,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1494,(R Z5567 u90 90),Z1494,Z1494⟩,⟨Z2387,Z6596,Z2387,Z2387⟩,Z3378⟩,⟨⟨(R u15 Z730 15),Z5077,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1765,(R (R Z5796 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2634 113),(R Z6842 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1064,(R (R Z5279 u38 38) u102 102),Z1064,Z1064⟩,⟨Z2049,(R Z6151 u108 108),Z2049,Z2049⟩,⟨(R (R Z2907 u88 88) u128 128),Z7442,(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4432 u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1356,(R (R Z5386 u38 38) u102 102),Z1356,Z1356⟩,⟨(R Z2236 u108 108),Z6444,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u126 Z3211 126),Z7633,(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨Z618,(R (R Z4774 u72 72) u100 100),Z618,Z618⟩,⟨(R Z1525 u62 62),(R Z5653 u100 100),(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨Z2477,Z6647,Z2477,Z2477⟩,Z3458⟩,⟨⟨(R u79 Z753 79),(R Z5138 u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1820,Z5839,Z1820,Z1820⟩,⟨Z2691,(R (R Z6947 u24 24) u88 88),Z2691,Z2691⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4034 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u18 Z1094 18),Z5310,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2099,Z6288,Z2099,Z2099⟩,⟨(R u122 Z2994 122),(R (R Z7504 u24 24) u88 88),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4519 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1395,(R (R (R Z5464 u38 38) u100 100) u102 102),Z1395,Z1395⟩,⟨(R Z2265 u12 12),(R Z6515 u108 108),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u127 Z3253 127),(R Z7724 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z669,(R Z4796 u72 72),Z669,Z669⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5718 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),Z6695,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3517⟩,⟨⟨(R u79 Z794 79),Z5173,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1836,(R Z5979 u68 68),Z1836,Z1836⟩,⟨(R u113 Z2739 113),Z7018,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3716⟩⟩,⟨⟨⟨Z194,Z4206,Z194,Z194⟩,⟨(R Z1151 u24 24),(R Z5336 u90 90),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2136,(R (R Z6366 u24 24) u88 88),Z2136,Z2136⟩,⟨(R u127 Z3057 127),(R (R Z7524 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z478,(R Z4576 u100 100),Z478,Z478⟩,⟨Z1438,(R (R Z5532 u90 90) u100 100),Z1438,Z1438⟩,⟨Z2344,(R Z6552 u108 108),Z2344,Z2344⟩,(R u63 Z3274 63)⟩,⟨⟨Z708,(R (R Z4864 u72 72) u100 100),Z708,Z708⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5768 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u122 (R u113 Z2569 113) 122),(R (R (R Z6797 u24 24) u68 68) u88 88),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,Z3577⟩,⟨⟨Z950,Z5205,Z950,Z950⟩,⟨(R Z1919 u102 102),(R Z6007 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2792,Z7100,Z2792,Z2792⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R Z5259 u38 38) u102 102),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2027,Z6096,Z2027,Z2027⟩,⟨Z2859,Z7368,Z2859,Z2859⟩⟩,⟨⟨(R Z270 u38 38),Z4306,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1285 u90 90),(R (R (R Z5373 u38 38) u100 100) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u122 Z2182 122),Z6408,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u127 (R u126 Z3151 126) 127),(R (R Z7555 u24 24) u88 88),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4680,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1499,(R Z5598 u100 100),Z1499,Z1499⟩,⟨Z2401,(R Z6611 u108 108),Z2401,Z2401⟩,Z3394⟩,⟨⟨(R u15 Z741 15),(R Z5103 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1787,(R (R Z5800 u38 38) u102 102),Z1787,Z1787⟩,⟨Z2664,(R (R Z6869 u68 68) u108 108),Z2664,Z2664⟩,Z3639⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z3978 u72 72),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1071,(R (R Z5283 u38 38) u102 102),Z1071,Z1071⟩,⟨(R (R Z2077 u100 100) u102 102),Z6158,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u49 Z2927 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4454,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1369,Z5394,Z1369,Z1369⟩,⟨Z2241,Z6468,Z2241,Z2241⟩,⟨(R u126 (R u122 Z3221 122) 126),Z7643,(R u126 (R u122 Z3221 122) 126),(R u126 (R u122 Z3221 122) 126)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4778 u72 72),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u126 Z1535 126),Z5659,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2501 u108 108) u128 128),Z6660,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3465⟩,⟨⟨Z758,Z5145,Z758,Z758⟩,⟨Z1824,Z5858,Z1824,Z1824⟩,⟨(R Z2697 u100 100),(R (R Z6952 u24 24) u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4134 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1110,Z5316,Z1110,Z1110⟩,⟨Z2108,Z6311,Z2108,Z2108⟩,⟨(R u122 Z3005 122),(R (R Z7508 u24 24) u88 88),(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨(R u65 Z434 65),Z4534,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,(R (R Z5474 u38 38) u102 102),Z1401,Z1401⟩,⟨Z2304,Z6522,Z2304,Z2304⟩,⟨(R u127 Z3257 127),Z7755,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z689,(R (R (R (R Z4817 u38 38) u72 72) u90 90) u102 102),Z689,Z689⟩,⟨(R Z1627 u24 24),(R (R Z5722 u38 38) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2531 113),(R (R (R Z6717 u24 24) u68 68) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3527⟩,⟨⟨(R u18 Z875 18),Z5193,(R u18 Z875 18),(R u18 Z875 18)⟩,⟨Z1843,(R Z5988 u68 68),Z1843,Z1843⟩,⟨Z2750,Z7065,Z2750,Z2750⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4218 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1168,Z5344,Z1168,Z1168⟩,⟨Z2141,(R (R Z6373 u24 24) u88 88),Z2141,Z2141⟩,⟨Z3068,(R (R Z7528 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨Z484,(R (R Z4595 u38 38) u102 102),Z484,Z484⟩,⟨Z1447,(R Z5539 u90 90),Z1447,Z1447⟩,⟨Z2349,Z6559,Z2349,Z2349⟩,Z3320⟩,⟨⟨Z714,(R (R (R Z4871 u38 38) u72 72) u102 102),Z714,Z714⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5774 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u122 (R u113 Z2575 113) 122),(R (R (R Z6803 u24 24) u68 68) u88 88),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,Z3591⟩,⟨⟨Z965,Z5214,Z965,Z965⟩,⟨Z1977,(R Z6016 u68 68),Z1977,Z1977⟩,⟨Z2806,Z7125,Z2806,Z2806⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1038,(R (R (R Z5268 u38 38) u100 100) u102 102),Z1038,Z1038⟩,⟨Z2035,Z6130,Z2035,Z2035⟩,⟨(R Z2883 u24 24),(R (R Z7400 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4384 u90 90) u100 100),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u18 Z1296 18),(R Z5377 u100 100),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2193,Z6414,Z2193,Z2193⟩,⟨(R u127 Z3162 127),(R (R Z7561 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4696,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1503,(R (R (R Z5608 u38 38) u100 100) u102 102),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6619,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3412⟩,⟨⟨(R u79 Z745 79),(R Z5111 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1808,(R (R Z5807 u38 38) u102 102),Z1808,Z1808⟩,⟨Z2670,(R Z6896 u108 108),Z2670,Z2670⟩,Z3645⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4002 u72 72),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1076,Z5295,Z1076,Z1076⟩,⟨(R (R Z2081 u72 72) u100 100),(R (R Z6238 u24 24) u88 88),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R (R Z7495 u24 24) u88 88),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4478 u38 38) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1376,Z5401,Z1376,Z1376⟩,⟨Z2247,Z6494,Z2247,Z2247⟩,⟨(R u63 Z3232 63),(R Z7680 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4786 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u126 Z1542 126),(R (R Z5675 u38 38) u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u49 Z2510 49),Z6668,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3493⟩,⟨⟨(R u15 Z766 15),(R Z5155 u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1828,(R Z5960 u68 68),Z1828,Z1828⟩,⟨(R u49 Z2706 49),(R (R Z6957 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3690⟩⟩,⟨⟨⟨Z148,Z4158,Z148,Z148⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5328 u90 90),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2113,(R (R Z6352 u24 24) u88 88),Z2113,Z2113⟩,⟨(R u63 Z3024 63),(R (R Z7514 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4554 u38 38) u100 100) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1409,(R (R (R Z5512 u38 38) u90 90) u102 102),Z1409,Z1409⟩,⟨Z2328,Z6536,Z2328,Z2328⟩,⟨(R u127 Z3261 127),(R Z7788 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z693,(R Z4835 u72 72),Z693,Z693⟩,⟨(R Z1631 u24 24),(R (R (R Z5754 u38 38) u100 100) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2540 113),(R (R Z6743 u68 68) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3540⟩,⟨⟨(R u18 (R Z889 u17 17) 18),Z5197,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R Z1892 u38 38),(R Z5994 u68 68),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2776 u38 38),(R (R Z7084 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4258 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1177 u88 88),Z5352,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2149,(R (R Z6380 u24 24) u88 88),Z2149,Z2149⟩,⟨(R Z3093 u58 58),(R (R Z7535 u24 24) u88 88),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4608 u38 38) u102 102),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1470,(R (R Z5547 u90 90) u100 100),Z1470,Z1470⟩,⟨(R Z2370 u38 38),Z6574,(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3328⟩,⟨⟨Z719,Z5060,Z719,Z719⟩,⟨(R Z1734 u38 38),(R Z5780 u100 100),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2609 49),(R Z6819 u68 68),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3613⟩,⟨⟨Z970,(R (R Z5225 u90 90) u100 100),Z970,Z970⟩,⟨Z2002,(R Z6024 u68 68),Z2002,Z2002⟩,⟨(R u63 Z2815 63),Z7159,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u18 Z984 18),(R Z5237 u100 100),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2010,(R (R Z6048 u24 24) u88 88),Z2010,Z2010⟩,⟨(R u127 Z2841 127),(R (R Z7311 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4278 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1239,Z5359,Z1239,Z1239⟩,⟨Z2169,(R (R Z6388 u24 24) u88 88),Z2169,Z2169⟩,⟨Z3106,(R (R Z7546 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z524 15),Z4652,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1481,(R (R (R Z5556 u38 38) u90 90) u102 102),Z1481,Z1481⟩,⟨(R u126 Z2380 126),Z6587,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3359⟩,⟨⟨(R u15 Z726 15),Z5071,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5791 u38 38) u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2624 113),(R Z6832 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1053,(R Z5275 u100 100),Z1053,Z1053⟩,⟨Z2040,Z6143,Z2040,Z2040⟩,⟨Z2891,(R (R Z7407 u24 24) u88 88),Z2891,Z2891⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4410 u90 90),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1341,(R (R Z5383 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2229,Z6434,Z2229,Z2229⟩,⟨(R u126 (R u122 Z3208 122) 126),Z7585,(R u126 (R u122 Z3208 122) 126),(R u126 (R u122 Z3208 122) 126)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z4757 u72 72),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1512,(R (R Z5620 u38 38) u102 102),Z1512,Z1512⟩,⟨Z2454,(R Z6636 u108 108),Z2454,Z2454⟩,Z3452⟩,⟨⟨(R u79 Z750 79),(R (R Z5129 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1815 u100 100),(R (R Z5814 u38 38) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2684,Z6939,Z2684,Z2684⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4022 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1085,Z5301,Z1085,Z1085⟩,⟨Z2087,Z6264,Z2087,Z2087⟩,⟨(R u113 Z2956 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z378 u24 24),Z4506,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1392,Z5415,Z1392,Z1392⟩,⟨Z2256,Z6504,Z2256,Z2256⟩,⟨(R u63 Z3244 63),Z7714,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4791 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5714 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6683 u108 108),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3506⟩,⟨⟨(R u79 Z788 79),(R (R Z5161 u38 38) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1833,(R (R (R Z5975 u24 24) u68 68) u88 88),Z1833,Z1833⟩,⟨(R u113 Z2732 113),Z6994,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3703⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4190,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1129,(R Z5333 u90 90),Z1129,Z1129⟩,⟨Z2133,(R (R Z6362 u24 24) u88 88),Z2133,Z2133⟩,⟨(R u127 Z3050 127),(R (R Z7519 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z455,(R Z4568 u100 100),Z455,Z455⟩,⟨Z1429,(R Z5525 u90 90),Z1429,Z1429⟩,⟨Z2340,Z6547,Z2340,Z2340⟩,(R u63 Z3271 63)⟩,⟨⟨Z704,(R Z4857 u72 72),Z704,Z704⟩,⟨(R (R Z1657 u88 88) u128 128),(R (R (R Z5759 u38 38) u100 100) u102 102),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3564⟩,⟨⟨(R Z941 u17 17),Z5202,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1911,(R Z6002 u68 68),Z1911,Z1911⟩,⟨Z2783,(R (R Z7091 u24 24) u88 88),Z2783,Z2783⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,(R Z5248 u100 100),Z1005,Z1005⟩,⟨Z2022,Z6072,Z2022,Z2022⟩,⟨(R u127 Z2850 127),(R (R Z7318 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z250,Z4294,Z250,Z250⟩,⟨(R Z1260 u17 17),Z5368,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u122 Z2179 122),(R (R Z6395 u24 24) u88 88),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u63 Z3136 63),(R (R Z7550 u24 24) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4662,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1495,(R Z5568 u90 90),Z1495,Z1495⟩,⟨(R u126 Z2390 126),Z6604,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3380⟩,⟨⟨(R u15 Z732 15),(R Z5078 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1770,(R (R Z5797 u38 38) u102 102),Z1770,Z1770⟩,⟨(R u113 Z2635 113),(R (R Z6843 u68 68) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3881,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1065,(R (R Z5280 u38 38) u102 102),Z1065,Z1065⟩,⟨Z2050,(R Z6152 u108 108),Z2050,Z2050⟩,⟨(R (R Z2909 u88 88) u128 128),Z7451,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨(R u15 Z308 15),Z4438,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1361,(R (R Z5387 u38 38) u102 102),Z1361,Z1361⟩,⟨(R Z2237 u108 108),Z6455,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u126 Z3212 126),(R Z7638 u108 108),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z4775 u38 38) u72 72) u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1528,(R (R Z5654 u38 38) u102 102),Z1528,Z1528⟩,⟨Z2478,(R Z6655 u108 108),Z2478,Z2478⟩,Z3460⟩,⟨⟨(R u79 Z754 79),(R (R Z5139 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1821,Z5841,Z1821,Z1821⟩,⟨(R Z2694 u100 100),(R (R Z6948 u24 24) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4038 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u18 Z1095 18),(R Z5313 u90 90),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2104,(R (R Z6294 u24 24) u88 88),Z2104,Z2104⟩,⟨(R u126 (R u122 Z2997 122) 126),(R (R Z7505 u24 24) u88 88),(R u126 (R u122 Z2997 122) 126),(R u126 (R u122 Z2997 122) 126)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4520 u38 38) u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1396,(R Z5465 u100 100),Z1396,Z1396⟩,⟨Z2295,(R Z6516 u108 108),Z2295,Z2295⟩,⟨(R u127 Z3254 127),(R Z7725 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z671,(R (R Z4813 u72 72) u90 90),Z671,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5719 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),Z6696,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3521⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5178,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1837,(R Z5980 u68 68),Z1837,Z1837⟩,⟨(R u113 Z2743 113),Z7023,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4210,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1153 u24 24),(R Z5337 u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2137,(R (R Z6368 u24 24) u88 88),Z2137,Z2137⟩,⟨(R u127 Z3061 127),(R (R Z7525 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4582 u100 100),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u76 Z1439 76),(R (R (R Z5533 u38 38) u90 90) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2345,Z6555,Z2345,Z2345⟩,Z3317⟩,⟨⟨Z710,(R (R Z4866 u72 72) u100 100),Z710,Z710⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5769 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2570 113),(R (R (R Z6799 u24 24) u68 68) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3578⟩,⟨⟨Z951,Z5206,Z951,Z951⟩,⟨(R Z1920 u102 102),(R Z6008 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u126 Z2794 126),Z7104,(R u126 Z2794 126),(R u126 Z2794 126)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3831,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),Z5261,(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨Z2028,(R (R Z6115 u24 24) u88 88),Z2028,Z2028⟩,⟨Z2871,(R Z7378 u108 108),Z2871,Z2871⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4334 u38 38) u102 102),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1286 u90 90),(R Z5374 u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2184 u108 108),Z6410,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 (R u126 Z3152 126) 127),(R (R (R Z7557 u24 24) u88 88) u108 108),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4686,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1500,(R (R Z5599 u38 38) u102 102),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6612 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3395⟩,⟨⟨(R u79 Z742 79),(R Z5104 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1788,(R (R Z5802 u38 38) u102 102),Z1788,Z1788⟩,⟨Z2665,(R (R Z6875 u68 68) u108 108),Z2665,Z2665⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3982 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1072,Z5288,Z1072,Z1072⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),Z6159,(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R u49 Z2932 49),(R (R Z7490 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4458,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1370,Z5397,Z1370,Z1370⟩,⟨Z2243,Z6472,Z2243,Z2243⟩,⟨(R u126 (R u122 Z3222 122) 126),(R Z7647 u108 108),(R u126 (R u122 Z3222 122) 126),(R u126 (R u122 Z3222 122) 126)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4780 u72 72),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u126 Z1536 126),Z5660,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6662,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3488⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5148 u38 38) u100 100) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1825,Z5910,Z1825,Z1825⟩,⟨(R Z2698 u100 100),(R (R (R Z6954 u24 24) u88 88) u108 108),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4142,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1112,(R Z5317 u100 100),Z1112,Z1112⟩,⟨Z2109,Z6328,Z2109,Z2109⟩,⟨(R u126 (R u122 Z3008 122) 126),(R (R Z7509 u24 24) u88 88),(R u126 (R u122 Z3008 122) 126),(R u126 (R u122 Z3008 122) 126)⟩⟩,⟨⟨(R u65 Z437 65),Z4538,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,(R (R Z5477 u38 38) u102 102),Z1403,Z1403⟩,⟨Z2318,Z6527,Z2318,Z2318⟩,⟨(R u127 Z3258 127),(R Z7760 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z690,(R Z4827 u72 72),Z690,Z690⟩,⟨(R Z1628 u24 24),(R (R Z5723 u38 38) u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2533 113),(R Z6738 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3531⟩,⟨⟨(R u18 (R Z885 u17 17) 18),(R Z5194 u90 90),(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨Z1871,(R Z5990 u68 68),Z1871,Z1871⟩,⟨Z2753,(R (R Z7068 u24 24) u88 88),Z2753,Z2753⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4220 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1171,Z5345,Z1171,Z1171⟩,⟨Z2143,(R (R Z6374 u24 24) u88 88),Z2143,Z2143⟩,⟨Z3071,(R (R Z7529 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4596 u38 38) u102 102),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1452,(R (R (R (R Z5542 u38 38) u90 90) u100 100) u102 102),Z1452,Z1452⟩,⟨Z2352,Z6562,Z2352,Z2352⟩,Z3324⟩,⟨⟨Z715,(R (R (R Z4872 u38 38) u72 72) u102 102),Z715,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5775 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2594,(R (R (R Z6804 u24 24) u68 68) u88 88),Z2594,Z2594⟩,Z3595⟩,⟨⟨Z966,Z5215,Z966,Z966⟩,⟨Z1978,(R Z6018 u68 68),Z1978,Z1978⟩,⟨(R u63 Z2808 63),Z7131,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1046 u17 17),(R Z5270 u100 100),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2036,Z6131,Z2036,Z2036⟩,⟨(R Z2884 u24 24),(R (R Z7401 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R (R Z4386 u38 38) u90 90) u102 102),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u18 Z1299 18),(R Z5378 u100 100),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2197,Z6420,Z2197,Z2197⟩,⟨(R u127 Z3163 127),(R (R Z7562 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4710,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1505,(R Z5610 u100 100),Z1505,Z1505⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6624,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3417⟩,⟨⟨(R u79 Z746 79),(R Z5112 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1809,(R (R Z5808 u38 38) u102 102),Z1809,Z1809⟩,⟨Z2671,(R (R Z6932 u24 24) u88 88),Z2671,Z2671⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4006 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u18 Z1081 18),Z5296,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R Z6240 u24 24) u88 88),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R (R (R Z7496 u24 24) u88 88) u108 108),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R Z349 u72 72),Z4482,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1382,Z5404,Z1382,Z1382⟩,⟨Z2248,Z6496,Z2248,Z2248⟩,⟨(R u63 Z3234 63),Z7685,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4787 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u126 Z1546 126),(R (R Z5676 u38 38) u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u49 Z2511 49),(R Z6675 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3495⟩,⟨⟨(R u15 Z767 15),(R (R Z5157 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1829,(R Z5968 u68 68),Z1829,Z1829⟩,⟨(R u49 Z2707 49),(R Z6977 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3691⟩⟩,⟨⟨⟨Z154,Z4162,Z154,Z154⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5329 u90 90),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2115,(R (R Z6354 u24 24) u88 88),Z2115,Z2115⟩,⟨(R u63 Z3025 63),(R (R Z7515 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4555 u38 38) u100 100) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,(R Z5514 u90 90),Z1412,Z1412⟩,⟨Z2329,Z6539,Z2329,Z2329⟩,⟨(R u127 Z3262 127),(R Z7809 u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z694,(R Z4836 u72 72),Z694,Z694⟩,⟨(R Z1653 u88 88),(R (R (R Z5755 u38 38) u100 100) u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2542 49),(R (R (R Z6765 u24 24) u68 68) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3542⟩,⟨⟨Z917,(R Z5198 u100 100),Z917,Z917⟩,⟨(R Z1893 u38 38),(R Z5995 u68 68),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2777 u38 38) u62 62),(R (R Z7085 u24 24) u88 88),(R (R Z2777 u38 38) u62 62),(R (R Z2777 u38 38) u62 62)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4262,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1179 u88 88),(R Z5353 u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2151,(R (R (R Z6382 u24 24) u88 88) u108 108),Z2151,Z2151⟩,⟨(R Z3094 u58 58),(R (R Z7536 u24 24) u88 88),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4610 u38 38) u102 102),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1471,(R (R Z5548 u90 90) u100 100),Z1471,Z1471⟩,⟨(R (R Z2373 u38 38) u62 62),Z6576,(R (R Z2373 u38 38) u62 62),(R (R Z2373 u38 38) u62 62)⟩,Z3351⟩,⟨⟨Z720,Z5062,Z720,Z720⟩,⟨(R Z1735 u38 38),(R Z5783 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2610 49),(R Z6820 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3614⟩,⟨⟨(R u18 Z972 18),(R (R (R Z5226 u38 38) u90 90) u102 102),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2004,Z6032,Z2004,Z2004⟩,⟨(R u63 Z2826 63),(R Z7163 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3816,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u18 Z985 18),Z5240,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2015,Z6052,Z2015,Z2015⟩,⟨(R u127 Z2846 127),(R (R Z7313 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z244,(R (R Z4280 u38 38) u102 102),Z244,Z244⟩,⟨Z1242,(R Z5363 u100 100),Z1242,Z1242⟩,⟨(R u122 Z2170 122),(R (R Z6390 u24 24) u88 88),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u122 Z3112 122),(R (R (R Z7547 u24 24) u88 88) u108 108),(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u15 Z529 15),Z4654,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1482,(R (R (R Z5557 u38 38) u90 90) u102 102),Z1482,Z1482⟩,⟨(R u126 Z2384 126),Z6588,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3372⟩,⟨⟨(R u15 Z727 15),(R Z5074 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5792 u38 38) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2632 113),(R (R Z6834 u68 68) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3619⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨Z1058,(R (R Z5277 u38 38) u102 102),Z1058,Z1058⟩,⟨Z2047,Z6147,Z2047,Z2047⟩,⟨Z2897,(R (R Z7408 u24 24) u88 88),Z2897,Z2897⟩⟩,⟨⟨Z300,Z4422,Z300,Z300⟩,⟨Z1349,(R (R Z5384 u38 38) u102 102),Z1349,Z1349⟩,⟨Z2231,Z6438,Z2231,Z2231⟩,⟨(R u126 (R u122 Z3209 122) 126),Z7594,(R u126 (R u122 Z3209 122) 126),(R u126 (R u122 Z3209 122) 126)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R (R Z4759 u38 38) u72 72) u102 102),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1514,(R (R Z5621 u38 38) u102 102),Z1514,Z1514⟩,⟨Z2465,Z6639,Z2465,Z2465⟩,Z3455⟩,⟨⟨(R u79 Z751 79),Z5134,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,Z5819,Z1817,Z1817⟩,⟨Z2686,(R Z6941 u108 108),Z2686,Z2686⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4026 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1086,Z5307,Z1086,Z1086⟩,⟨Z2095,Z6272,Z2095,Z2095⟩,⟨(R u113 Z2958 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4514 u100 100),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1393,(R (R Z5421 u90 90) u100 100),Z1393,Z1393⟩,⟨Z2259,Z6512,Z2259,Z2259⟩,⟨(R u63 Z3245 63),Z7715,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4792 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5715 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),(R Z6684 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3510⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5162 u38 38) u102 102),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1834,(R (R (R Z5976 u24 24) u68 68) u88 88),Z1834,Z1834⟩,⟨(R u113 Z2733 113),Z6999,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3704⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4198 u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1141,(R Z5334 u90 90),Z1141,Z1141⟩,⟨Z2134,(R (R Z6363 u24 24) u88 88),Z2134,Z2134⟩,⟨(R u127 Z3051 127),(R (R Z7520 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z459,(R Z4572 u100 100),Z459,Z459⟩,⟨(R u76 Z1430 76),(R Z5528 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2342,Z6548,Z2342,Z2342⟩,(R u63 Z3272 63)⟩,⟨⟨Z705,(R (R (R (R Z4859 u38 38) u72 72) u100 100) u102 102),Z705,Z705⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5762 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R (R (R Z6795 u24 24) u68 68) u88 88),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3566⟩,⟨⟨Z948,Z5203,Z948,Z948⟩,⟨Z1913,(R Z6003 u68 68),Z1913,Z1913⟩,⟨(R u126 Z2788 126),(R (R Z7092 u24 24) u88 88),(R u126 Z2788 126),(R u126 Z2788 126)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z5251,(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2024,Z6080,Z2024,Z2024⟩,⟨(R u127 Z2852 127),Z7340,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z258,Z4298,Z258,Z258⟩,⟨(R Z1282 u90 90),Z5369,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2180,(R (R Z6396 u24 24) u88 88),Z2180,Z2180⟩,⟨(R u63 Z3137 63),(R (R (R Z7552 u24 24) u88 88) u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4668,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1496,(R Z5573 u90 90),Z1496,Z1496⟩,⟨(R u126 Z2393 126),Z6607,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3392⟩,⟨⟨(R u15 Z735 15),(R (R Z5079 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1783,(R (R Z5798 u38 38) u102 102),Z1783,Z1783⟩,⟨(R u113 Z2636 113),(R (R Z6851 u68 68) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1069,(R (R Z5281 u38 38) u102 102),Z1069,Z1069⟩,⟨(R Z2051 u38 38),Z6155,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R (R Z2910 u88 88) u128 128),Z7459,(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨(R u15 Z309 15),Z4442,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1364,(R (R Z5388 u38 38) u102 102),Z1364,Z1364⟩,⟨(R Z2238 u108 108),Z6456,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3213 126),Z7640,(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4776 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u126 Z1530 126),Z5656,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2479,(R Z6656 u108 108),Z2479,Z2479⟩,Z3462⟩,⟨⟨(R u79 Z755 79),Z5141,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1822,Z5848,Z1822,Z1822⟩,⟨Z2695,(R (R Z6949 u24 24) u88 88),Z2695,Z2695⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4042 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1096,Z5314,Z1096,Z1096⟩,⟨Z2105,(R (R Z6296 u24 24) u88 88),Z2105,Z2105⟩,⟨(R u126 (R u122 Z3002 122) 126),(R (R Z7506 u24 24) u88 88),(R u126 (R u122 Z3002 122) 126),(R u126 (R u122 Z3002 122) 126)⟩⟩,⟨⟨(R u1 Z424 1),Z4522,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1398,(R Z5466 u100 100),Z1398,Z1398⟩,⟨Z2300,Z6518,Z2300,Z2300⟩,⟨(R u127 Z3255 127),(R Z7736 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z680,(R (R Z4815 u72 72) u90 90),Z680,Z680⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5720 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2529 113),Z6703,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3524⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5183,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1838,(R Z5984 u68 68),Z1838,Z1838⟩,⟨(R u113 Z2744 113),(R Z7027 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4214 u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1154 u24 24),Z5341,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2138,(R (R Z6370 u24 24) u88 88),Z2138,Z2138⟩,⟨(R u127 Z3062 127),(R (R (R Z7526 u24 24) u88 88) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4584 u100 100),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u76 Z1440 76),(R Z5535 u90 90),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2347,Z6556,Z2347,Z2347⟩,Z3318⟩,⟨⟨Z711,(R (R (R Z4868 u38 38) u72 72) u102 102),Z711,Z711⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5770 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u122 (R u113 Z2572 113) 122),(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,Z3579⟩,⟨⟨Z961,(R Z5212 u100 100),Z961,Z961⟩,⟨(R Z1922 u102 102),(R (R Z6011 u68 68) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u126 Z2797 126),Z7121,(R u126 Z2797 126),(R u126 Z2797 126)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3832,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,Z5264,Z1023,Z1023⟩,⟨Z2029,(R (R Z6116 u24 24) u88 88),Z2029,Z2029⟩,⟨(R Z2881 u24 24),Z7385,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z281,(R Z4374 u90 90),Z281,Z281⟩,⟨(R u18 Z1290 18),(R Z5375 u100 100),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2189,Z6411,Z2189,Z2189⟩,⟨(R u127 (R u126 Z3153 126) 127),(R (R (R Z7558 u24 24) u88 88) u108 108),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4688,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1501,Z5601,Z1501,Z1501⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6615,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3397⟩,⟨⟨(R u79 Z743 79),(R (R Z5105 u90 90) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1789,(R (R Z5803 u38 38) u102 102),Z1789,Z1789⟩,⟨Z2666,(R (R Z6887 u24 24) u88 88),Z2666,Z2666⟩,Z3642⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z3986 u72 72),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1074,Z5292,Z1074,Z1074⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z6163,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u122 (R u113 Z2940 113) 122),(R (R Z7491 u24 24) u88 88),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u79 Z343 79),Z4470,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1371,Z5398,Z1371,Z1371⟩,⟨Z2244,(R Z6476 u108 108),Z2244,Z2244⟩,⟨(R u126 Z3223 126),(R Z7655 u108 108),(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4782 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1540,(R (R (R Z5663 u38 38) u100 100) u102 102),Z1540,Z1540⟩,⟨(R (R Z2505 u108 108) u128 128),Z6663,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3489⟩,⟨⟨(R u15 Z761 15),(R Z5150 u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1826,(R Z5956 u68 68),Z1826,Z1826⟩,⟨(R Z2699 u100 100),(R (R Z6955 u24 24) u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4146,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1122,Z5323,Z1122,Z1122⟩,⟨Z2110,Z6344,Z2110,Z2110⟩,⟨(R u122 (R Z3015 u90 90) 122),(R (R Z7510 u24 24) u88 88),(R u122 (R Z3015 u90 90) 122),(R u122 (R Z3015 u90 90) 122)⟩⟩,⟨⟨(R u65 Z440 65),Z4542,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1405,(R Z5510 u90 90),Z1405,Z1405⟩,⟨Z2326,Z6534,Z2326,Z2326⟩,⟨(R u127 Z3259 127),Z7766,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z691,(R (R Z4828 u72 72) u100 100),Z691,Z691⟩,⟨Z1629,Z5747,Z1629,Z1629⟩,⟨(R u113 Z2534 113),(R Z6741 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3536⟩,⟨⟨(R u18 (R Z887 u17 17) 18),Z5195,(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨Z1885,(R Z5991 u68 68),Z1885,Z1885⟩,⟨Z2766,(R (R Z7082 u24 24) u88 88),Z2766,Z2766⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4238,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1174,Z5348,Z1174,Z1174⟩,⟨Z2145,(R (R Z6375 u24 24) u88 88),Z2145,Z2145⟩,⟨Z3091,(R (R Z7532 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4600 u38 38) u102 102),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1464,(R (R Z5544 u90 90) u100 100),Z1464,Z1464⟩,⟨Z2355,Z6563,Z2355,Z2355⟩,Z3325⟩,⟨⟨Z717,(R (R (R Z4873 u38 38) u72 72) u102 102),Z717,Z717⟩,⟨Z1712,(R Z5776 u100 100),Z1712,Z1712⟩,⟨(R u49 Z2597 49),(R Z6815 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3598⟩,⟨⟨Z967,(R Z5222 u90 90),Z967,Z967⟩,⟨Z1983,(R Z6019 u68 68),Z1983,Z1983⟩,⟨(R u63 Z2811 63),Z7133,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3862,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1048 u17 17),(R Z5271 u100 100),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2037,Z6135,Z2037,Z2037⟩,⟨(R Z2885 u24 24),(R (R Z7404 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R (R Z4388 u38 38) u90 90) u102 102),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u18 Z1302 18),(R Z5379 u100 100),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2198,Z6426,Z2198,Z2198⟩,⟨(R u127 Z3164 127),(R (R Z7564 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4714,(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1506,(R Z5613 u100 100),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6632,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3418⟩,⟨⟨(R u79 Z747 79),(R (R Z5118 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1812 u100 100),(R (R Z5809 u38 38) u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2678,Z6935,Z2678,Z2678⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4010 u72 72) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u18 Z1082 18),Z5298,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2083,Z6252,Z2083,Z2083⟩,⟨(R u113 Z2952 113),(R (R Z7497 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z366,Z4486,Z366,Z366⟩,⟨Z1388,Z5406,Z1388,Z1388⟩,⟨Z2250,Z6498,Z2250,Z2250⟩,⟨(R u63 Z3235 63),(R Z7692 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4788 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1547 u90 90),(R (R (R Z5708 u38 38) u100 100) u102 102),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2514 49),(R Z6676 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3496⟩,⟨⟨(R u15 Z768 15),(R (R Z5158 u38 38) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1830,(R Z5970 u68 68),Z1830,Z1830⟩,⟨(R u49 Z2719 49),Z6985,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3697⟩⟩,⟨⟨⟨Z160,Z4170,Z160,Z160⟩,⟨(R Z1126 u88 88),(R (R Z5330 u90 90) u100 100),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2121,(R (R Z6358 u24 24) u88 88),Z2121,Z2121⟩,⟨(R u63 Z3037 63),(R (R Z7516 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4556 u38 38) u100 100) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u76 Z1426 76),(R Z5521 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2330,Z6540,Z2330,Z2330⟩,(R (R u127 Z3263 127) u128 128)⟩,⟨⟨Z695,(R (R Z4849 u72 72) u100 100),Z695,Z695⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R (R Z5756 u38 38) u100 100) u102 102),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2544 49),(R Z6767 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3543⟩,⟨⟨Z922,(R (R Z5199 u38 38) u102 102),Z922,Z922⟩,⟨(R Z1894 u38 38),(R Z5996 u68 68),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2778 u38 38) u62 62),(R (R Z7086 u24 24) u88 88),(R (R Z2778 u38 38) u62 62),(R (R Z2778 u38 38) u62 62)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4266,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1180 u88 88),(R (R Z5354 u38 38) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2154,(R (R (R Z6383 u24 24) u88 88) u108 108),Z2154,Z2154⟩,⟨Z3096,(R (R Z7539 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u76 Z500 76),Z4630,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1478,(R (R (R Z5552 u38 38) u90 90) u102 102),Z1478,Z1478⟩,⟨Z2375,Z6579,Z2375,Z2375⟩,Z3352⟩,⟨⟨Z721,(R Z5063 u100 100),Z721,Z721⟩,⟨Z1736,(R Z5784 u100 100),Z1736,Z1736⟩,⟨(R u113 Z2621 113),(R (R Z6824 u68 68) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3615⟩,⟨⟨(R u18 Z973 18),(R Z5228 u90 90),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2006,Z6044,Z2006,Z2006⟩,⟨(R u127 Z2834 127),(R (R Z7307 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27082 ok27082)
