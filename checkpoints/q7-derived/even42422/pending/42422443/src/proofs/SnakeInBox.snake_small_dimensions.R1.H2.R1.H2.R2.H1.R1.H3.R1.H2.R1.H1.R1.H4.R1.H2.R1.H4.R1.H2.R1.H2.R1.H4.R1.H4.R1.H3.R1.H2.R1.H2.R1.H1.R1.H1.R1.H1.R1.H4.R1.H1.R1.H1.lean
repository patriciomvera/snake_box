import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s33540 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 111062083518506) (lf 57349)) (node (lf 1035927981531652258) (lf 8264961079325340647440) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129756332376260) (lf 963864884029063212) (lf 129756332376260) (lf 129756332376260)) (node (lf 16175177963) (lf 81370236551188) (lf 16175177963) (lf 16175177963))) (node (node (lf 5033271307) (lf 3449251) (lf 129756465823826) (lf 5033271307)) (node (lf 7583686697) (lf 102258474123288) (lf 7583686697) (lf 7583686697)) (node (lf 64327135158341) (lf 12885426228) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880243) (lf 909835982755938374) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004497941) (lf 131954482479144) (lf 9002956978249003581520) (lf 29139004497941)) (node (lf 31339638497305) (lf 954848888547082268) (lf 31339638497305) (lf 31339638497305)) (node (lf 120410684874907) (lf 8265069192104676802624) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250203) (lf 7674674271766769500168) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736280084) (lf 1008919577168183374) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581247) (lf 119852807651368) (lf 1581247) (lf 1581247)) (node (lf 8929278100447367282850) (lf 122607492390962) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248821441) (lf 103364025614356) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597575) (lf 3211601) (lf 129754318340146) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 8855364976076177129488) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125297806) (lf 8043645201829859950636) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 14966882372) (lf 1957999) (lf 1957999))) (node (node (lf 5301739535) (lf 105564055560256) (lf 8560118003799113007142) (lf 5301739535)) (node (lf 32439284441139) (lf 1135012667535654936) (lf 32439284441139) (lf 32439284441139)) (node (lf 134704470319301) (lf 981901273039798324) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980549861) (lf 1099000918584492112) (lf 16980549861) (lf 16980549861))) (node (node (lf 116558232961156) (lf 1008913530458210348) (lf 116558232961156) (lf 116558232961156)) (node (lf 138001260109979) (lf 113260167282716) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725987057693) (lf 123159127523406) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245757) (lf 8707908112678497615880) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319067) (lf 954842291477086224) (lf 1319067) (lf 1319067)) (node (lf 614467) (lf 981886979388424232) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 1004421473286946824) (lf 7047274567) (lf 7047274567)) (node (lf 3293453) (lf 6936804515414115024916) (lf 3293453) (lf 3293453)))) (node (node (node (lf 107762072748165) (lf 3391835) (lf 114361826410556) (lf 107762072748165)) (node (lf 3020251149) (lf 10469212184) (lf 3020251149) (lf 3020251149)) (node (lf 132505178595473) (lf 8043744281021662281772) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584211049) (lf 778332) (lf 7584211049) (lf 7584211049))) (node (node (lf 1140973577) (lf 13086556184) (lf 9002920936257845018680) (lf 1140973577)) (node (lf 64325524299827) (lf 1135026961187029016) (lf 64325524299827) (lf 64325524299827)) (node (lf 65426780905495) (lf 117659958689846) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896681) (lf 9126903816) (lf 16577896681) (lf 16577896681))) (node (node (lf 31337759285257) (lf 131952334995508) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570860077) (lf 8855419025868775440412) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010313305) (lf 138554572243056) (lf 70925010313305) (lf 70925010313305)) (node (lf 115457138689183988937637950) (lf 14093533196) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 2214830105) (lf 837748699420753936) (lf 2214830105) (lf 2214830105)) (node (lf 1630279) (lf 16107044904) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040680) (lf 108858027065356) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408159) (lf 936830092528189460) (lf 3408159) (lf 3408159)))) (node (node (node (lf 22541666230281) (lf 3178857) (lf 13288308806) (lf 22541666230281)) (node (lf 3154468903) (lf 123151745089560) (lf 3154468903) (lf 3154468903)) (node (lf 120410819158163) (lf 123156980039726) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153054011731837160) (lf 1004418177973239864) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5570207763) (lf 963877533110681628) (lf 972880879779774524) (lf 5570207763)) (node (lf 100617327796375) (lf 6420241642551826022428) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287332377) (lf 138550948364346) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153056760913527000) (lf 101164197019656) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 12550643867) (lf 13087801408) (lf 12550643867) (lf 12550643867)) (node (lf 139100906021037) (lf 1080958476085461032) (lf 139100906021037) (lf 139100906021037)) (node (lf 942187) (lf 8855419056655101018196) (lf 942187) (lf 942187)) (node (lf 2105473) (lf 936852081955274764) (lf 2105473) (lf 2105473))) (node (node (lf 1008911880453062800) (lf 8264916043329066860560) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12175256455500754599946) (lf 1135039055815114792) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943819) (lf 747678908379611156) (lf 16040943819) (lf 16040943819)) (node (lf 3522871) (lf 97867675353126) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548869) (lf 3227975) (lf 127554758180906) (lf 548869)) (node (lf 3825541159) (lf 8265006115321614434320) (lf 3825541159) (lf 3825541159)) (node (lf 44535523139655) (lf 1135001672419278892) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726061) (lf 12819152934) (lf 15906726061) (lf 15906726061))) (node (node (lf 11476885643) (lf 3391869) (lf 129756868477016) (lf 11476885643)) (node (lf 4362444841) (lf 131948911951896) (lf 4362444841) (lf 4362444841)) (node (lf 64327672078421) (lf 1008911876090232884) (lf 64327672078421) (lf 64327672078421)) (node (lf 9224480056519836713138) (lf 936859779543466058) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46731190509573) (lf 107213926858796) (lf 972892974407680082) (lf 46731190509573)) (node (lf 1531963) (lf 1134992876326256668) (lf 1531963) (lf 1531963)) (node (lf 999919527894007962) (lf 8855392024062220468288) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2072701) (lf 8707691939896383438856) (lf 2072701) (lf 2072701))) (node (node (lf 103914654638229) (lf 1008923977362178134) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581121) (lf 837769590141796392) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 1004384089891045384) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 114359142055956) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3162451) (lf 108863999754296) (lf 1597587)) (node (lf 129204361732267) (lf 9298113855443775946768) (lf 129204361732267) (lf 129204361732267)) (node (lf 62128917192783) (lf 113261241024556) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449731119) (lf 13557555274) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956875) (lf 107212047712272) (lf 972868785151868966) (lf 9731956875)) (node (lf 102816619585683) (lf 14630469656) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311307415701) (lf 981902372551442484) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135041812513980628) (lf 122609640112210) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3691192343) (lf 1135014320024813612) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150620029082) (lf 123155772080156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492372788973043740) (lf 123159530176596) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224653501) (lf 972858889278226444) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1826977) (lf 6346382602065745772560) (lf 1826977) (lf 1826977)) (node (lf 1663171) (lf 927847081589604392) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 1062924286098661384) (lf 16040927463) (lf 16040927463)) (node (lf 3293461) (lf 9002839851673342902292) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 127555966140476) (lf 4765048839)) (node (lf 4094009357) (lf 1080949679992307736) (lf 4094009357) (lf 4094009357)) (node (lf 132506252353681) (lf 8855446056262632734764) (lf 132506252353681) (lf 132506252353681)) (node (lf 8657969257) (lf 15571083368) (lf 8657969257) (lf 8657969257))) (node (node (lf 5435957261) (lf 1597464) (lf 9002956965054864048184) (lf 5435957261)) (node (lf 64325255864341) (lf 783712100156768284) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441748119) (lf 8265096208204882935862) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577798329) (lf 74772964802568) (lf 16577798329) (lf 16577798329))) (node (node (lf 84626873552489231146975240) (lf 1080963977066709046) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723839311925) (lf 9298239962830412316700) (lf 68723839311925) (lf 68723839311925)) (node (lf 106390194929471084095471648) (lf 8043744299713359953998) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105567) (lf 15838576652) (lf 2105567) (lf 2105567))) (node (node (lf 2214797329) (lf 954842291477217296) (lf 2214797329) (lf 2214797329)) (node (lf 12027736546106338197510) (lf 963886874261880872) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175145189) (lf 122609505796108) (lf 16175145189) (lf 16175145189)) (node (lf 3522847) (lf 7969939277134040809492) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740061028098951421958) (lf 3178861) (lf 127556905664586) (lf 9740061028098951421958)) (node (lf 131403384938639) (lf 94561490010136) (lf 131403384938639) (lf 131403384938639)) (node (lf 8043744303020015894674) (lf 8043735274921919152174) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011597586640) (lf 103360469106748) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10134659219) (lf 94568939094056) (lf 9002947964452679057476) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 8043555121041219354652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384981) (lf 8855401027962940342330) (lf 14564384981) (lf 14564384981)) (node (lf 1153056760108089528) (lf 118756383326216) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 12550627467) (lf 1135012670153392192) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472861) (lf 11677319208) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990885) (lf 9298239993616737894484) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 972891874627551244) (lf 8657969249) (lf 8657969249))) (node (node (lf 417827) (lf 7084333429808762830864) (lf 417827) (lf 417827)) (node (lf 14698537163) (lf 7084333445201925619756) (lf 14698537163) (lf 14698537163)) (node (lf 15772246187) (lf 846758100181942292) (lf 15772246187) (lf 15772246187)) (node (lf 3506491) (lf 111061815083046) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 103366038880306) (lf 1106053)) (node (lf 57728185999399) (lf 116557896908816) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912858300615) (lf 8264961094718503436332) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980517101) (lf 12819251250) (lf 16980517101) (lf 16980517101))) (node (node (lf 24740957921293) (lf 3539325) (lf 16375513180) (lf 24740957921293)) (node (lf 7583834157) (lf 1008906378532012056) (lf 7583834157) (lf 7583834157)) (node (lf 64327403610133) (lf 14227767348) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329169461) (lf 972888576562495562) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83418980840614172431630340) (lf 864785697394393132) (lf 1098997064119582808) (lf 83418980840614172431630340)) (node (lf 103916399648939) (lf 8855274910680699322396) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555817045) (lf 8265123235300205346880) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366077) (lf 7748515291257270468616) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103364630364308) (lf 1135030262339436640) (lf 103364630364308) (lf 103364630364308)) (node (lf 141300197728441) (lf 954863182198259752) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906709733) (lf 1004400582565707784) (lf 15906709733) (lf 15906709733)) (node (lf 3178761) (lf 127553281785876) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3293523) (lf 118759604551736) (lf 1409359877)) (node (lf 129205167055019) (lf 9298140877041540218896) (lf 129205167055019) (lf 129205167055019)) (node (lf 1513271053890756686) (lf 123156845821996) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16175194287) (lf 13960208464) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222795) (lf 864780748316999696) (lf 972870984175124522) (lf 11745222795)) (node (lf 1089973376620322978) (lf 1008919572671741976) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 972894631594852500) (lf 1135026961187029044) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023655) (lf 122610042765400) (lf 2023655) (lf 2023655))) (node (node (lf 12282159251) (lf 963877534318641198) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026805) (lf 8265069172313467502620) (lf 35738222026805) (lf 35738222026805)) (node (lf 778327) (lf 123159664394326) (lf 778327) (lf 778327)) (node (lf 1153060609606975676) (lf 11408850956) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1826971) (lf 7822122127965194256400) (lf 1826971) (lf 1826971)) (node (lf 1459212463387459588) (lf 1008911876090232872) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040911047) (lf 1564684) (lf 16040911047) (lf 16040911047)) (node (lf 3424537) (lf 8560136008302017871892) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355786375) (lf 3473761) (lf 115461874925636) (lf 13355786375)) (node (lf 130304812884139) (lf 3489988632) (lf 130304812884139) (lf 130304812884139)) (node (lf 102158438020456222141603906) (lf 11677368366) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 132507192107241) (lf 16376127604) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 87970662170760) (lf 131952334995480) (lf 1098979471933538360) (lf 87970662170760)) (node (lf 1499191) (lf 864776894657396764) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 105565599039546) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248985273) (lf 7231790284410349322248) (lf 17248985273) (lf 17248985273))) (node (node (lf 84628054252200188107210760) (lf 13087752250) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33538661785629) (lf 837764092583575592) (lf 33538661785629) (lf 33538661785629)) (node (lf 1013431976446263456) (lf 8855419053356566134862) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 2056415) (lf 846777889042399244) (lf 2056415) (lf 2056415))) (node (node (lf 6509830161) (lf 1134986279256391696) (lf 6509830161) (lf 6509830161)) (node (lf 1035945575865442498) (lf 1135023662652096552) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7315742795) (lf 122610042732556) (lf 7315742795) (lf 7315742795)) (node (lf 3326251) (lf 8707836061681529323540) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79174032212100) (lf 3342701) (lf 118761215164496) (lf 79174032212100)) (node (lf 1071961176664227982) (lf 954857684640038936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 8265123225404600696878) (lf 1744981) (lf 1744981)) (node (lf 7852679251) (lf 945863680263340100) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013723795) (lf 4496719912) (lf 9002956971651933814852) (lf 12013723795)) (node (lf 35737953558581) (lf 783712100559470620) (lf 35737953558581) (lf 35737953558581)) (node (lf 1794139) (lf 113262583201856) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 134149546344456) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286173) (lf 14362894422) (lf 1286173) (lf 1286173)) (node (lf 1135012671898730652) (lf 1135002771930857512) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990887) (lf 9298167937122211463254) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 118753430536204) (lf 17249050865) (lf 17249050865))) (node (node (lf 1368103) (lf 837748699420852240) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 8264925065921484406828) (lf 129207314800843) (lf 129207314800843)) (node (lf 68726792478765) (lf 909808494965243924) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408193) (lf 127554489745446) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 114361155321906) (lf 1597573)) (node (lf 7046766601) (lf 131951059927056) (lf 7046766601) (lf 7046766601)) (node (lf 131405532717255) (lf 8855274919476792344620) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127590573) (lf 14966784056) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9887652997285959254020) (lf 3539327) (lf 6789203551122010554406) (lf 9887652997285959254020)) (node (lf 7583637521) (lf 954868679756480536) (lf 7583637521) (lf 7583637521)) (node (lf 64327135043605) (lf 16107044916) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936101521842143284) (lf 945870277333106768) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 117108525670533) (lf 13087637548) (lf 117108525670533) (lf 117108525670533)) (node (lf 138001394393259) (lf 8043645193033766928412) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398294557) (lf 9298239982621621616704) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658288700) (lf 9002956938666584981512) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 221207) (lf 79167521751056) (lf 221207) (lf 221207)) (node (lf 1153027620231119008) (lf 1135007169977434152) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906676933) (lf 909801897895477256) (lf 15906676933) (lf 15906676933)) (node (lf 3326217) (lf 7231871355800711905300) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3211609) (lf 134152767569976) (lf 4630683653)) (node (lf 8633913990596238000266) (lf 774704900767711256) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15101206735) (lf 8043735273822407524396) (lf 15101206735) (lf 15101206735)) (node (lf 16040911023) (lf 14966997074) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892968591) (lf 981874338628845584) (lf 882806688208945208) (lf 13892968591)) (node (lf 33538930286643) (lf 1135023662652096536) (lf 33538930286643) (lf 33538930286643)) (node (lf 1098997070629994644) (lf 105565330604086) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16577880247) (lf 127550328922204) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429905047) (lf 1335348) (lf 14429905047) (lf 14429905047)) (node (lf 33539064504365) (lf 9298113862040845713436) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827031) (lf 131956025983066) (lf 1827031) (lf 1827031)) (node (lf 1056863) (lf 13153894412) (lf 1056863) (lf 1056863))) (node (node (lf 1564815) (lf 774698303698042896) (lf 1564815) (lf 1564815)) (node (lf 15369674949) (lf 14227767336) (lf 15369674949) (lf 15369674949)) (node (lf 15503777959) (lf 93464864047116) (lf 15503777959) (lf 15503777959)) (node (lf 3440925) (lf 882786896999645204) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355901063) (lf 3162467) (lf 129755526299716) (lf 13355901063)) (node (lf 129754989961386) (lf 327704) (lf 129754989961386) (lf 129754989961386)) (node (lf 120410953392339) (lf 8265006131814288850990) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507057856721) (lf 860288695843356722) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 936836693155233928) (lf 878296495806578716) (lf 882808887232200764) (lf 936836693155233928)) (node (lf 101717107957911) (lf 981870486713860124) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 116560715481146) (lf 1777753) (lf 1777753)) (node (lf 17248887001) (lf 9002677715489687502856) (lf 17248887001) (lf 17248887001))) (node (node (lf 6107144219) (lf 1135009371618508858) (lf 6107144219) (lf 6107144219)) (node (lf 106115557187757) (lf 954857684640038952) (lf 106115557187757) (lf 106115557187757)) (node (lf 843877) (lf 8265105231896812109908) (lf 843877) (lf 843877)) (node (lf 2023615) (lf 101161244229644) (lf 2023615) (lf 2023615))) (node (node (lf 15100813469) (lf 6862963493724590800912) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489704943750) (lf 1008926169741606952) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 129757338238988) (lf 16040960235) (lf 16040960235)) (node (lf 3391797) (lf 1098959680724238356) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1138699) (lf 3178869) (lf 134154378182736) (lf 1138699)) (node (lf 3154485265) (lf 95661001654296) (lf 3154485265) (lf 3154485265)) (node (lf 48933972369429) (lf 954863182198259764) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846332147) (lf 107758515617860) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161436819) (lf 1335336) (lf 1098986069003305028) (lf 14161436819)) (node (lf 35737953558553) (lf 9297942725255005323292) (lf 35737953558553) (lf 35737953558553)) (node (lf 104575551798932480008470554) (lf 123158187999296) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599003) (lf 6789203534629336137736) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237020685) (lf 15033983072) (lf 51129237020685) (lf 51129237020685)) (node (lf 532543) (lf 426024) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 9298239996915272777818) (lf 1925315) (lf 1925315)) (node (lf 2105569) (lf 91269397528596) (lf 2105569) (lf 2105569))) (node (node (lf 127005875364007) (lf 963849490866274320) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906463941) (lf 837764092583641132) (lf 15906463941) (lf 15906463941)) (node (lf 13429788193594314407980) (lf 945837291984273428) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3178821) (lf 101166478721066) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 114360618450986) (lf 90117)) (node (lf 1035923583015338118) (lf 102264245534736) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15839396042) (lf 981879282806980652) (lf 15839396042) (lf 15839396042)) (node (lf 132507057873069) (lf 1044916484390510612) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5033517067) (lf 3187075) (lf 134154512400466) (lf 5033517067)) (node (lf 4362461201) (lf 105557411659800) (lf 4362461201) (lf 4362461201)) (node (lf 46734814781461) (lf 954868679756480564) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315731) (lf 1004417079401119814) (lf 16846315731) (lf 16846315731))) (node (node (lf 46731190542357) (lf 138549404860456) (lf 8560262142076933308496) (lf 46731190542357)) (node (lf 35737953443865) (lf 981870486713958428) (lf 35737953443865) (lf 35737953443865)) (node (lf 138003407855771) (lf 7896161332227578953792) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250171) (lf 7969822176946659196936) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280076) (lf 1008919579315667022) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564859) (lf 123151745187880) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 122609640030271) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 107762072190996) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3244369) (lf 134152364916786) (lf 1204363)) (node (lf 90068884532266470469812234) (lf 8043735258429244735504) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092566125265038) (lf 8265006130714777223212) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211023) (lf 13289119814) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301723147) (lf 734172510832263184) (lf 7748515307749944885286) (lf 5301723147)) (node (lf 92487031301390908245950482) (lf 13825064984) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 117112149942421) (lf 1008922871206674484) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549845) (lf 972892974609006674) (lf 16980549845) (lf 16980549845))) (node (node (lf 954848892909928580) (lf 1080958479508570156) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138001260044443) (lf 116558702215196) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725718556701) (lf 131955220676686) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180221) (lf 9932275724) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1319063) (lf 1008885487810838544) (lf 1319063) (lf 1319063)) (node (lf 680003) (lf 1008908577555300392) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 74773166784520) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 7231952420594004721684) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3178845) (lf 115461338054716) (lf 1105927)) (node (lf 7315234859) (lf 954848888546885656) (lf 7315234859) (lf 7315234859)) (node (lf 16175079633) (lf 8265105209906579554348) (lf 16175079633) (lf 16175079633)) (node (lf 62129722695761) (lf 1826908) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1140957193) (lf 94568939094040) (lf 8560226100085774745656) (lf 1140957193)) (node (lf 64324987412501) (lf 1080987063388209176) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215151126) (lf 123157516910646) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896665) (lf 828737101985054728) (lf 16577896665) (lf 16577896665))) (node (node (lf 48929945329673) (lf 131954482479156) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723570860061) (lf 9298140883638609985564) (lf 68723570860061) (lf 68723570860061)) (node (lf 106390194929471084095537232) (lf 8043735292514105196622) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2105595) (lf 14496235532) (lf 2105595) (lf 2105595))) (node (node (lf 2214830097) (lf 864770297587630096) (lf 2214830097) (lf 2214830097)) (node (lf 47834057990151) (lf 16912449576) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282160193960349040680) (lf 111057050353676) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3440927) (lf 8560226080294565445652) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9739988966106397196292) (lf 3211625) (lf 129755660517446) (lf 9739988966106397196292)) (node (lf 96218744414351) (lf 131948911853592) (lf 96218744414351) (lf 96218744414351)) (node (lf 133604958691475) (lf 131953073193006) (lf 133604958691475) (lf 133604958691475)) (node (lf 1085498367919587536) (lf 1099000916973879352) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5570224147) (lf 1008895937198424092) (lf 9002983988851651575868) (lf 5570224147)) (node (lf 135801968418983) (lf 774704901304713244) (lf 135801968418983) (lf 135801968418983)) (node (lf 1549291054346977364) (lf 8043735281518988918842) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1153056760913526968) (lf 103363220307976) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14698127515) (lf 927847087293972544) (lf 14698127515) (lf 14698127515)) (node (lf 139100906021021) (lf 1135001672419213352) (lf 139100906021021) (lf 139100906021021)) (node (lf 106994141370981130044981282) (lf 9298140914424935563348) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067569) (lf 945859281344233484) (lf 8658067569) (lf 8658067569))) (node (node (lf 1335331) (lf 8855211853688846254096) (lf 1335331) (lf 1335331)) (node (lf 12175328513094792527882) (lf 783720896652492844) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943787) (lf 1004400583371014164) (lf 16040943787) (lf 16040943787)) (node (lf 3359035) (lf 101166210285606) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 90119) (lf 3162443) (lf 129753781469226) (lf 90119)) (node (lf 2751782921) (lf 8855301925681393827856) (lf 2751782921) (lf 2751782921)) (node (lf 43435743043599) (lf 7084369473998944649260) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091621) (lf 14966636582) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624369291) (lf 3416479) (lf 134154915053656) (lf 13624369291)) (node (lf 3020234769) (lf 138546787024920) (lf 3020234769) (lf 3020234769)) (node (lf 51133264076821) (lf 1080969471201902644) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007157) (lf 1004417079669555274) (lf 2007157) (lf 2007157))) (node (node (lf 46732801187861) (lf 819749701120606252) (lf 9002984000946279481426) (lf 46732801187861)) (node (lf 33539064487979) (lf 100066027552796) (lf 33539064487979) (lf 33539064487979)) (node (lf 1126021967331868826) (lf 9298113881832055013440) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 70926889558109) (lf 9002839845076273135624) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 846764701413228692) (lf 1080983768276009050) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 4362575929) (lf 864791188308672552) (lf 4362575929) (lf 4362575929)) (node (lf 7852630117) (lf 12818907144) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 115458653700116) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 3195219) (lf 111063023042616) (lf 7158066364012550996100)) (node (lf 129205167038635) (lf 8265105194513416765456) (lf 129205167038635) (lf 129205167038635)) (node (lf 53331750412305) (lf 116559775957036) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194347) (lf 13556768842) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956871) (lf 774708755769425936) (lf 9003074048749571244070) (lf 9731956871)) (node (lf 133603213631667) (lf 15033171992) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704738771093) (lf 1008923970718318644) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986798647) (lf 1062964968028889170) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838675991) (lf 878301994572759086) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150619963546) (lf 131951865233436) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 131955623329876) (lf 1826911) (lf 1826911)) (node (lf 139104664527037) (lf 81370034634764) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1269911) (lf 702640710196887568) (lf 1269911) (lf 1269911)) (node (lf 1728707) (lf 954868679756480552) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 1099000913752653832) (lf 16577798375) (lf 16577798375)) (node (lf 3326229) (lf 7231970434992514236436) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 129754989428796) (lf 9597689991)) (node (lf 7315365933) (lf 1134992876326060056) (lf 7315365933) (lf 7315365933)) (node (lf 1080987069898670224) (lf 9298167914032467279916) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7584161873) (lf 15839256684) (lf 7584161873) (lf 7584161873))) (node (node (lf 5435957257) (lf 117658683621400) (lf 972878680756518968) (lf 5435957257)) (node (lf 64325524299797) (lf 85765396955164) (lf 64325524299797) (lf 64325524299797)) (node (lf 119311441649815) (lf 8265105215404137693238) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577667257) (lf 1062924286097981448) (lf 16577667257) (lf 16577667257))) (node (node (lf 84628054144109948558278664) (lf 864793393975787578) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 35738221912093) (lf 783720896249823272) (lf 35738221912093) (lf 35738221912093)) (node (lf 106390194929471083827036192) (lf 8265105228598277226574) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105535) (lf 16375513100) (lf 2105535) (lf 2105535))) (node (node (lf 4362346521) (lf 963849490866176016) (lf 4362346521) (lf 4362346521)) (node (lf 12027736550504384708614) (lf 981901273039798312) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131957033582820) (lf 115455096930316) (lf 131957033582820) (lf 131957033582820)) (node (lf 3162407) (lf 945837291782946836) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740061028098951421956) (lf 3244397) (lf 129755928952906) (lf 9740061028098951421956)) (node (lf 855780147877691534) (lf 819749693805658136) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929188018558074372242) (lf 8265096203806836424750) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1990771) (lf 891820484734795844) (lf 1990771) (lf 1990771))) (node (node (lf 10403094675) (lf 107213926793256) (lf 7969939303522319876164) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 8264916049926136627228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272279) (lf 8855446063959214129210) (lf 15101272279) (lf 15101272279)) (node (lf 1153055660596461752) (lf 9127559176) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 14698111115) (lf 13825761358) (lf 14698111115) (lf 14698111115)) (node (lf 139100905906333) (lf 927837185984806952) (lf 139100905906333) (lf 139100905906333)) (node (lf 1876163) (lf 8265123247394833252438) (lf 1876163) (lf 1876163)) (node (lf 8657969217) (lf 114355383959564) (lf 8657969217) (lf 8657969217))) (node (node (lf 1368227) (lf 95667175669776) (lf 1368227) (lf 1368227)) (node (lf 15772278987) (lf 95669054717996) (lf 15772278987) (lf 15772278987)) (node (lf 9224444023324234301610) (lf 882786897200971796) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522875) (lf 114360350015526) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138821) (lf 3293515) (lf 107764085456946) (lf 1138821)) (node (lf 57727112241161) (lf 117657408552976) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405666967755) (lf 7084387488397454164012) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091565) (lf 14966734898) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9887580933094851559428) (lf 3359103) (lf 129757942218856) (lf 9887580933094851559428)) (node (lf 7583670289) (lf 1135007169977434136) (lf 7583670289) (lf 7583670289)) (node (lf 64327672045637) (lf 14362001460) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936101522781798484) (lf 1004421477716131914) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 83418980840616371454885892) (lf 11543085091) (lf 8707908156658962727000) (lf 83418980840616371454885892)) (node (lf 103916399648923) (lf 9297996768450533867548) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057755) (lf 9298140903429819285568) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329235005) (lf 9002893888271801679880) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103364831715476) (lf 1135039058432458864) (lf 103364831715476) (lf 103364831715476)) (node (lf 869299194305118368) (lf 963870381587218472) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16443580645) (lf 882780300131205128) (lf 16443580645) (lf 16443580645)) (node (lf 3211529) (lf 129752305074196) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 12348784696) (lf 4630585349)) (node (lf 6862972516324592599178) (lf 8855446040869469945872) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1513262256791076880) (lf 131952938975276) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16040943823) (lf 13959422032) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706443) (lf 10939924496) (lf 846777891189915704) (lf 13892706443)) (node (lf 1089971177395601554) (lf 981901273039798296) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1098997070630109332) (lf 1080987063388209204) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2023639) (lf 1044953867785855064) (lf 2023639) (lf 2023639))) (node (node (lf 14429642899) (lf 1135014320159031342) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026797) (lf 8043735265026314502172) (lf 35738222026797) (lf 35738222026797)) (node (lf 778319) (lf 131955757547606) (lf 778319) (lf 778319)) (node (lf 1153060609606910140) (lf 11945787404) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1237135) (lf 8264843985735028801552) (lf 1237135) (lf 1237135)) (node (lf 1459221259480481796) (lf 1080969471201902632) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911015) (lf 778252) (lf 16040911015) (lf 16040911015)) (node (lf 3490073) (lf 9002857866071852417044) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 118760409858116) (lf 11208351879)) (node (lf 12617883818) (lf 100059182333976) (lf 12617883818) (lf 12617883818)) (node (lf 102157552558725185994768402) (lf 1080959575597154350) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507192107217) (lf 16375513183) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 936836693155233928) (lf 89620666974236) (lf 8707908139066776682552) (lf 936836693155233928)) (node (lf 93694038668630720082395158) (lf 10469310492) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571222) (lf 7822284280641524072506) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443580633) (lf 7748299118475156291592) (lf 16443580633) (lf 16443580633))) (node (node (lf 84628054252200188107194376) (lf 1008908582051905594) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 68723570810925) (lf 864785690750451752) (lf 68723570810925) (lf 68723570810925)) (node (lf 1153045214564909216) (lf 9298140911126400680014) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2056383) (lf 882806686598234124) (lf 2056383) (lf 2056383))) (node (node (lf 6510092321) (lf 6420241635954756255760) (lf 6510092321) (lf 6510092321)) (node (lf 963883583311200390) (lf 1008923970718318632) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315742763) (lf 6376095756) (lf 7315742763) (lf 7315742763)) (node (lf 3178801) (lf 9002983966861419020308) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9195012228) (lf 3285391) (lf 13959397456) (lf 9195012228)) (node (lf 8781505959233624260750) (lf 963864884028997656) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133264076883) (lf 8855446057362144362542) (lf 51133264076883) (lf 51133264076883)) (node (lf 7852679219) (lf 1004418178778546244) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161207443) (lf 102265520603176) (lf 972885277826285636) (lf 14161207443)) (node (lf 31339772813353) (lf 7084333436405832597532) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133398278219) (lf 116561118134336) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 6567788562548890320904) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129237069845) (lf 14630469699) (lf 51129237069845) (lf 51129237069845)) (node (lf 9298023808194401632412) (lf 100059182432296) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1892547) (lf 9298239994716249522262) (lf 1892547) (lf 1892547)) (node (lf 17249050849) (lf 127550328897548) (lf 17249050849) (lf 17249050849))) (node (node (lf 30239724216359) (lf 864770297587728400) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 8855220876281263800364) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930605) (lf 1004413777510744084) (lf 68727060930605) (lf 68727060930605)) (node (lf 3440961) (lf 129753513033766) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 118759201898546) (lf 1138823)) (node (lf 57728185999369) (lf 138548129792016) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532684431) (lf 9297996777246626889772) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906676909) (lf 14966816828) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887652997286160605188) (lf 89619861889040) (lf 6936777503711955402790) (lf 9887652997286160605188)) (node (lf 7583834129) (lf 963875879145439256) (lf 7583834129) (lf 7583834129)) (node (lf 119311307530437) (lf 16912449588) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980549875) (lf 1004418179583852624) (lf 16980549875) (lf 16980549875))) (node (node (lf 85771907383428) (lf 927836092177694764) (lf 85771907383428) (lf 85771907383428)) (node (lf 138001394393243) (lf 8265006121918684200988) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718605853) (lf 116562057658446) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672121417788) (lf 8707836055084459556872) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778267) (lf 79168327057424) (lf 778267) (lf 778267)) (node (lf 1597507) (lf 864793387331960872) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 936823495659749384) (lf 16443547845) (lf 16443547845)) (node (lf 3178765) (lf 7748380189865518874644) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000343173) (lf 3227993) (lf 107764756545596) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 783712100156669976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16174948559) (lf 8265096202707324796972) (lf 16174948559) (lf 16174948559)) (node (lf 16040714415) (lf 14497079384) (lf 16040714415) (lf 16040714415))) (node (node (lf 7600842263877932630150) (lf 1008895936393117712) (lf 8707746009480191049784) (lf 7600842263877932630150)) (node (lf 31339638579221) (lf 1008923970718318616) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 7822284278442500816950) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 129749620613212) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870385950048390) (lf 1597492) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33539064504349) (lf 8265105201110486532124) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827023) (lf 138553095848026) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 13288128524) (lf 1007735) (lf 1007735))) (node (node (lf 1826959) (lf 783705503087001616) (lf 1826959) (lf 1826959)) (node (lf 14295801989) (lf 14362001448) (lf 14295801989) (lf 14295801989)) (node (lf 9076870068535266164902) (lf 97862910623756) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490077) (lf 8560172037099036901396) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3195235) (lf 134153572876356) (lf 13356032135)) (node (lf 129754989961386) (lf 113254932480024) (lf 129754989961386) (lf 129754989961386)) (node (lf 133605092925651) (lf 8855301942174068244526) (lf 133605092925651) (lf 133605092925651)) (node (lf 141303419347153) (lf 1004403883919212594) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 114359947894920) (lf 837759151358033948) (lf 9002893916859104002108) (lf 114359947894920)) (node (lf 135802102669491) (lf 1008892084880736284) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287348821) (lf 117660227125306) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248886969) (lf 91268592222216) (lf 17248886969) (lf 17248886969))) (node (node (lf 6107389979) (lf 1135014320964337722) (lf 6107389979) (lf 6107389979)) (node (lf 106115557187741) (lf 963864884028997672) (lf 106115557187741) (lf 106115557187741)) (node (lf 876645) (lf 8855401042256591503444) (lf 876645) (lf 876645)) (node (lf 1958111) (lf 1062950674377408524) (lf 1958111) (lf 1958111))) (node (node (lf 12953329809) (lf 7084324422609508073488) (lf 12953329809) (lf 12953329809)) (node (lf 1663051) (lf 1135026961187029032) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 12819005460) (lf 16846266603) (lf 16846266603)) (node (lf 3424565) (lf 8707908119275567382548) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1006739467) (lf 3277173) (lf 118761349382226) (lf 1006739467)) (node (lf 7583686701) (lf 864786790262095896) (lf 7583686701) (lf 7583686701)) (node (lf 51132995625029) (lf 12482723892) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662547) (lf 1044942872669577284) (lf 16443662547) (lf 16443662547))) (node (node (lf 7748434236364146507923) (lf 1597480) (lf 9003056050843736145988) (lf 7748434236364146507923)) (node (lf 31339772715033) (lf 837755296490618908) (lf 31339772715033) (lf 31339772715033)) (node (lf 104576584825608357357961242) (lf 131954281152576) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 6936777487219280986120) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569877) (lf 16107462768) (lf 51131384569877) (lf 51131384569877)) (node (lf 516155) (lf 113254932578344) (lf 516155) (lf 516155)) (node (lf 1925283) (lf 9298240000213807661152) (lf 1925283) (lf 1925283)) (node (lf 2105537) (lf 93468420816916) (lf 2105537) (lf 2105537))) (node (node (lf 127005338427527) (lf 1008885487811067920) (lf 127005338427527) (lf 127005338427527)) (node (lf 15906513093) (lf 864785690750517292) (lf 15906513093) (lf 15906513093)) (node (lf 13429788191944845590572) (lf 1004418175557320724) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3195205) (lf 103365502009386) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 118758665027626) (lf 155653)) (node (lf 1035927981061849222) (lf 105562780467216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15839346884) (lf 1008900880973856812) (lf 15839346884) (lf 15839346884)) (node (lf 16980484331) (lf 1062930883168428052) (lf 16980484331) (lf 16980484331))) (node (node (lf 11476787339) (lf 3219847) (lf 14496268376) (lf 11476787339)) (node (lf 7583834159) (lf 426008) (lf 7583834159) (lf 7583834159)) (node (lf 64327135158293) (lf 963875879145439284) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315699) (lf 108858027245638) (lf 16846315699) (lf 16846315699))) (node (node (lf 46732801155093) (lf 138551552344104) (lf 8707836094666878156880) (lf 46732801155093)) (node (lf 12953526455) (lf 1008892084880834588) (lf 12953526455) (lf 12953526455)) (node (lf 138003407790235) (lf 8043735284817523802176) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846119099) (lf 828737104401334280) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736230924) (lf 963886881576763476) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564855) (lf 131948911951912) (lf 1564855) (lf 1564855)) (node (lf 7315726437) (lf 74773166129160) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 108861583835156) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3260753) (lf 103366441533496) (lf 1597579)) (node (lf 102816082665643) (lf 8265096187314162008080) (lf 102816082665643) (lf 102816082665643)) (node (lf 8781650092016033906830) (lf 8855301941074556616748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210991) (lf 13288333382) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301723143) (lf 878287698908119056) (lf 9002893904764476096550) (lf 5301723143)) (node (lf 92487031319405306755432466) (lf 14227767320) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134704470319253) (lf 1080980466318344244) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443547861) (lf 1004421478253002834) (lf 16443547861) (lf 16443547861))) (node (node (lf 116558702747780) (lf 1080971124496269356) (lf 116558702747780) (lf 116558702747780)) (node (lf 7010609527555859234970) (lf 117658213859356) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12839492374438441861204) (lf 117661971955796) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224719085) (lf 828743699054886924) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1319055) (lf 1080943082922508304) (lf 1319055) (lf 1319055)) (node (lf 1614019) (lf 1135009369000722472) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 122604674056200) (lf 7986798663) (lf 7986798663)) (node (lf 3178773) (lf 7748461254658811691028) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617319431) (lf 3244381) (lf 118759872987196) (lf 2617319431)) (node (lf 33538124898317) (lf 981870486713761816) (lf 33538124898317) (lf 33538124898317)) (node (lf 15101206673) (lf 8265123224305089069100) (lf 15101206673) (lf 15101206673)) (node (lf 7584194665) (lf 15570821224) (lf 7584194665) (lf 7584194665))) (node (node (lf 44531361882121) (lf 107213926793240) (lf 8707800052675719594040) (lf 44531361882121)) (node (lf 33538930286613) (lf 1135030259721961496) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748167) (lf 131953610063926) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577896633) (lf 846751500762972168) (lf 16577896633) (lf 16577896633))) (node (node (lf 48932092846101) (lf 138549404860468) (lf 48932092846101) (lf 48932092846101)) (node (lf 35738221977645) (lf 8855446047466539712540) (lf 35738221977645) (lf 35738221977645)) (node (lf 106389051217826615441096736) (lf 8265096221399022469198) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2105591) (lf 753676) (lf 2105591) (lf 2105591))) (node (node (lf 4362346525) (lf 9664004112) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504854511682) (lf 954876376337989672) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1621353597059760168) (lf 122609103093772) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3473695) (lf 8707800032884510294036) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9740061023700435124228) (lf 3309929) (lf 134153707094086) (lf 9740061023700435124228)) (node (lf 131403384971431) (lf 138546786926616) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361377491) (lf 7896134300734210031662) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153054011731837136) (lf 882808887433527356) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5570256915) (lf 1080953531236483100) (lf 1098981670956793916) (lf 5570256915)) (node (lf 7010591510958326464662) (lf 94568469331996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549287205854937112) (lf 8265096210403906191418) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 1153056760913395896) (lf 107761266884616) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 12550627475) (lf 981890282822516800) (lf 12550627475) (lf 12550627475)) (node (lf 106115557073053) (lf 95661001654312) (lf 106115557073053) (lf 106115557073053)) (node (lf 1892581) (lf 8855446078252865290324) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 972880879511109644) (lf 8658067553) (lf 8658067553))) (node (node (lf 319523) (lf 9297933711458680799248) (lf 319523) (lf 319523)) (node (lf 12175328519691862294538) (lf 6715398563727063498796) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250187) (lf 828743701672427540) (lf 16846250187) (lf 16846250187)) (node (lf 3391803) (lf 103365233573926) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155659) (lf 3195211) (lf 134151828045866) (lf 155659)) (node (lf 7046766631) (lf 9298023783451228373008) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644900102929465358) (lf 100067101294636) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177957) (lf 12819185706) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624500363) (lf 3441021) (lf 15570108508) (lf 13624500363)) (node (lf 7583670313) (lf 12214255640) (lf 7583670313) (lf 7583670313)) (node (lf 64327403610181) (lf 1135012667535654964) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329415221) (lf 945866978798223434) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 83418980732527781374738436) (lf 837764099630121004) (lf 1098993765584699474) (lf 83418980732527781374738436)) (node (lf 94905178124558541550665754) (lf 7084387479601361141788) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126021967331803290) (lf 8265105220901695832128) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 70926889558077) (lf 7674692286165279014920) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 87971467575444) (lf 1080983770423492698) (lf 87971467575444) (lf 87971467575444)) (node (lf 96718788228421268288241696) (lf 12214255656) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693637) (lf 9127583752) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 118757188632596) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3227987) (lf 114361557975096) (lf 1089541)) (node (lf 129204227498123) (lf 8855401004873196158992) (lf 129204227498123) (lf 129204227498123)) (node (lf 62127843434513) (lf 117659287601196) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194343) (lf 14966931530) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745239183) (lf 89619861766160) (lf 6789203553321033809962) (lf 11745239183)) (node (lf 133603213598867) (lf 16107044888) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704470204565) (lf 1080981565829988404) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986667575) (lf 1099000918718709842) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838659603) (lf 11678277678) (lf 5838659603) (lf 5838659603)) (node (lf 9224227823600260169882) (lf 138548935098396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 138552693194836) (lf 794719) (lf 794719)) (node (lf 1153060609606975724) (lf 1044916484389896204) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1269903) (lf 7084252365015470014480) (lf 1269903) (lf 1269903)) (node (lf 1613893) (lf 963875879145439272) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 81370235961356) (lf 15638257863) (lf 15638257863)) (node (lf 3375385) (lf 7674692292762348781588) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134560903) (lf 3408225) (lf 134153036005436) (lf 10134560903)) (node (lf 7315234829) (lf 94560953106456) (lf 7315234829) (lf 7315234829)) (node (lf 1728595) (lf 9298239971626505338924) (lf 1728595) (lf 1728595)) (node (lf 8657969233) (lf 15838576735) (lf 8657969233) (lf 8657969233))) (node (node (lf 114908697059465) (lf 117660831105048) (lf 8560262128882793775160) (lf 114908697059465)) (node (lf 93091568025198314593337364) (lf 819740897712603164) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 8855401025763917086774) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248985321) (lf 81372987424776) (lf 17248985321) (lf 17248985321))) (node (node (lf 84628054252200188107210772) (lf 12483584058) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723839311917) (lf 94561490010152) (lf 68723839311917) (lf 68723839311917)) (node (lf 123709622460577) (lf 9298122896727891165262) (lf 123709622460577) (lf 123709622460577)) (node (lf 2056439) (lf 936842186350477324) (lf 2056439) (lf 2056439))) (node (node (lf 6509830169) (lf 1008885487810969616) (lf 6509830169) (lf 6509830169)) (node (lf 127008023109831) (lf 1008922871206674472) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 122609640030220) (lf 1925227) (lf 1925227)) (node (lf 3162411) (lf 9002956945263654748180) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79174032212100) (lf 3260781) (lf 134153975529546) (lf 79174032212100)) (node (lf 1071961176664260774) (lf 864785690750451736) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206032956583854226) (lf 8855392014166615818286) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986913395) (lf 909834883244310596) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013707411) (lf 95668450738216) (lf 945863680062013508) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 8855211860285916020764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 9298167921729048674362) (lf 15101272277) (lf 15101272277)) (node (lf 2056315) (lf 127552476479496) (lf 2056315) (lf 2056315))) (node (node (lf 14698373275) (lf 13826023502) (lf 14698373275) (lf 14698373275)) (node (lf 864795044787617948) (lf 954858784151683112) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1876131) (lf 9298140915524447191126) (lf 1876131) (lf 1876131)) (node (lf 8657838145) (lf 115454895603724) (lf 8657838145) (lf 8657838145))) (node (node (lf 1400995) (lf 8264925050528321617936) (lf 1400995) (lf 1400995)) (node (lf 13893197963) (lf 7822203208151649861676) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 1004410478975811604) (lf 1941613) (lf 1941613)) (node (lf 3350935) (lf 118758396592166) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 108863597101106) (lf 1204357)) (node (lf 3825541129) (lf 119856431841296) (lf 3825541129) (lf 3825541129)) (node (lf 131405666967751) (lf 102266124582956) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175177901) (lf 12348547128) (lf 16175177901) (lf 16175177901))) (node (node (lf 9887652990688889487364) (lf 3383707) (lf 134155988795496) (lf 9887652990688889487364)) (node (lf 4362412049) (lf 1008908577555300376) (lf 4362412049) (lf 4362412049)) (node (lf 51132995510293) (lf 14630469684) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724904574675183108148) (lf 111057050501194) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 83418980840616371656237060) (lf 11544059948) (lf 1099005860212703324) (lf 83418980840616371656237060)) (node (lf 138001394393267) (lf 105563585773596) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555816989) (lf 8855446067257749012544) (lf 53332555816989) (lf 53332555816989)) (node (lf 68726792364093) (lf 7969930263337716285448) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 270359) (lf 1135039060579942512) (lf 270359) (lf 270359)) (node (lf 1153027620231151800) (lf 1008906378532012072) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241477) (lf 1004410478170505224) (lf 15638241477) (lf 15638241477)) (node (lf 3227913) (lf 134150351650836) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409392645) (lf 3408215) (lf 127555697705016) (lf 1409392645)) (node (lf 8633913991695816810658) (lf 9298239956233342550032) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1513271052884099088) (lf 138550008840236) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16040943791) (lf 14966980688) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222791) (lf 13087408144) (lf 8707709980683172020280) (lf 11745222791)) (node (lf 1089973376418857106) (lf 1008922871206674456) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9002984002601856041108) (lf 1135030259721961524) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023607) (lf 1062968266563772504) (lf 2023607) (lf 2023607))) (node (node (lf 12282159239) (lf 102265520603188) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026781) (lf 8265096193911231774748) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843423) (lf 138552827412566) (lf 1843423) (lf 1843423)) (node (lf 1139548161054703804) (lf 12348489740) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1564823) (lf 8855139796094808195088) (lf 1564823) (lf 1564823)) (node (lf 11953940565910645915652) (lf 1135012667535654952) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 1826828) (lf 16577781959) (lf 16577781959)) (node (lf 3375389) (lf 7748515297854340235284) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 13154091076) (lf 13355835527)) (node (lf 129754989961386) (lf 102258474024984) (lf 129754989961386) (lf 129754989961386)) (node (lf 102158438002440724053245970) (lf 105564793733166) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507192074449) (lf 16376389748) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114358941237384) (lf 107212853018652) (lf 9003074058645175894072) (lf 114358941237384)) (node (lf 93696104730989123407855638) (lf 954848888546983964) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 8265006138411358617658) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443580601) (lf 666607517815701512) (lf 16443580601) (lf 16443580601))) (node (node (lf 1269787) (lf 1080966176089964602) (lf 1269787) (lf 1269787)) (node (lf 68723570810909) (lf 11543085096) (lf 68723570810909) (lf 68723570810909)) (node (lf 1153045214564843680) (lf 9298167932724164952142) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2023663) (lf 936849882931986444) (lf 2023663) (lf 2023663))) (node (node (lf 10805813393) (lf 774698304234946576) (lf 10805813393) (lf 10805813393)) (node (lf 1035941177349128326) (lf 1080981565829988392) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8255266891) (lf 127550328922124) (lf 8255266891) (lf 8255266891)) (node (lf 3326257) (lf 1044916484390486036) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9664798854) (lf 3457393) (lf 127557308317776) (lf 9664798854)) (node (lf 3154485289) (lf 1008900880973791256) (lf 3154485289) (lf 3154485289)) (node (lf 48933972369477) (lf 9298239972726016966702) (lf 48933972369477) (lf 48933972369477)) (node (lf 7718199347) (lf 972885278027612228) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013756563) (lf 105564055535656) (lf 9002983993249698086980) (lf 12013756563)) (node (lf 31339772813337) (lf 95667980976156) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398212635) (lf 117660629778496) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599027) (lf 6789149491433807593480) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129505521677) (lf 14631329882) (lf 51129505521677) (lf 51129505521677)) (node (lf 1135011022429847708) (lf 102258474123304) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1892515) (lf 8855446081551400173658) (lf 1892515) (lf 1892515)) (node (lf 17249050817) (lf 129749620588556) (lf 17249050817) (lf 17249050817))) (node (node (lf 88859811084653856798556166) (lf 9664102416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027415749) (lf 9297942734051098345516) (lf 14027415749) (lf 14027415749)) (node (lf 68726792429613) (lf 936830092729516052) (lf 68726792429613) (lf 68726792429613)) (node (lf 3506497) (lf 134151559610406) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204359) (lf 3539279) (lf 11946131506) (lf 1204359)) (node (lf 1400875) (lf 7896134284241535614992) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 105564659515436) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484269) (lf 13154902084) (lf 16980484269) (lf 16980484269))) (node (node (lf 1171471) (lf 94568939282476) (lf 8707664934791293583398) (lf 1171471)) (node (lf 11215908652483279650832) (lf 1008911876090232856) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 134704738771155) (lf 954876376337989684) (lf 134704738771155) (lf 134704738771155)) (node (lf 16443662549) (lf 1004421478118785104) (lf 16443662549) (lf 16443662549))) (node (node (lf 954848892909928580) (lf 981879287706239020) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 102816351084699) (lf 8855301932278463594524) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057749) (lf 117661569302606) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792886373586534460) (lf 1044909887320719368) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 778263) (lf 864770297587499024) (lf 778263) (lf 778263)) (node (lf 565315) (lf 12482723880) (lf 565315) (lf 565315)) (node (lf 1099008067021611204) (lf 1004418174752014344) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3244301) (lf 8707610881700160389140) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3277145) (lf 108864268189756) (lf 13221568645)) (node (lf 1417261) (lf 85765396856856) (lf 1417261) (lf 1417261)) (node (lf 14027448465) (lf 8855392013067104190508) (lf 14027448465) (lf 14027448465)) (node (lf 8855513644349823500462) (lf 14496292952) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187857) (lf 1080953530431176720) (lf 9002893914660080746552) (lf 1187857)) (node (lf 64325255864371) (lf 1080981565829988376) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106587207) (lf 8265006136212335362102) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781943) (lf 134155384815708) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759301653) (lf 116561319460916) (lf 31337759301653) (lf 31337759301653)) (node (lf 68723570860085) (lf 8855401011470265925660) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 131956428636256) (lf 1843297) (lf 1843297)) (node (lf 1007727) (lf 13556596748) (lf 1007727) (lf 1007727))) (node (node (lf 8191210140627507527822) (lf 79168327188496) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15369543813) (lf 14630469672) (lf 15369543813) (lf 15369543813)) (node (lf 1908841) (lf 103360468844556) (lf 1908841) (lf 1908841)) (node (lf 3522845) (lf 9002893894868871446548) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 114362497499206) (lf 7305658333200028598407)) (node (lf 15839232173) (lf 116553870016536) (lf 15839232173) (lf 15839232173)) (node (lf 118211795902611) (lf 9298023799943902789678) (lf 118211795902611) (lf 118211795902611)) (node (lf 141303419314385) (lf 1004418177570586674) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1204243) (lf 864780749122306076) (lf 936852082760745020) (lf 1204243)) (node (lf 101717107859607) (lf 1080949679992406044) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603545) (lf 119859250413626) (lf 48934106603545) (lf 48934106603545)) (node (lf 17248755897) (lf 93467615510536) (lf 17248755897) (lf 17248755897))) (node (node (lf 10537361555) (lf 12885426211) (lf 10537361555) (lf 10537361555)) (node (lf 139101174472891) (lf 981879282806915112) (lf 139101174472891) (lf 139101174472891)) (node (lf 942181) (lf 9298122900026426048596) (lf 942181) (lf 942181)) (node (lf 1958079) (lf 1098979471933243404) (lf 1958079) (lf 1958079))) (node (node (lf 15100813457) (lf 94567664025616) (lf 15100813457) (lf 15100813457)) (node (lf 50033081278475) (lf 1080987063388209192) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726091) (lf 9932890132) (lf 15906726091) (lf 15906726091)) (node (lf 3359031) (lf 9003056024455457079316) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1812045835) (lf 3309941) (lf 14093615186) (lf 1812045835)) (node (lf 4362461225) (lf 11677319192) (lf 4362461225) (lf 4362461225)) (node (lf 64327672045651) (lf 1008908577555300404) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662515) (lf 1062957271447494724) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 123156241842216) (lf 1062960569982353482) (lf 1220629)) (node (lf 35737953542185) (lf 864776894657495068) (lf 35737953542185) (lf 35737953542185)) (node (lf 104576584825608357357895706) (lf 138551351017536) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 7969795155348894924808) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569869) (lf 16107724912) (lf 51131384569869) (lf 51131384569869)) (node (lf 516151) (lf 116553870114856) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 105013293342740) (lf 1990851) (lf 1990851)) (node (lf 17248952545) (lf 97866467393556) (lf 17248952545) (lf 17248952545))) (node (node (lf 127005875298439) (lf 1080943082922737680) (lf 127005875298439) (lf 127005875298439)) (node (lf 129756332376260) (lf 11543150636) (lf 129756332376260) (lf 129756332376260)) (node (lf 13429788193594314358828) (lf 972858889748545556) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3227973) (lf 107763548586026) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 11409260586) (lf 286725)) (node (lf 8486322024707295297670) (lf 7822284257551779889168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15839396036) (lf 1080958476085526572) (lf 15839396036) (lf 15839396036)) (node (lf 139104127639725) (lf 1099000914557960212) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624270987) (lf 3375485) (lf 127557845188696) (lf 13624270987)) (node (lf 7583686673) (lf 123151745187864) (lf 7583686673) (lf 7583686673)) (node (lf 51133264076869) (lf 981890277923356724) (lf 51133264076869) (lf 51133264076869)) (node (lf 16309182643) (lf 1062958370959122502) (lf 16309182643) (lf 16309182643))) (node (node (lf 29139004465157) (lf 94568939159596) (lf 1098992666073071696) (lf 29139004465157)) (node (lf 12886417590) (lf 1080949679992504348) (lf 12886417590) (lf 12886417590)) (node (lf 1126021967331868874) (lf 8265096213702441074752) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9298289549712696230074) (lf 8560117987306438590472) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914386186389) (lf 1008923975214694486) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564847) (lf 138546787024936) (lf 1564847) (lf 1564847)) (node (lf 7852597349) (lf 666607518017028104) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 111060607123476) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 3342673) (lf 107764488110136) (lf 1335443)) (node (lf 96218878664843) (lf 8855391997673941401616) (lf 96218878664843) (lf 96218878664843)) (node (lf 1712209) (lf 9298023798844391161900) (lf 1712209) (lf 1712209)) (node (lf 7449927727) (lf 14966898758) (lf 7449927727) (lf 7449927727))) (node (node (lf 5301985295) (lf 89619861667856) (lf 9002956955159259398182) (lf 5301985295)) (node (lf 92487031319406406267060242) (lf 14362001432) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 134704738771141) (lf 1135023662652096564) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664461525) (lf 115455097012306) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1237015) (lf 1135001675037114412) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029098) (lf 119857237147676) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12839366271999406669852) (lf 119860995244116) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224719037) (lf 945837291111350284) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1564833) (lf 702640709391581200) (lf 1564833) (lf 1564833)) (node (lf 1630403) (lf 12885426216) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 1044909887320743944) (lf 6912794663) (lf 6912794663)) (node (lf 3195157) (lf 828743701471100948) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764803079) (lf 3277149) (lf 12617220156) (lf 4764803079)) (node (lf 59926403964941) (lf 1008892084880637976) (lf 59926403964941) (lf 59926403964941)) (node (lf 16174948497) (lf 9298140892434703007788) (lf 16174948497) (lf 16174948497)) (node (lf 7584194641) (lf 15570108511) (lf 7584194641) (lf 7584194641))) (node (node (lf 2214731789) (lf 286744) (lf 945857082992246840) (lf 2214731789)) (node (lf 64325524332597) (lf 774704900767809564) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804250415315) (lf 138550679928886) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577798361) (lf 972852292208394248) (lf 16577798361) (lf 16577798361))) (node (node (lf 48932092846089) (lf 13087719478) (lf 48932092846089) (lf 48932092846089)) (node (lf 35738221977629) (lf 9298167905236374257692) (lf 35738221977629) (lf 35738221977629)) (node (lf 106390194929471084095537184) (lf 9298113889528636407886) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105583) (lf 15570108428) (lf 2105583) (lf 2105583))) (node (node (lf 6509830173) (lf 927820693310341136) (lf 6509830173) (lf 6509830173)) (node (lf 12027664488512300269574) (lf 1008919572671741992) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175145191) (lf 114355585286156) (lf 16175145191) (lf 16175145191)) (node (lf 3490079) (lf 9002947938064399990804) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740061028098481635332) (lf 3342697) (lf 118760812511306) (lf 9740061028098481635332)) (node (lf 131403384971407) (lf 783720896249823256) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929206034056162730178) (lf 7896161322331974303790) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1153054011731804368) (lf 909830485197799484) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5570453523) (lf 1135014318951071772) (lf 7748569367438147846212) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 7822194192156302082076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509781) (lf 9298113878533520130106) (lf 123709622509781) (lf 123709622509781)) (node (lf 1108019664322756792) (lf 114358336749576) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 14698111123) (lf 1080969474624847936) (lf 14698111123) (lf 14698111123)) (node (lf 139101174472877) (lf 864786790262095912) (lf 139101174472877) (lf 139101174472877)) (node (lf 1925349) (lf 9298167936022699835476) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 1044938474622779404) (lf 8658067521) (lf 8658067521))) (node (node (lf 352291) (lf 783705503489703952) (lf 352291) (lf 352291)) (node (lf 99740291233317385788735498) (lf 6862972516317008347180) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250155) (lf 1004403881905946644) (lf 16846250155) (lf 16846250155)) (node (lf 3440955) (lf 107763280150566) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 101167015591986) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 113259361976336) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929432590) (lf 7822239236948668891180) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057823917) (lf 14966669354) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 909820593553129611) (lf 3506557) (lf 15838576732) (lf 909820593553129611)) (node (lf 4362444817) (lf 954863182198259736) (lf 4362444817) (lf 4362444817)) (node (lf 48933972254741) (lf 13825065012) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329300533) (lf 1004418179181199434) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 83418980840616371656237074) (lf 878304193461829676) (lf 9003056058540317540434) (lf 83418980840616371656237074)) (node (lf 94905178124558541550600218) (lf 8264979100320919928860) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956382669815962) (lf 8855401031261475225664) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 846751502910849032) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 103364831715482) (lf 1080987068958376032) (lf 103364831715482) (lf 103364831715482)) (node (lf 106115557171361) (lf 927841584031383592) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852564549) (lf 14966390792) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 9932865556) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 3277139) (lf 115461069619256) (lf 872488965)) (node (lf 102816082649227) (lf 8265123208911926280208) (lf 102816082649227) (lf 102816082649227)) (node (lf 62128917192721) (lf 119858310889516) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194319) (lf 13959299135) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892722831) (lf 837759150552727568) (lf 8707691958588081111082) (lf 13892722831)) (node (lf 837769598262853778) (lf 16912449560) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098997070630109380) (lf 1008926169741606964) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2023667) (lf 118753631895640) (lf 2023667) (lf 2023667))) (node (node (lf 5838921751) (lf 13087653934) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 8043708243428550230044) (lf 1548349) (lf 1548349)) (node (lf 778331) (lf 119861129461846) (lf 778331) (lf 778331)) (node (lf 9445872513900345131196) (lf 11140382732) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1564827) (lf 85771570872336) (lf 1564827) (lf 1564827)) (node (lf 1459221260487139394) (lf 981890277923356712) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15638257831) (lf 122605478772748) (lf 15638257831) (lf 15638257831)) (node (lf 3408153) (lf 7969840197942238478356) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208302727) (lf 3440993) (lf 114362363281476) (lf 11208302727)) (node (lf 59927477723149) (lf 95660598951960) (lf 59927477723149) (lf 59927477723149)) (node (lf 50033618231379) (lf 864786790262145070) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991999184976) (lf 15839518828) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 114909770817673) (lf 123156241842200) (lf 1062950674377703480) (lf 114909770817673)) (node (lf 11363716799950966136852) (lf 837755296490520604) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 9076798002144061571270) (lf 8855446061760190873654) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248985305) (lf 6936642379230459625480) (lf 17248985305) (lf 17248985305))) (node (node (lf 84628054252196339615170568) (lf 12482797626) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 68723839311901) (lf 819749693805658152) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564909264) (lf 8265123242996786741326) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 2056431) (lf 846774590507466764) (lf 2056431) (lf 2056431))) (node (node (lf 4362346513) (lf 1080943082922639376) (lf 4362346513) (lf 4362346513)) (node (lf 118211393151111) (lf 1080980466318344232) (lf 118211393151111) (lf 118211393151111)) (node (lf 8255283307) (lf 118753631862796) (lf 8255283307) (lf 8255283307)) (node (lf 3309867) (lf 972858889547218964) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79174032212100) (lf 3309933) (lf 115462680232016) (lf 79174032212100)) (node (lf 1071961176664260750) (lf 11543085080) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929206034056095482002) (lf 8855401021365870575662) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255348851) (lf 936856481008582724) (lf 8255348851) (lf 8255348851))) (node (node (lf 14161191059) (lf 3489988643) (lf 8560235113882099269700) (lf 14161191059)) (node (lf 1515577) (lf 9297933718055750565916) (lf 1515577) (lf 1515577)) (node (lf 123159866687700) (lf 9298239979323086733370) (lf 123159866687700) (lf 123159866687700)) (node (lf 8389615707) (lf 129751499767816) (lf 8389615707) (lf 8389615707))) (node (node (lf 8043618171440365453450) (lf 14228676692) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1135012671898730668) (lf 1008901980485435432) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1925351) (lf 8855446079352376918102) (lf 1925351) (lf 1925351)) (node (lf 2105597) (lf 1098993765584617484) (lf 2105597) (lf 2105597))) (node (node (lf 1466531) (lf 8855220860888101011472) (lf 1466531) (lf 1466531)) (node (lf 14698504331) (lf 8043564137036567134252) (lf 14698504331) (lf 14698504331)) (node (lf 68727060930667) (lf 891794096455729172) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375425) (lf 11140825126) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335429) (lf 3440975) (lf 111062620389426) (lf 1335429)) (node (lf 7046897705) (lf 123154966773776) (lf 7046897705) (lf 7046897705)) (node (lf 114912858267791) (lf 7822257251347178405932) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484325) (lf 12819300408) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887652997286160605194) (lf 3506559) (lf 134156257230956) (lf 9887652997286160605194)) (node (lf 7583834153) (lf 12885426200) (lf 7583834153) (lf 7583834153)) (node (lf 64327672045589) (lf 15033172020) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434676543674628493180980) (lf 1044946171204460618) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 117108525670547) (lf 11543273516) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916399583387) (lf 7822284264148849655836) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605909) (lf 9298167925027583557696) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419772) (lf 936823495458422792) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 778273) (lf 702640708586242064) (lf 778273) (lf 778273)) (node (lf 1153027620231151776) (lf 1080963973643681832) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16443613413) (lf 891817738707189768) (lf 16443613413) (lf 16443613413)) (node (lf 3293449) (lf 6936723450620822208532) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 129754720993336) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 85764591550488) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12396716473473078771728) (lf 7896161321232462676012) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16040911055) (lf 14093639762) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706439) (lf 927831143100301328) (lf 7748515317645549535288) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 1080980466318344216) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098995421161226388) (lf 102266795671606) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880279) (lf 1099000919121363032) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642887) (lf 105564055535668) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311931) (lf 8855392004271011168284) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827035) (lf 123159932829786) (lf 1827035) (lf 1827035)) (node (lf 1153060609204256956) (lf 12616957964) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1826967) (lf 9297861653864642740240) (lf 1826967) (lf 1826967)) (node (lf 11953940565910645915652) (lf 13825065000) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 105014769303564) (lf 16577781927) (lf 16577781927)) (node (lf 3391773) (lf 7969876226739257507860) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 127556503011396) (lf 11208417415)) (node (lf 15839109290) (lf 105557411561496) (lf 15839109290) (lf 15839109290)) (node (lf 102158438020455122562727954) (lf 7822284274044454305838) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141303419347177) (lf 882798991828877354) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 114359947894926) (lf 774708756574732316) (lf 7969876248729490063420) (lf 114359947894926)) (node (lf 101717107957927) (lf 963856087935942684) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 8855301948771138011194) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443449529) (lf 8707529810309797806088) (lf 16443449529) (lf 16443449529))) (node (node (lf 3959660571) (lf 1080971125435793466) (lf 3959660571) (lf 3959660571)) (node (lf 68723570745373) (lf 927836086473162792) (lf 68723570745373) (lf 68723570745373)) (node (lf 9445746397715736690848) (lf 8043744303011894837332) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 2023647) (lf 972878680487821324) (lf 2023647) (lf 2023647))) (node (node (lf 12953329821) (lf 6715389541134645952528) (lf 12953329821) (lf 12953329821)) (node (lf 1035945575395639430) (lf 1135024762163740712) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7181262891) (lf 129749620613132) (lf 7181262891) (lf 7181262891)) (node (lf 3162419) (lf 1062930883168403476) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9664798852) (lf 3482023) (lf 129756331606096) (lf 9664798852)) (node (lf 4362461229) (lf 1080958476085461016) (lf 4362461229) (lf 4362461229)) (node (lf 64327403610195) (lf 12214255668) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577896691) (lf 1004421477313478724) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161240211) (lf 327715) (lf 1044942872669552708) (lf 14161240211)) (node (lf 35737953558569) (lf 8855220867485170778140) (lf 35737953558569) (lf 35737953558569)) (node (lf 67626072694811) (lf 119859653066816) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980599019) (lf 8560036922513145774088) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537050976269) (lf 15033720928) (lf 33537050976269) (lf 33537050976269)) (node (lf 1135012671898615964) (lf 105557411659816) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1990891) (lf 9298167939321234718810) (lf 1990891) (lf 1990891)) (node (lf 2105585) (lf 134148203970572) (lf 2105585) (lf 2105585))) (node (node (lf 100617059360903) (lf 954842291477315600) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906513099) (lf 819749693805723692) (lf 15906513099) (lf 15906513099)) (node (lf 13429734148749317144620) (lf 1004417076045676564) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3547567) (lf 97867943788586) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3178833) (lf 127555295051826) (lf 1335431)) (node (lf 32438747504683) (lf 8043708236831480463376) (lf 32438747504683) (lf 32438747504683)) (node (lf 8191291231262545068174) (lf 7822284272944942678060) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007368016167084) (lf 13154115652) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3154255887) (lf 10939293748) (lf 6936804525309719674918) (lf 3154255887)) (node (lf 1466419) (lf 1080969471201902616) (lf 1466419) (lf 1466419)) (node (lf 119311307530389) (lf 1008919572671742004) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664576213) (lf 114355585384528) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 116558702747794) (lf 1008900885470511148) (lf 116558702747794) (lf 116558702747794)) (node (lf 138001260109995) (lf 9298023790048298139676) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555767837) (lf 119860592590926) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067245805) (lf 1062924286098636808) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 86441664369572614215221262) (lf 9663873040) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 581699) (lf 954865381221548072) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 972852292678778888) (lf 1892455) (lf 1892455)) (node (lf 3260685) (lf 9002758786880050085908) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 111063291478076) (lf 13221666949)) (node (lf 4094009387) (lf 864776894657298456) (lf 4094009387) (lf 4094009387)) (node (lf 123709085573265) (lf 9298113870836938735660) (lf 123709085573265) (lf 123709085573265)) (node (lf 1974385) (lf 14967046232) (lf 1974385) (lf 1974385))) (node (node (lf 1140973581) (lf 1134996725959720976) (lf 8707773031077955321912) (lf 1140973581)) (node (lf 33538661834773) (lf 1008926169741606936) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106488855) (lf 9298023804341949300790) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577650871) (lf 666607512983797768) (lf 16577650871) (lf 16577650871))) (node (node (lf 31338296188949) (lf 123156241842228) (lf 31338296188949) (lf 31338296188949)) (node (lf 33539064438813) (lf 8265123215508996046876) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555800657) (lf 138553498501216) (lf 53332555800657) (lf 53332555800657)) (node (lf 1007711) (lf 13959299084) (lf 1007711) (lf 1007711))) (node (node (lf 1318945) (lf 819734300642836496) (lf 1318945) (lf 1318945)) (node (lf 1026937276495052932) (lf 15033172008) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1621357445551800420) (lf 107758515421196) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3359007) (lf 7748569341049868779540) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3342691) (lf 118760544075846) (lf 1122313)) (node (lf 1433647) (lf 117653515862040) (lf 1433647) (lf 1433647)) (node (lf 133605361361107) (lf 116559910174766) (lf 133605361361107) (lf 133605361361107)) (node (lf 9445818464107210014928) (lf 1099000916571226162) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 3422724115) (lf 13087506460) (lf 945859282015502396) (lf 3422724115)) (node (lf 135802102669479) (lf 1134992876326158364) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348761) (lf 123157785346106) (lf 53332287348761) (lf 53332287348761)) (node (lf 15638143161) (lf 97865662087176) (lf 15638143161) (lf 15638143161))) (node (node (lf 10537361547) (lf 12886237248) (lf 10537361547) (lf 10537361547)) (node (lf 103916399599773) (lf 1008900880973791272) (lf 103916399599773) (lf 103916399599773)) (node (lf 876647) (lf 8265123246295321624660) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 909830483788398604) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 15101075617) (lf 7822194185559232315408) (lf 15101075617) (lf 15101075617)) (node (lf 12175328519692063694914) (lf 1135030259721961512) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15906726059) (lf 14966489108) (lf 15906726059) (lf 15906726059)) (node (lf 3424567) (lf 93469628776486) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2885787659) (lf 3252619) (lf 127557442535506) (lf 2885787659)) (node (lf 3154452497) (lf 1080959575597105176) (lf 3154452497) (lf 3154452497)) (node (lf 51132995624981) (lf 1135009369000722484) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880275) (lf 1099000917779185732) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004465171) (lf 131952334995496) (lf 9003056054142271029322) (lf 29139004465171)) (node (lf 35737953542169) (lf 10469408796) (lf 35737953542169) (lf 35737953542169)) (node (lf 138003407855819) (lf 8043708263219759530048) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315707) (lf 6936804508817045258248) (lf 16846315707) (lf 16846315707))) (node (node (lf 85835946946058649289785356) (lf 16913031292) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516143) (lf 117653515960360) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 1826879) (lf 1990819) (lf 1990819)) (node (lf 17248952513) (lf 101165002326036) (lf 17248952513) (lf 17248952513))) (node (node (lf 819750800901554310) (lf 1134986279256490000) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13960298692) (lf 954857684640104492) (lf 13960298692) (lf 13960298692)) (node (lf 139104396091627) (lf 1004421474092253204) (lf 139104396091627) (lf 139104396091627)) (node (lf 3260741) (lf 108863060230186) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p33540 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14322a8c5350aa1153e29a854e8aab14d42aa5241874e490290dc3ab243547fe0f691fea3ab075c8ea516d8a7245b28cdc1ef233545ee1c2917a8bfb07ac2fe52578c62199a92ac14d24a7213c3d8c8810f6109be0ff82050b6609ba928c1bb0ebd1f063e0819ea49f00e41da51e5a3ca0ed23efc8810fbd49363188660a4971a541da90a5900221f27cccf99214949260eb8396a48f1ea443e52458b6e16bc37152438ebe09a40de524180b616e41ec523f816a02c401543b5873a0ed291ec5730042080a91cc52d0eda151a907c28b051a282a851c76d09c2147c0818ed5237248e27cdcf9b08ee12442468fb49f373e6c24284811f6d3e6e7e4849921d532e665c8f9b14b20be45c64f9b8606483a65cca9719720bec5d3446b875611aa7cccf991f3612648514f99890a12047cc523b870e02b48ad5239838a0cd491bc157030148d624290eca1df126424290eea467071c42b81810f7b1fdc3de523182b61bcc22784faa45f1bec1935213a42641447c1847f20a9152e296854a877f00f41df4f0f8c5a18ac2c04ed58a5a071c28f85469d9f3b3c76a817b02fa3afa76aced502ee3b22767cecf1d8a05e4787522d9f7a43d423c90f0a4573f6487c8483221948a63a2874d0e59429e1ce8039022247941da446b8d0e11aa852cf9f214e120c852446b81f211aa194c38306511f463f687d0a44f03bc2365225a4324872911c01d00d94886910847b08e6414a910d07b090e414290fce431c7211cc71f521d809e081290dc5370a72119a90cc5b70b661d7a151c1e90545485e1d580ef08d5485637d8328a427484c7c5847b1f1d484e24a848320f948461d5846aa41f2a3417b8a96a41b21943cbc8490f2d482e01d8072a4130bac09a8072a40f0e9c2d683d4a40b07ac2d78200a40707541b1920086570e0c195520182c2063a8ffc5e9011a08e28fec1d501ad09c61c38270a3f70e040eb8392a3f316242e251f79376270c14289cea3eb09b48f9c6390c6a1602272c4bd09c90ec61ce83b08f9b091c3e64f579eae051c0a18f249eaf3d5c0a08f2887331e041cc51f18b120ed2209c3f30826101a8f7c0c901963b0a8f6c74d0e861ba28f5c3830cf219f419643b7806e0eda111c1e70106088a1dbc58d076d1f362c685d3073a079c03f803704461f341db4801909220023d4c8490f5147a643c8694a3cf0e740bc9173232e479640187ab8fda1eaa8f1c56f0ae21c1a8f0c5670ad21c1a89bc5b9226d477e0858180a3bb16442d791b4a3b71e042228554a3b31e040ef8396a3af02b406b51d586d2474e3ba8396a3a31d9c1c651cf8a5a1da42178548a39b076c1cb51cb873a16341d951c9a36a1dbc3af45578f02155a8e3c6c90db61d7a3ebc0830441036e44187d681ab036c0d280d48aaf14d40ef8556a38b41642c5905aa38703e423742d586fa0b528e0c7930ff546fe01983b2a37b0e9c02a80b907b146ee16b9136a37321348dbc88b0f6d46d637b86f50b0146ce0ed80ad01b1080e0f58202a26f07ac89b51b187021dec1828398a35f0e041cc51ad8df21cca8d5c1db01b5108629d80b9084146a637e845f0a15469e05680d4a34b1fd4429c85510a5468e1b3872ea3431bcc0ad830ca33f0e0c381862b0ebd154e29a8552a33b14dc1c187050ebd466e34380f905654666056819383b603420c8c1910342064a8c3c563230e17ea8cbc2c30932037c08951958b4e01241e54793910a1e4a375c6310cc91b9e37587450dcd464e3b8872ca3231be4396518f82e2046a8c6c70f0bf5462e3c287f8a31315ac2b283d4a30f21a44418858a30b1c3c24b8696a30702f403751818ba217da8bfc317037945f61d985fb22f31ff4435c87f10d51f368bc87cca2f71afc09c82e89017202c8bcc8830ff145de32285f6a2eb006c009806ea2e7163c01c8499076d45c632b86510ebd45be3428705056945b635f813909a545ae0cf884111161f028b4c80b11061e6a8b3c6c10d9a1d7a8b2c1790135458e255811ea2c310ec8afc62f0cc945760d281a304e21d54175515b8c6209c2092c6f90a15047e0928015023d01de760824d1ddd01d603b801100e9456629a8556a2af1b1c36c875e8bfb16bc16e8057040917e62fe855b0bf119a6075811a8cc7198c3a38668a2a317442fd40eb81d603a40de47cba2a21f2a210c63b084145561c3826e8e6f14ec31d84248e6b1cd43a18736a25307bc89451538a761082409c8130f992016441880a8f0b1e144025151910621828a7c8830f9920be403880c8f171e2c41748638b420f223c3c78710c5201e3c38806a29b203c43f882ca29717ec4058813910621a2135c38704d51e3e3c78812a29312a48a2514791061f2a8a2c3a5077d450e077849f024545060ea818ca27f04cc09b802aa27b04d4098802a872f0e041cb513b8df2058c28551398cca1644333513780b6081289ac53708760fa4210513386b6075c1cb51318fc62254443512f81da0aca896d089049a3d0a895cf5901863c12869c64b0c8e434a894c0ed0cfa0aca893c1a30356063a891c1a5035a063a890c1eb0ae20aac103511f85724484891904c8573447c16382b9204544963a5874302c20ca2891c2bd20214486812911fa0720b04807511d88ea121c7e5511b873a123c1d85119a232446c0178f22a2373b3488cc031006a3b0288bc1d30719) (ReplayFast.packedGroup 6 0xf5a95bc359256d4bde1ac8396a49702e492552f587664bce04a92f18f46200a977c5c525db1e1c3fd52eb8e0608ac19552cb87064b2a974c03b23ba00aa973d0e31f5e126486b5281a3ea151a929c6f925013b560e384e10206494c76a52e5895a4512971c78103be1552970c84110994b7e3dd87f4a5bb1dcc94451978efa465a95dc62f25594ade95d8225072e06840d292b6a5b71dfc8e652b582ae4ad296cc15d02be00aa95ac3432569474e0ed91d2a5af058c0c752d58a96494e9298152a5a71e8c43852d18476096a967c6b70ebd4b36314840ca5971bfc19492c98d021d7a963c1d7258b1dfc1cb52c383ae4802429c7f510a6152a95cc16125714b062f3823aa57f070c95e86278686189a95ec5210eca152295dc2250e861d1c19581ad11214ae611292b791221d3c19552b58de20c3a959c5df04694ac62cd9144a55f1df494452ad8efe199a955c71b255321cc3f852a78fda2172952c163250105462a5925302a14a8e08c818ca5431dcc933529f84d609c431a82388bd708a42f5529da27a0baa94dc0a7081d4a66382850ea30b183c2c046ab8c2a198a313c6f102ae0dec2908765038e14b4425884d0fc646dc439830f061a06040c1871b0e32461403f85d30ce6037c2fb8869229e036c42c822105461aac313885aa52f1df493342ad8dfe0594156832ca52b02b4448c22522a91f068db87c08f7b1ef4448529382b61bcc18752918476095a947c0ad23f94a360278202a41348242a4528b8b5e080a944c1d90aa94a1e0b1850ca50b116428352838c461032940c3e90a1949fe1f48420a4fb02bc06b527b87d249e60b687050a1949de0818180a4eb1d5426a5273815a4552938c6170d4e1cb2937c0ad24c149b68d28548a14b42941d7526b8c3a101a934c6f90a19499e0ee84450aa949968db87ae8f671ecc3fa5263815a0894930c63122a9492e31d9154a48716bc90e52318c2a457a916c44522b148963c587fea41f1bbc27d52098e3647d6439884c87330e041cc47d190021f1a3e4c7d10f9147c63c6884aa3cf075c8d751dd809601340de400f801e1f1a8edc62f084547462c7924aa37f1d942908546a32f185437548578c6209b23f5c7eb10ad463607c86870569048e008801d0245461638c858b0e3545f61c3924288270ea42095165873a45f2137c1eb04dd45761c29208a2370e1c8fa511783d6489244ccf9b2459225e01a9164912b162c8c248938b164632445c289241d22262979230910b00cc8f848838a6a476a440c1eb23b921fe1bc91d090f70e748df48778072479a3ebc5d70fad218e0d3915c90ab0e7c43148498072465a110c1e704410f9e1d083e68a9314b42a443c5873e0f121e5c39f079507d60f281f487c70e841f142d386fa0b4a153c1e9054d0a960f482a490370de488b438d86f20e321d9c39d07651fde01c911a875f0e741d74455874611521e3c39f078d0f261cf83c888a30e8c22844538746114a27cc52f09f113f629784fc881b14cc20647c38fee1f0a3f5c7f70fd51f863fb87e0833f21540cf47bb90aa1eea3f6c85510351ece42a87b28fab1fb43ea47a38fda1e8a3ccc7ed0f31003e424800e8f4321243d04831909220c243ac87710e9206643b88188fb722043ed4837910220da439c88b1111210644588408fcb222c3f247d991161f6242dc89510b51e3644a878c907f225441f4833912a20ca3f1c8950fc51f7644a87dc90bf21cc43d484790e6211a41ec8731079211643f8844904721fc411480f90fe203a3cec87f0f3920e64428838904322144104859910621623c1c8830f0520a644188288e8322643a0485d912e1d0242dc8930e81158e42d856290b321642b147c990be158a3e3c85d0ac5067e3e3819e8f8b1f140cf47c38f92067a3dfc7c3033d1e363df819e801f1e3400747898f12003a3c1c783001d1ede0e3852d0a92213444587b702ae060444486f10e32212c44a87e305860c3292fc3f30822101a186c37b06190c3e1bd830e89f714bc27d44c38a62130a207c533081d0f861d083e087cb0e841f243df87420f7a22bc3a308ad151e29685468a8714b42a145458a5a151288ec48f223948e60e99238a45f0e0c91743bf874a0efa092c53702490e660ef8398a43b07ac90e521587064852913c3ab244d46ee2dc91baa39f07448e742238bae088a92ec1db23ad470e34391c2a2e70e748b9525b83b2154a8c4c051231145be0f7916ea3430dec8d05195873e46528d4c5372351456e1c3915aa4b316548a4426d870e09b2139c38704e5109629d8424846707b4119423783da08da11ac1ed0469141e29b850687e70ea41f9512f83de44ba20fc53b083d107629d841c884714ec21142e7870a0b9a175c38505d50bb61c282ec88cf0eac233432d87060cb2193c383064d0c961c18324840b07ac102420183d60802103c1eb040d08e60f68238855f07bc15742b383de0aca237c3ab08dd11a61d5846883ff07ac0ff43d7874e0f5a26bc53909ad135629c84d489a714e426942e5870a0b92174c38505d144ce1c19132856f07bc15b42b183de0ac215ac1ef056908ee0f6823a87b30e9c1ec43d5874e0f521e8c3a707a10f4e1d383d288db0eac23644cf8a72133a268c53909a10e561c0839487270e041c951358c5e44d2287c5370a1d142e29b850a8a1314dc284450d8a6e)) (q (ReplayFast.packedGroup 6 0x503e29c8537281d504633d921aa81f03bc23451c38756470aa06c05107a51c763b2871ca8171dcc92d540996724d862898b32a55f110c9574a4ba6c22c82522ca451496291aa03c7770dd14bb697685c2a80b08442e254038ef2499a9fcc04903e94fde76f82c31d994fbe2b08456a7d703840bc84f32782115c414879aa7ab1c3c34953d38df2141a9e7c08101294d0636e875ea3ef39448a5c7770ebd394635984ee9c970c4415a4e45810217441f14e3185ae0812714c2d7056504463d581109c471afc9ad4e1d810217448a583e29c230d8c9a04e0981ce19d422b485da7aa21726edc5970d5136de42f886c9b6313cc22b4455a44a11526cbc5d31125288604084f307c920be2d085c48e9702041f1400981860252003d4031c8a1d2c00385d30ba24fe2003ce0914420e141c3804f040e15c44178db1006a376c9f58e11006e38742b2874b00be365c2c28009000e36dc43488590ce60efc2568e50944320bc6c5802f1b611d2e4178e4b1c124f4c71194031c8a1d740dc874b034e36c401b8a211c39316e13c828f18b536de2c28e090c8a17dc11e8243049a4f3c6db4e0d8b42170a510c3fb07f2108c7188e290812199c06b864b01922882417d3ef280638249e98383070a0e1c0ff82010086006c2b7823b1c8a388c7068e1d1b6201fc8fb83fb07f238c471484090bae20ba8fbce0928064e746c58e450eba06e43a581a727ee034433091f6905f215441783e2a3ef0e1c1c0821923ed4fbe704939d27dd4ffe143829b18a94fbe1d694031c124f4c9f78e451c46362c023821927fd500e7048385070e4812a00c67b24214ffe1d988030f324fdc03253fd8e961d6437253fb895a04829fcce0d27b238a29fbc0c31b614fd601983b5238201929f9c25d04a6177c11d53f18ff61e1c8fc53cf87060e141c38235279e08ca9f7ce450b1238729f6cb4b05062d4a9f5c383070a03b415b53e990be1a529d1d3a316e54f9e0238066a7634ec464053e589561ba29f1c67b01de129490853e18022007409053df8f0e4eda9eec2b1055e15c400e8206a7b701fc04a4d97a7a60e141c3859f0b42081c0278d96a7b30e0c1c393d78bd2023411d45638ac617129eac533014e067a9e9c385070e4f462dc805b040d4f3e2b7801b040d4f362d083c4a79713149e4c05107ad4f1e07c8687056d496601f9258a3d30e0c1c392b2854719cc06f93c70546036c8f453c785f6491e08892470d294f1622380d698a7322c1418c52a2ef16148bb53c38cfa0ac263fc33518fd4f0603f8098a77f008c09052e5807e4b929dec59522894eee01d93ae95f72bf457d833716114ee62d0804707954ede2d091f8a76b131490b53b38cea039c22a53b198a20a1464c53af81de04829d6c59b094e0efa972c59b25c94eae01f9144a753166c1df53a78b2a0efa9d2c67b244d4e8e9d182f705f62a0a9d1ca5105f22dda9d0c38507020c1a9cfc74b070a1d641c083070dc54e761c283872737013c0ff51db8882476a9ccc34910fd4e5e1bd86f110b54e569ca8c81066e31ea9cac33d06923342507d395141e34842168a16941f10bc2148a0ea72b2864691842b1a794e4e57f8c9b068631ea9c8c1ed03d609b2964c68525914e3e378871aa5fb00ac91f92fca71b0774224877d22b14b3605392cca7171d143aa8660a713144c3778765038e4af41aa87e0a70f07540c7538582da1c1428553838ede1a8c37253818ef21b929bfc0a9015600aa9bec77924b54dee3b98554a6f3055c378830ca6ef1dcc30e83610e654dd635e82eca6e71de42a9537186ca0e5a9b7c271253e1d1c899536d86ae0d0c60c41838a42060a9b5c7df0fcd4da62908bd0a3eb47d438e53678ef646ba9b2cee1043240d29b1c51b0a32359a9b0c42916554d7e1268f46a6bb093479a4f2982f605f47944ae995d2311c28a8aee95d3144c2908ae8a6b704e426b4151839a0542525c51314954d66377920881e703dc07981bca6af00f4039520188b2133a0afc18f2402057c11c4ed58ed23b529aac013003601ca9a9c1cb06921d9c17f838ca6a30e0c0b081bca69f1d0c37f8703227216029a6d2a302ba00aa9a5c63b0172108a98ac12f26294d260c480eaa68f4c8c88f47e58fca1fc2977d2ef07654d162ef8236a6870dac30e825ca6830764900533f82b214648ef51f1816a07dc13847b988b2134a0bfc52d09be04ac8f8854a8183055c1bd81c3018205fc05f80c30f6b1efc3d8814881831ee43da87b10f1a03040a4532fa65e059c15753178c764c5a99ec1b305d94cbe8cd932f05614cee2f38238a67306640a45337820207040c053358dde1c6a999d30303014cc615a916f0d0e142a997c6850a154cb601d806ea6572064428532986be48020aec15d022e0632993c2a123414c96150830c8e8304bc3a0532381da0aba990c13909a91f868fa87188e8314c41bd86ad05420b543f08740a63f11bc25b52098eca482298ed23f04e10fbe1f784590e9a142a98dc3ab0752142298cc74f04e14c5e05c8270a62b1ab416a43ef88b2142426983ef227d4c4e21091ff24954c4600e811aa6170fa4985530f8d22042c7ec530d8f862072985c7430e8e4c262869307835a454a982c7bd03054c0e3dd87e8a60316241d952ff8f7a1c623dbc5210f6d4bf61139154a5f706b428645638f0e158a97cc5b900b6) (ReplayFast.packedGroup 6 0x510470581a9036216f46e680a102f203f40c691651b3a050c52044e58a7214dc25e84731aad11560708db080c717142de80630142374427285bd00c636bc8bc8e210b7a36bc6bf8e0b073e39dc7098e3909f212f433a80e708ea115227ccd8f1c7211d444244e58b7a018c6d785c51c1644a416b944680c7018c2e28e3e80c7018c7108ea91afe162401c83b50ffe20f440187ab09f2384ca1284e51c7113e606f945d0219028e33d846e80c7382c031804f0a7214dc051867b08de005403940a38b8a38fc75485c501fa12c429a8539097d018e2e280a300c512fe69284df1a51028e71f81431b1d018e2e28d7f0b7a3884754858900720ed440187990f561fe470587490a6a14e43ab85370a762a9c5528aa915462aac46383c328aa018c05180dd01c2037c72e867d1c521ba2051c3c3073e04340518783038e05641ee84bf1b4208649f344bf8a5612fc25e8d8322d613e2031c535155614ec551853715522a9429c8039076a200c3cc87ab0d1619ec2378da501ba018c853810d0d4610ac9c48aaea8ab03f429c85370a2a12c4086867b01ba11ba2e2c0a50b8a3882a14d3ab1b5d2f165e28bcd08522f3aa04d4091669029625380a48b8b16f4a1494550b8950a6a148daea8ab517ca2a85890b7a36d405080351d5203841da88030f56517408683010225517e36b8e18a8bb36d40bc8e42a8ab515471c45c58072162475483b50ff61e1c90d85c4a85312ac05253ef89e64fbc5104ebd8eb61d2429a853b07f250a45944eb78a7214dc2798d2e9d5311c405284711d52504475b8ebd09223ac275bc49709163ada754cea928b7122c23f8ea49d533aa423c8eb0a8af008c1f94d7f8a7214ec6bf5455893a5042980c7490eae4c0437447a7803a0aca3c9c7930f4d511e3ab85bd0e921ba2980c4a70e921d5c9d486e2a43714e429d921a9aa7350c28e8d52a2f31294a075165809e4d5a6d7c0a11b5d382616b82b09af30bfc3e6c14d0f671ecc1c6412d9af22d22050c0a1285e04b41fc8e090f9a383a704c0371c411f361fb8e3507f23924710930110061e8c064824127b504b66ef8e4f014250bc724875b0e9214d47078e430f9a3884a1b8e39025a38fc90f8e091caa12b41fa865f1c6a190c29f8d649c1316143388d971b6e4f52096ce49285e383c72187cd025a38823e6c5d3048e01fc2c2839d006e45e472a91651c7e511c71c847b076e1f343fc88030ffa0c2441487a310d6514404c85fb1c26146c7045165a2f2395401b85d3048e01fc2c285350a6e121c8b283b30f9a1fe4401830910521e8ca2880991c26146c2908e091abe129471c5179873a124c6cb9179076d35e66bc85151af5514e076811aa873514c3fd54158b46011410981f4a61b177c11c521b8b4616846bfce0b2482389a22bd2f1076502860508dde81c714e429b849b2435028607180a10e9214d429c87570dc212a4277412d89520292050ce43282a38840508e2d1c921624a238e39006e11ec510880b07690286a0a80a1288e38e2072d30d0819028671680e31caa158472194151c4211ec01b8e490b120ed43fc882909e6115c0728451025a0374402808107c21ffc423885f10061e8c26c852b287200ec349870b023605c40498527085602840e8854b109635fc3c654399c86388423d80371c9216241da84f301021fec3c387ff10be200c3d185350a6e363c69b85610abe1a4c2e2852115520184049541581c650e273bc03b282d386e29c853728292cce01f8b038b324512071cb031c92377ca2b8e4301c62ccc6c0c47b08e6029473b4b33a82214d429c8e73090e13bc75240e39c5a504407185d589e638e2294c5df0c3d038ea088e391c4214ec29b8d430a6a357c20285970bda38b4040868b035206c42958589006e0ed43fc88030ffe201441487a3108e2884a2a85610baa115c07180e51c362ccc2948093031e1c243b280a103a20cbc38b86a9111e19f46c0819e9c3714d429b8d5f080a05c40be852116721cac70d54598a6a34a2a2bc59b27552c0e5818ddea8ab13cc70454538f0e16fa581ce431c9211c425684a51606383c7168e210bae162401b83b50ff220145108e38a8a319f4a27c0ed05692c0e25284ad08e239240d481b10a6e38847218e391c5a162401b83b509e602043fc88030ffe20a43d188471c12384c33e80ed056a0c440c78e1b02fa026429483531605392e33e8e4aa89b1ffc1d8544b89e62c9aa24c5370a7610242798b2ea88f127ca0754458256073426f8765288749542a3521b88d2486c00a8569228951062509410a87f166c25393aaa87b14e429d940ca87710a46b054398e921d5c37054378946503aa1ac49b077d365e1238d96a86715dc23741118222200a59cc5350a6e2ce46b185151acd50c60be8aeea85f14dc29d942d811a17a41f9542b8cfa0ad2a14c65f1495029629a853909dd028e05180a50f05509e0d481b1031d4aa69548716948714d429b8a42a84b14e429b91c2a84714e429b853b07a20f4c2b7801b07e52ad601f84a9024129165228ab5157e14845604ab58a2a146c5624a4395662ad428a8a42a8431844225541fa35e3432a0ec5390a6e144c28e8d56907314e429b8d5d0a2235b23cec8390ff51e563ce8794a8374bc49e7541983a61db4377851306924e649548718a82f013c039541581de11baa09c2d7060d))) (q (q (ReplayFast.packedGroup 6 0x1c561438bea8d4f2fac1428c1c86170c2c143828513b50c2e5f4829b13a5026e079846e812f204c1858747012e164c824824b01361c54612924915da214462686a7187a047c603810b1f2121461aa8c068e2b164ca5f90488137025c2c9904904961d1c04d8715249221447a349a9820a2b9a428d0490e9e1d1c399943121191c5604b809b0b2641241258f4720921d3c3ad87470e664234613817d05362bbc4f281d52246449c9a88bf88e230a644d4438b8ace15943ae94b301a24d6c056863c8137164c82487152119025e3a787470e5e0e2c8e740038136000c04b438b84961d1c1c58c4d16c21c444288c25072e076c53b89e300c201d4778438b84961d1c1c587150e2242428e7c74f0e8e1cbc826949f239d412e019904aa93701449035449851e0a2c5d951cfa39e30d21c5cb6307160a5c8e68c26a39f1c3c82351c1a892276c14b89b8a09701948e0887a90eb02b4a57438b96c60a644f2430b90261d1c825887506160e5481b909707160b1c64048758b26424a386c0ad04d50c2ea4f874f0e8e1cbc409904b212e0c2c626870d184a21461a48c068e1b2d841cb81db14ee278c03088508617412c1858297293a2d8a185d04b0e8e18841858ff3183a47641cb81db0e1a082c428c0751ddd1c365b18b5f13721c3438991cf085e193e42888750c9d0c2e3a787471832402c60e839703420caca4d830a9027204ca5a949f297952e63a394b8a97b19143a38395184a52f481294bf980e0d24a4b8c4ca97b301c17f8a76a9770a0c5f954b5a93e52d2a5cc7550dc552de1a98cfca96b1d1c4098395209640dc1c58c1c98372ff460e83491869304e132863c97f32fe460983490662306a609cc13067a309aa59c1a1035a0342a49c0f105652fe66048bf9066e0d0c5fd924915c50c2ea498b5106164082a58c1d50315204e409949f0c9630ca9b6c05107a90a9633980df0549204e409936ca95718eca3152eda5da0ecaa54c43d0c79529e20a9462a94b191461948139026527ea4f824b04923d22a4fcf37049a412a8c4c415231130662b38565293d204e3a78747102630645aa820d1fe61ccc32294ab189952761a48b4c9833529c409c74f0e8e204c39985690ace15943a394a90432527432294a5183152762b385650e8e3bbc027928d1c620994a4e902120163064a4d830b052e304aa54c5670aca2d843228f4929623bbc06189b9087a18f4134919901a20754a5454b18ace1594027928d1c620994a4e902120160c2c5a854af83aa0342409c56520963cdc3228b6104323b8c946825f04ca3fec2e99479102645daa56c1c726b152ae38a8feea9532d8c563834f16a5529e8258fe50c8a08345b054a5a93a1e9e16b87a71c61528e14b8c1ca9430a54612536da0824db41259076a6db4104a4b94a09833313460c936d066e492461254a1a0ee1914626871520e5527e1328203003608daa4ec74f064e0ca41328089046d526e1cb924926da0a640ed89a913b20d0c4f25499841a3faaa4bc74f0e8e1ccaa4ac28118654db6576936d1899524e2b4856505ae38c400e82b6a5df1624977549189da4dca151c2c905454bf69c892fca5ab073496a534f8e9e4d3a0bfc1cd02fd104e2f08412a91f161c34a53d58b164f52a46c03707654d662899358a6bf4d7c8494183838e060a987c523261d522e223927c8f6f0cf43db5117a73a445aa3fd48328fd51962d4946488ab11fc22a524f8b12493aa0ec037076920e6a0e8838a6c714549b152b986be4ae2a3cc24728f14ed63bf91ae893b1afc24e537986864de29bbc49f27694b5e37d9376a57b076496b43b7838e4af21cec39d076d220e0ed88828faf079c3eb481b8eda206a754c4391d514e9625293a4a91313b49be51db815e476a89dc5372275521e0d081ad01ad521606480cb1d81520e13f827911d15206a40827704fa23a2a40c8f504ea2442a3fc8a704ea22aaa3ec58910f551ee9b282171dd951e603f85d3044151de2c783b4a8eb4a7c119547380760482990c6bf26414dc62d485ab0ebd4cae0eb9370881f1524995840ea8e31164a374a159a6e28542158d1ea8df058c285546d85923bc2a35c05907a551a60d581a30319519e2f083f2a8cb17642c88580a8c716c41ea54618eba1d5429c813709aa517e02a81bca8ab267c2708a109ed334fc69684e1155d3c5678a80cb01923b1a78acf1501863da2a25c1d5015606f2a24c29b1839511e24984991fa94f9e96482b4a6b714ec05781bca2d7072c0a648cd83d60e9c2dc91b4893b4d6c09c849d09a9232e46588cd0b012bf6422882c9533138428f8fce95072bf45418c8302022a62541c10b02062a0a57eca3f15fa041458b50a7889e14647e542cd85420b3275ec36723a53ac631985809d530fa472ed30b0aaa06840d2850d1b631d3c8a94da583be1e042a94da18e8e1d3c3964d9d8ede1b82224c1dd0892035a6c1c43d015e231e0ed80d6910b071c0c045c5837606a49e244f98a6a14dc69b8b270a4234ea272c2c31c25018e6bf81a9036216f42e28063288213946e88ea5014203f40c685bd01423ac40bc853709f20fd4a258e9289f316f474e94491d7a3a4a272ce431afe018c2de84f908e612f429a8539035206c44428b25031a03f425680a109ca3564279853f1b8a0fd46e44885897a14d429c85371a5e145469844f980c6) (ReplayFast.packedGroup 6 0x76c1cb89e50e9e1d6ca82911700264a7a99ac0970b22165c3aa87470dc21364a7a89e5060a076c1cb832f05de17b43ae874f0eb65474056838b00be541488b8013297e419494f936f037a109c1fb835d024e528499a828d18621da40a8551f80a2107a80fc2c3203d5476a7c8b5505022faaa8dc76929750e2e0ed838aa9eb53d4a8cd4f31865545e0d0850aaa2b14841a78bf8a9eb53d414894b4a9eb53d4a5a454b839a152aa89c13308d952ee0948150a4db41d410c8ee6984b14342838167242127be1a294c293c71db4936881a861727bc18589e329763092353ca0b0d4e30ca626c1db087a3132a88d49d0379356e26f8d5aaa1b0c740de550b887e035a2a5c7690c9e152a3d9c1cb02020d1c3d9814eaa1303d40de5507850a2fc2a81c16d02ca11b2a75c70f1869539609c82eaa9c313ac37453f98b4e4fe27e2c0f51f8953760e2834f10fd535ea5a8c32a98b21043f84153a9e6054aa60c1dd088a035aa56c42916bd52ae36f94d6a66b2b4c5df8bbd295a2f0a982c159260a4cd2a50d4cd0a1906563a3926682a752d45b0414f82a606540a7535d8332060293ed1ff080946268c48b84830b14841db91b903094706603828b13f946265a6829313792fcea708b548e232fcc146871097e7269c1498ac68e2b3f6c38a8b6113c609fc5f950d3911647045b094a113c51ede3b287b6a0ef2e145f08add261e2f3a7fac3d5016a09aa662d4fd00b652aa626c5670aca475c62649c799f6331417c8aac8bdf0a441498a06812f271c04b85ef0e8e5374a7949cf842e08247f849c7812e17bca79874713ca0e647ed863b00ee431410a89c7139e112c7fa49c7842a0a4c4e689c70852112c83b50c5a6ba40da4f7c9ef05220a4c13d89e8a187434c86286452185428602b82049e0f3064783820d1de9306610c820b21412ece5d98b9705e22e123fbc21504123b6a04bc5ef012e531493e85952a0e0e3ca6f8c1900ea41948c480cd2a1a1b7c182912d29fe542c1c7875d0eb65414a60949d002a00ec0de813b097646543c287f90fed537ea6f94e4a0cb159c2b2925d189b313406b501585863dea7c2d0651f0a0b0c80a47f7a9d6093479c87f71e4553ae82c87f71f254d7e8c682eca4fb025ca6285ef24fa540c9af9506a953013426b535f8e8e4d7c066875529521b8435294ff0e9e1d1c3ad8305222e5414009803b26de53ac5e08c991a562cac1069508a9d70a34a7594cb96f229640808ad2a953033406785670aca1b5ca6594a8aa1f07349ac550d9e76093483154cb8b3a00f48b294caaa173fcc1268f2eaa13042c7bc544994c62f3c2708bdc9fb73f6c149827b051a26ea445d44911160a4414989c2a4fb025ca8195070ace159492e863d071e49f2a82c0ad071e5412a83d4f30bdd5416a0b94caaa0701d4a624a0b94160a4413d828d16cd54063848696a9ff53e45e0827518c553e613d828d16d153de8cc94f3a9e653e2699cd331a7a137c55654f5851a2e9aa77c16d06595316a7785ef012e53d4a7b94c5141553dea77919929ea17bca7b94f5178153f602d8202a9f73b6c1068eeca9f32f04a7bc28919f553d6a7785ef012e5314a7954c980ae5322a79c28d05222e9aa78cee904163fb2a77d4e30bdd53b68448243200953ae7c886451f2553a684386452111539e0808f8ca9c7538ca3054e5a01609047a454e3851a538614989c48f97168ca0a87cb0b85537e12682431e614fde9fb8ef0a0ef41dc1268f3ea99f0114825549d835a527413554cd82da058c1ba4fdb943209e46314fc586260ad262dccb3168a35949878d7a941733ec13b8c6293df316c505827713dd132e7ed84cb1f89518650c828b17815126a24888b139d441637887409f8b18ec3ae875b07b246f400d94ce9f873f147e15103a20619148824fdb8c765182265c63b0eba1d6c2659463003602d4a664fbb9f76511c7ee4fc58c96191c7ed4fc39f8a19147e154dd93ca01d2a6dd355046d5366843820d1fd9535e36b859ca9ab17f40de54d3809e013417654d186220bb27fad4851e7e030c77345ef986617bca5a87471fe9531e17f8b52a39f2ff460e82ff14dd3fd64f294bc9fc33fd47bc891785863f82489c29913bd17bea5a80970b061d3c3ad8747239e164c2ca94c7060a445c2f747d194ce0a0452645ef80ea0e3c5fe8913122e2d54537828117d618ec056949b2996004c01d929f26de0d745728c3502023e4c7918f851f2a3e0c7bc85ef291a169c34687d0a99f0164a66d29f22fe09aaa30d46307a2006c05a9461253e0c5c13551cf812e52d48e794c6a99701cca60c75d0eb6006c8ee94bfa9821c328e7d4cb0c8a52fc2b494bd16aa03341408beb17fa0e3c3ae874f0eb61d1c1829117181a473c537870d203e0a8460a835b062e2b948ee810100e600ec7c854cba1261d3c3ad874716aa08347f98305222d531e04b94c72969532616e8204a98f52f4a62c38f071552fea628647297d5316849864b20ed530e0e98852a9830c5c94f54bf8c8a41d2a5ecb5505322772a5ad4a316a948b60ee922ca93b0c5c044929ea8630c5c11c5239852e29b28e7c75d0eb60acc158831301e206f238ac71513b9469692a854a87170e2c893c1b301a13136057863c97f348e48d2881a90a71db4429881a95df483403249e583b646ba428c0472095204e78480c31eb5)) (q (ReplayFast.packedGroup 6 0x2132388c8a905262402310d189051a31322a2c711136913d63aa813909ea388c1d391f303d607bc17644f58c6a18e43aa83ab28f647cc0f582ec899728d4146829313a110362708a6e829f5474442840d029e30c4261c4ed2719053e537888509961d1c26184cb2a4a1034442951d0c5a132c182820109ea1514a8e8c3118562ff4606938d020a1b7c932814e8a8b2214a8e840d252e2d7a27ad51d0c5a18ac04b9297124110364428be314de132c3a3840d09872794a92440d899654941778755012e5474315862f0c5a130c182840c8987136426f89152a8e30b2206d51d25b60cbc0ed862d0c56132c04b840d084e24545fe8beb17ea15f434e95632ab22b94ab38af0881b3034094837d039a14b4316862f0c5618843aa8beb18522fd4053869d2a8a30b42618817109e1efc206854502aa13d48d48c2e97eb246448a858097c729bc442874717c62794265952497c72fd45f1888497eb13846154be3899654743168bf504020bbc5aa8be30dbe30345f581f31fd92f8e61584470cc62f8c6068bfd02521844a218af097eb132c182952497c7198c5f18bed17ca04a43088bf528871d94a2155718e561aa2442c4cb110955be2d485ca96cf14745b3478d82b21e32ab6c5710aee18f29aec1c126ba0e32ab5c10303960d3c291887f26bb1fcc3fa87b10f764d72a8ed51d186523661a388d8aad30ea41d2861107f904d617482e7026a080aaacc74f0e8e5562ab3c76502021484426556583660362ab1c0d501ae521c0ae818d00764dfaab0c1b301ad557e22380d48d3f184434f555d88b6134aaadc1a1072d5566308872c8303148c0c05557866e530aa21c1cd09c2041428e9442aa3b132ca8e555583aa555234fc74f0e8e1a7c3965555815e554e21e80d6aaa3176430f554f83d607bc173554d8e9e1d1c398484d8382151c427884d0f6246dc9aed35d02994cce9bc834302ae4ccaaa5cbed050a307aaa4c28517c53ac631b8eb0aa8f5514a5a85808f9b1dac17f81cb0f99551627495448f9b04041a387ccaa8b116caa0c4d3099e04dc1ea54b587560e9c267547b83de0eac3438580a53f137c61648c5986210a461448c3918623142c04921923e24842c04bf3a53e4fda41bd16d060d130e356812f0e9e1d5441b87df098528e6161901a899718c42658c329067016417644cb899652d227dc6f302b613ea265cbf30fba1d1c3188639012e1d5426585cb123247cc4198c3109da1a743704833812e2fcc3ee891923e618e43a3863b185218c46198a6f0b96132c4f282ef0eaa1da421483050d3a3034370812909b251ec0a847dd83da07ac38644cb8c6230ccaa0874717e6076c1cb89e5012e18c431a86390eaa172c5378919122a30ac5fe84cb0b020414a3d8305181a053c41986e109ba19ec2678c2c829f04a4177874f0eaa136436b84eb029e30b43d686ad0fb926a64d48a6914e2042c51c55418e8e2fcc4f282ef0c6229bc6198c3118562ff43b484e12a820414a3d92d4aa8744fc26a48338e8e025c31886350eaa1b8434d861f29d11f763ee883309855506213925c8987130c98a844d053e1a22a3dc05f23312fce3188bf318654d96a3d821526c954fe13e8be2aa271354a8984ceaa7b021411b553b888e198a613cc272a7609dc13a8bb4aa7731741448b70984f2fd45b1827d184d54e60828ad495e330d413a8bc28f7b04140818af083031c643de8180aa6f29f413a8a58a59b0f6c9665535aa6e09d4a9a553798b20a245b75281a5024e3aa9ac27717614fb69f6828904ea31529f6cb6904ee2e9a5b3c34917f1025e04b93ed0b922d9aa99c237010a0342a98c12b2a5f1d940a8552596aa307413e8beaa933526483a53edaa4a111c04b52658432082c7f85255a4ca05225f4c101135d2d9e306866293d31834221866293b749542a249bb96ce26ec4ed828904ea27a24edc9db04fa274a4ddcb67137226ec13b89c296cf2d9c145829504fe2fa25b3d3ed051e09e45b3552993d609d44e25525812e18c4a929529051609d44f55529aa4a025ca9489c4aa5b04e4176552b88864dee0ef937aaa5318c4a93c27916d122165aa888513b954965aa89dd012e18c4442c27f17d5052e0808355076e1484427884d0f6246dc0a58199110906161aa8184aa47548c145827513cd548e4de827916c91c76940871caa0b27545a6827f17c5025e04b950515591f463e8828d04f6293aa90c12f098547d629083b706aa47d2a82c0972a0a0a3452c5505812e29ba4dac9b515b928d65f0828b146952fea8294bf160d54160808103194952fe0828b36a97b3e243258f90935352f44d48ae2a97b04040818bfea46748cc2a44b9382562e4aa50c7470eaa518618286e295db40341208f4a936b2bb414589b4a66b28cc1458c48a37346e42a3529f8432407a8e0d0650c96407e7c8901f2129419683c8f890586406204bc097266a518461944cb998a132a626d1c12311065679a82411ff1025e0ca80968717090479c4097a9ea025ca5081db266a31341c5842720c9313630b8096871716442cb87550e8e279437084d903b60e5c17785990ace15943ae874f0eb6313431e838b015a541494f805f222e004400a803b226652740de8127027613242748c5b02a2484c3b28d68a94353d43a3830513c94cd699a8bf3a97a0a345f95335832a4cd294fc0ad0e8e) (q (ReplayFast.packedGroup 6 0x34227eecfdd21f50d161a28c81069a326a1a2c345296d588e48a8919005558862b89528ac3f15942b7861eac3b01c402580510845586e4ea8c0705322d32b0cc3d700aa454ab0bc36b0c3a1cd2b0ac36523990b562ed861e83331fcc3f787df0fc6066416a56138e9e1d0c330535f82724c848b694fd26bd58463a787430cc9583e2e485c72369018e0318e48822b1ddc333410f822a0014087560d8b5a172ab05c5db238d58265648add050a2b42b03c1ab0366023ab02cb9d15a60cd45d3560386060bdc548560195a22ed41a18b9aab270cdc5a44b0f961e564aaffc2652bc534663b487651a3157f65ec95fb97be146c56d55c78a3e571aafccd3f19f20d3c59455f78b125232609c5e3182556062f69580aabb1adcaae529b8c524a6a943c6f9250d539635f94e4a9fb16e4a7e40e58a6603921f7d31b07dd52a602894a8998b16cc66255f58ca256f2af9c1dd0aa957c600a801d00e557be2d485950b9529ce5388c3b09be30da127c4db09c229ca125c24b049e3cdaaf6c017003e01caac2c05128c510fe21f958498df29fc26f8c6eabd716a431e55e991323e6c24784751f992ade55b8d64abcf341c58b85151a095796adc95e518c609f467d55e585020a5c62a55e3809e42daaf0c1ab0a15577e29288450ff952b6a568b609fbb443c2418fdca3af475c85b55bfabbe56fc7ca55df890212647c54c6d84fa0a5c63655dd9a560a0462f4ba182b2055c5d050cd815a03426adc5b30401343e26f8d0e956f356c55b8abd89b62af26adc4e11ab532f665e82fb15391f5e86682191e051f262eb87c90fad576e53195d994ae0a1452755d794c6137c5ea55d589ba2f4a327c7690c9e1522609c5b3182523164628c32aba740dc777820f1fe5276e0e3810313b5093e123824f1ff5574676082471db952b6a568b56ab9f2d4ca618b5eab9b124c1da4885910a2ab2ae5c47909164432ae4c491091211dc7e54f19892611ec78c55c78a222b62024c49323a1003e024800eab8b3d1c1098f2eab8741f47c78485212153ee0f68254a4cb4994a7d4b6d96da2eac1428bceab83163c84a4f7ba01a12647bd4edb9f463ea42408fa4983330647768edb04223b8260ccc190436083c7f850c98b1a162484950b78b66080a76cc03323a13b4e769849909064322769d0bd090a42da768d5c11da23b4c2408ed8ab83570424c84831e31570678984851e2156fe2419082ab7b16a4addc5910b9529ee1408a7aab732da45d38285178156de54b84e119e556d669884dd155556ce773907504263faaad8c585210d56867c681412061565634395a0ab0316348e2557da9be053a523c4c509dd28fe5238a3e99bb05640ab8cdc947f28fcabe533f81e611a2981c1d303962aaa966cfcb09023ee2678ca9f2b022c72676ccf919f610a46784a9982062a6263ac3e9083d31761138256948f28fc0e581c5148d2c3e62e8337069e2c3a62ecced066a2d1a3f5c3b70fd64ad23edc33b23424c0c99f42cd8fb60b32629c36b23592be678580c31eb91d766298af906aa3172186c75d0eb6178c11d9595010a06f20ccc1990619314e63a829b18a51fb63f692ccab5f0d9c12e4f55899204ea780cf5501863c02abdc6152af556b60f68252941b28341aa89f2a4ef148c93b4be397c64ad2ad5c1a30aa52c7e19d833d163d31d6629828318e94cce0e0810126652c662898b18ab5318642c055a7a31a12daad0c0f908d94ffe1b88254a34754a426b4a33a7fe28ca62ecb1d050e2bca629cd19050e3172207c765081d26de4db8349069e26aa4dbc9b7068e27fa4f3c1a10aa90f3e8d189e680bb0f3c02e4c4f98a60a6c1438c4ea34727f414289f298b31d3c3a391a294672814ad38a1893db27b4ad4829b18b127b64f68a32a7ff4ffcad055a99a2a0a0c63955a7850a27aa62cc28718b127b64f682851411569607784aeab4746bc0d182eaab43318c1418cfaab3f1eb4176533385424ccaacec447080122164428aaaa5031484940559b884e0542accc75d0eb603c4a84550b83ba02bca8555978ed60e32acac0892b11564e58d8cd50686345a169c12905a556462d883d8ab1f19f4159558d815e107a428c58d10a1444e22e84d2a207440c3258647222528fe0e981c7039a28fa858cc9b192e144c64a50a9a1620984854558b84ae56262f1823aab0f145428f8d26ab0b07748ac55838b620f42893c1a3224d55e62b29578ab03040c6844cd79a322c741a18cd6aaff2c7c28a8d12998304ac0948cc0aa8752d4aa14b1386620d1c1a48b12aacb068cab2557d953a070458d557b83da095aa88ccf92a2234f2abcc5670c7955de2c6904aaaeb341c68b8c89261e2c6a57cd575050a0d1c1a48af8aaeb0d1c1a48b48aa230a14630517f8eba1d6c13282672a2126d63ae875b136a54f48bf55738022004c05d556181ea0c4c157552980aa0f5251aca3504f254a2aacc44501a9551e2f18236aa4b0a8498a551d81a202b4353538f811206f20c2c1c7030946e625780ef02354626820823f200544c60f681ef12ca53bc4a54c4d86a20d5c646484d8206148c3b284e110991eb60d195608f1b1e343d64be3a2624e3a4edc4e10a3e276a578c44325c528d64f5828b16d1060e29091b9030526d62f182349243013409d490188be4e12454c10316f922162148aa2909f099443147bf8a3e) (ReplayFast.packedGroup 6 0x3167298055018a387a219c03f09464512062c5872cee20843fd8e3680ab031421383ff086e031472985870a6614b402a84332cfe0eba219c0c51c3d01564078e7908fa39c424b8deb01de36fc23885330a6214b421380c90866207c3c293cd1cd613149bb84690ae20fa49e58a1d1a960774069805507b1203e2c385330a5a124c24c8dd31c0200dc1d987f90ff61e1441093cd101e10cc742803b00a2460a21bc0c51ca610dc415882da44a39d2415c5871b1a20262448e78886f03147298587086e39d46e780c92c9510de0628e530b0e3634b438dbf086e20ea062c0011ca614bc2969675018a0fe44048dcf1d5e3a441e38811101a1e2c42388211d6a367c1df84710a4e11440bc8ea3094637f2404c0011ca62024238882d103e201442283c71ba6125c415484588e23a5424b93ab1be120b6000880908e20efc729880f092e20ac75a967c90574eac6d6480f9ba63ad46d148098002394c2138845077e2024228882b105a20844078d251d6a0f1c6cc4d258a6614b4b408d8490130efc29985310a5a4ee46e58d851a4a370440493cca7730efc298968b078e3a346cc8eb5103e1e149dc8d251d015a2e1df8811101a211c4108eb51b460efc297852d0a4e05e4b3ed3ab1b0d3ad6299852d2d152116297852d0952126c422882d08a2372c7538e8d1bf20f1c6ebc179102236a64238526908b14cc29785310a5a203c4228da91ba6370c6d6852707c20f9c0bd80791b7236f41289345261a108493c8d4f09ce35226d4c845101e14bc29683c71d2a59ec6f840c5acea394c297852d1d6a5a446eb8ebb018a12a424d8e051d5605e4b3e8450818b375cb4896751d6a000472985330a6214b41df8da9018a10cc40f878510524ee42288e871d5634962628d24ad2300042388e53228a3aec01f84971c0959d672996752d22122475d56758a6614b41fc969308e259d2b49c0011ca614cc29696910912374c74a83c7101a208421980c5077e368ab48c5330a5a59d6b3a9686ad1f1de42a7568d8bba1602b45c0c508655a1601b83c710160eca21bc8230a6614b4325843687cf14cc29780830bae0f9aa47c2c9291d348e3b9854e800300046919684ad1314cc298852d1a9618bc3bb865e9a731acc3704d238b32165421386630c9614cc297852d1a4634f47548d38ad0f14c429684e2ad0b00042ca8e468003000470f56759076208cb3a40019ca65a1400056778a6614b4b3b56858b0614cc2968e372cff1fec4109674a65b14bc2988d2e9c6f472c1d74e258a5e14c42628da707d234ba6d3c5330a6234726c6c5310a5a12341d7879d8f3a138a1e3c5330a5e59fa000ce530002369c2c883c70b0621ec6c643c78ffe211c1e38da91b46124c71e43c78ff21e142b485830a6614c40198e37078e123424984991d5e3a9c70093772cda3a121e3c583078d369e2c18da71d72124c1e3c0cb2c9500067298e250b0614cc2988001008601448e583af0ff21ffc3c28847078e38f474251cb89263902000c001265a472ab35c48d244b124c75751cb9c4a14cc2968ddd22e61fec41096849c7b14bc29696869c6f12049124e25ad16391a000c0bd0ad214cc298852d2d1a123424c84812cd610cc40f88210f0a1fec8e58001078e38946ee8e3726ee38f2b35c0bd0b0614cc29696892cd60ecab46c0bd0b06592a912c3b5244a114629785310ce21142b44d6892d171644726564b8a6614b4219964b075d5a2601b8dd495fb14bc298867108fa5a2457e8450ad1314bc296870f08fa1492b43c70f0a495a163238430ad0714cc29785d107bd209e0328799104d202640488232d03032c21953cd8a6614c49e6567f81020f82b3ecafd0a4d59ee0bc852688a714bc29880e108a559e61f08805108559de3218430aceb192c21856738a6659c62968d20acdf1df42a74437819210dab36c047078d59aeb258432acd31dd41ca56678ba20f923e4c1e70f91278e0e989e2accb1a6c3508eb0a30b0e1435a875e8c07180c8c2565f888202b48ad805b80b6597ab31c5c90b8e1602b30c6b30dc5597e2dc83d4a6771aec26a501386324cea7c1cf830586404ab28c63122b65944136565d8886155ab2dd2c905615356a6a915aacb309b48aa80b50409595e00d80b1040a456a33fc6830cfe1d7ab2ac6b70ebe1a0c26b505188fa4142b29c48120f959460588238aa53481c2d6952900b6456ab27c5af040959362d783050409592e41187fcac93110c33356478cf219dc3af56458df60cb2b21c117023248fa3f0c7770dd5150e3b2851d0d221bc43f08542ab531ac435785808c0f181cad456418d6613a4370563fa79e45a4722563d8ef62792b1dc4ed1b4958e63b7872cac6f0da496d5635888e100a80acf2305863cca7fbd0151fed58ce34d8d9cac63133402c83d680d71acc26a406980d6000403447b385fe1ecab17c5650ad25504a89846d003a0f52b16c5dd07e558ae2da875e99c31e049954c4fa72a3382581c40316060ffa1e7cc4f079d58a689d86f927c61cb2ac1d2f904e218ecac1562788724d2a877d391005648fc02782709fbb3f748778fbaac4b005c00f8070a96f0ea41d28404a21f15948a240a38972028c2584cd3867a0d246694ce199fa0cc467050ffa1fe4454279910e93bf187c20245ef93be17bc14d828f1879277e5038a270522277a2f7cc1f0bde))))) (q (q (q (ReplayFast.packedGroup 6 0x156c1d953c5842e421a9dcc0ad04e14e3e057862f0882454a9bcc6110cc94dae9968d9c908b1dbc422532dacca1a848e4443f8ef213ac21f51e58d6e5902087d1e5021d4c9e0a78660a62b2d544ee806114dd4c2e35f952ca6134fc4a3e53078452446a982c33d05424c9c9b59314a4831dcc2a94d859b0a490297fc1bd019e01d297dc41100b54bc62e495a8a5c30814902805322a91ea63d4810ea59f146c98252ab8ace15dc354529180264a4258fc4e919212c36130947895f72bec5898b1f16194a96249941ca533018cb2352858a724b3a929c0ad248f07549e242b7a5920ada912c0ad298110660eb841888c319c4070924682cf059c2308508a30703ac090515986260ada2a4c0070416362a27ec54925c213f28a6c62f0876199a76dc77f07293b4e1b396689d6b016c9904eb38efe2792751c0451cfb16249fa4e759ab648143334e658aca15c43544e5d846602149c74e4797c22ed456f8285066a2dc41128ba49c6f0c14702c6b50dd137a67698eda9bcb15bc2bb82b50269373eaca8e229b971d54af182ea81274bc40494dc187fe58b42034db1a5e2000a6d6c5892b81369e26681bc9b1b00dc22bc457000536168b691369afb4c84a7e94e49a930e1409895091a4b1ad41744ccb9e1e1982655c03502ee0262642c0230026046a4d1c25123d11cbe3bb8664839f072c0e789a28c0f181c3974c7581ae283a59dc3972bc9287625e9194801f079400749e78a7214ec3214987a5e621ea420c75b0e9219841fd86668e3b1d9438e483b8d46367241aca6315ba04045c247e78efe1982166c2a126f2042c16687e6905b53f405c805a904313b42a9480f834646ba404c6b3099d1e3642088348e031e340a646b78d4a1a742c04677870e18e43af441b89d63522000c0011076106a321c5ad07a1106e213968f000105ae0b5882c88330d9496241979cd2399424a8de8800359cc0cb8001084e4c2a1fec1db0725065e0cb843687e307742a841978ef200060cb843707e2065c000852d084e0fa432184591a510fc60cb8d8c833720942c083f10a19065e21381970a9e139c000852f1d52349a0cbcea92659015633c867b28dd00061fe80550a6214b455d805507fa14bc29685311ad600040cb8b3b195604140cd8d7122764f8c6be841a83371c2429883fd0a5a01540008cab020a065c59d852f1ad611c40cd86a90cf24a920cdc0010a6214b4213859b0b2e164cb448d6f0c8e39f470293e31d5611ec75d41978a6214b465585310a5a10646868381020605c4238868b0e7e066c0cb8739023e106c6b883551011106e298852d130e26242978d6b0a561be4b3291850ebe332c36282f51bc9106608181710a6214b44c389890a5e35ac238873f0a56066c0cb8739071210646b886f92cca32ac08f82ff1afa3794362875e88331a2c4048355069e32121fecea9265a01562138055034a0ff421b84eb22b10ff620c842707d210741e683a700aa3aa40dc852b0002591c238852d0d661d7c38086b707fa165c4bb8580883301540d981ad00021a2c39f819b032e1ce429687550e9e106c26a84eb15564a949298b291a7e20241aa8c9680ab19dc2138d550cee015440784c50832279a407c42718e9202629192ff24ed1ade2cd9145002e160233bc6b700a918ce31b83cd0845143e8a683c680ab0154213854f086d11961d485972d19015621380551aa910c6b23867b0cee06d4269405580aa0fa423240558002109c218867b0eaa52d4319863700aa1602232c0010b26119428796831c55143e40688212cee391a232c0010b2e3932218c7551a4a134c20c850e80ab14b475489768003109c21884650a9e00042138431101e11946d68745143a369c72985331012346a000c4270862203c2328dad0e8a28746d380550002394c2999145002200fc2a881a309aa481c6c28d1a943b28743dc4dad8a6614c468e8da788ca3aa44074d859d661244701482d82ce00aa404c82d091a2022232c5330a5a34844078431000214b42138d850756363423289771d62369c1e688250b020fc49844da79d62107421183f103664cec2c04d9f8c5e55ba6c6c5310a5a34c26c2c80f07d2109c321880e8a1f06ac0d98db10a1d35561f491529a4b134426781b30eaa108a523d2ab071928760d1855093074b7c1c648458c5e583c3af480f886e10c4213968e886320ec297852d1a6e10c44078427130620ec50e884508e2291a50ec431101e279e21386429307107420f874f25f5190e28385090e9e4c1a218c5330a5a20ec72988450c8610c24c0c16d2531190e41d8845101e01540008e530df2141c28681af08e214c429685331a96119426386f91306260429586430db21cb4a32875e908b20ec297852d108a279c2748d5e93cf20ec42285330a5a279c2748d4493cf109c407884513ce454c20e81ad098a14224f3c80f108a1d3c942883b0a5a34a2422c5310a5a20ec698482b8ee620aa41dc4eb265a203c2138e5d09d6369a415c9e724d1209637e87010b01203e2988533101e0fa468e84eb0a6614b440783e91a41190e299852d0c86351240fc0af0845203e99686b78a5e14b42758d368c873ae424984971cf64eac70144378a5e14b469b44319aaa1a4464f40c58b561adc2c04055818a390402a86431ca60004299852d086220944238e3d08e2125c8a2803f1bb9) (ReplayFast.packedGroup 6 0x10fcb4d81eb105a16e497c913702721afc23084d319e236729a0c25106ed4cb614b83a7087e5a6c0f5882d0b724be489b81390d7e11842698cf100b601d4a858d9d0c3255540288073007600f425c9575150656dc7c64cf18cf6484a230d69b19e21182909c5972d2d3f7621e805a99e30a5c97c84c500ea0144039803d007644dc2748619242633ca230c0752d3644dc230861983b646c2230d69b105a016c03a9553074e50f421f969b105a016c2dc8cc5226e1afc97c813900ea0144039803b007a13142748fdd09b2542c01695f103d60e1c0ea861922f63424a15932d042e415c6d68f91212a41fc678849905920c0c230532d9bd25a7c6b24d098ede4cb4b304619887e5a6c02d924b198a20b403a80cf22a617a41d3943d0b7244dc35f92f902720144039803b007a13142748fdd2626075426c950b03d60e1c17791bb0dae34248e4861929553f7692583872682076c7ee5341837a543419193411a493f7626c950b03aa3f7469282ef0dae1b743af86fb1a13316c9098d089fbb136416b8311063e1d7c3b786cf18b65a7c10b8fdd1e8e4124846817d166d5a7e6f48d099ad23424a8a8b36ad3710fc02895f7a62e518c13880ad00e954fe824820d1fc954b61b8825c887f10fc03a546f850227aa9ddc67f08d94db6a66831b23c53e665d3828316d1369e9eb84048d7f16d435f93c897c7111c9564ac984f62b225e3d4df11d12dbe56987b717392cee2148bb69033071c28a92328f8b5a6c5e6443f887e1f1421e949a8f8b3e6421f80cf084e53f41e08da726da4eec1c0877b23620e5c59d8445087a2f8c5af8a6116de2e545e383592c2a0dfc09485332536029c5d18adb1032055c0e087c497c72d541978ebd06b2585412b85ed17c54f6629081c724112f8e5e08b6917862e745f18ad2a5e70204979941ca7773e64af2538f8ede1b8c37486a309dd4db68fb8f99087e033c02894a7287a08f450583810ef60e5c3af8b3b29be1c8cb0f843d26d92cee9aa91f71f3210fc0678051294e50f43af8ff1167547de2da86b327913fc62f383190475369ea7e8051108a4e3c4e791f71fe2369c7f449cf939e51ba9c7c23d04820934b3b9355268a3f7c10690089b4f3e6421f80cd019e0144a53943d08220f64a0683d50ade01cc9aa803b07e60fdc9c7825d04ae4a449ec83171b4e4e129c7c6a707021dec1cb875f233a1be4282914106e947de01680729fe353f48518ff11fcd428e02893569fe3211404080bd012a1e8c4018051108a57dc1d893bb29b2482c36b8f91093242527ccc447087d2116a968f2e887f50f41d3969f1f321ddcac286670cca1b1c36f86d30b5a526c4f293c9015e4e3c21f84e90bba57b4b3180d7034e07548fb884525924d3c30a8371223e3204a9f8a511fe22df456590a316e954fe144953e9f333e6405788c72bc9577627f84b69f330144b4f920b29fa526ca0683d5098a13a42b28571077e3e643bd95e49f3357c427495e503b627948d886d705665a94b54901f041a3e64aee56a999325a9e1408c50ad4b2f048e08b78ad472e0c5c28a511daa2b2ab4fd43d00a25a7caf283810ef6076c0399355072e00f4a4387ad26b6526c1ec940d07aa518c37085650ae21d7c39086a90f723702b4fc3a70eee561433386650b5a526c9e480af271e1774b4f55858c5e5612b4fc7772bda1eb406b966318da069c34192849f073e0c82d48f5ad3e2dda476c8ff11da0a1447a56a185fe2e2e17a8b8aad3f2e141428b64ad3b17642ed875ead372f449ac8bcaad1723d4453828311d954d65bb89bd05062d927f8d53516bd2f8e3788521038e2f8c90482610c963fc2a84d509072d27f631894648e3b1a44270871c93e727cc4fe4fb3ad160a6414b899c9917165c33d86a893fb322c7d989fc93e75a6c4f9829916ed5a6e14b829b13795a6630d86090b01281e14b8a06ad2f47cc2c085df22a91c7628e871caa1b0b84a864a49a97e29240858a88a187430c5314bcf966e34246b295151ad12b765ee8bcf14c62a6456e46198b7207ac1d386190b02233434456958ede1ba2a5ec291150652f2ac9c5d90bbe49ca5f1c7650a422f8a6c2c28905222f72677c4211b09335e448825d04520dc4b418d9c9623335cac98b11069e33baac9c3352b255a4e80983910ebd343e54f8d0f1a295a4698580f922d95a36829907b09063e32881c4e11add2d9e17f84db16cd430e4d28295153d3f0e8818fc321855a2e4cc8a570536298ab44c76f0d515a1e33d846ca2271acc88950c98eaa1d1c3745059a19241642c29056ad071a6c3508580ad030d948fd4e378ef638da973c1dd01ad3f0e0a28fc29f670a545c24a27944e5a045e74faba5ce5a0c7d5848d1f655a0e247849121b55a0614a8d08acff0a6414d8baa9c8f391c57d834f2c0159f67de84891f710f662da86b307b14bce01b92f2a77711c423a848f20fe4eec7c85677a12608347f94c6d8d66134a62bcc6d18ae0a04684567584e2456cb25c0972aa14fc62ef93f0ab8309449a24fe79fce083482b4fe9a0d208347f453078aee4c1aa96c20d1e8d54260d28270a8f300e41d9546f9fc6083481a54658ee2199a232c67b08c9115e2c480c908ad506e3a287550ccd4fd63098254a7e34c3411a808504e14f8e7a381791f214f2ea0d83b0844300dc03f80950f361e8c8a788030442)) (q (ReplayFast.packedGroup 6 0x7348d2505fa54201ba4efc8b5085610bc4b689df12f926367e18427085255a44c649898eea2792452c1c1039222924c2c35b064924c6095916a925725d468488de91d70de41bf932c91c30e941d483fe91970d0c91b485d874e0eac4958e2312611f3e314885c823b13648e0811c8af311e4876411d89b21f3c475898926fa136401483a500320eac8a587cf11d623842bc85730ad615f44658029074a00641d58985023a040c88e8fb9121311cc7da48eb89b2417c4758908a0bf13649be897899570e9c1d4842708522df6ac6896c9627097412b8359047524660e3864e9213232426e896e8c9f10a4311864e91b30d3c99b92df26a51f3e4b884df11911e3e35a86e48baf06c43af455b8d6a0b9a192c16106490f8e46c890887871dec8e6439b96fa2c4a111d16f0a0d079e0f393c9208a0eac83d83a920ce0e94829802900323d0c04082230f361e8c40288030766156c5109084844732ac04c918f1f19079e1d483a503ce401448c82510809079e1d3905f075641ec1d49067074a414c2be80290736079c04185d70f1e1f3c1118309056a406c9e483c3244242121e1c0e707621fe440288290f060f8c1e193b2a7930e9482980371e851e3e1d490670bae020c1d5907b0f1e0f942799084a4c7498c232892f0052008401280192792588c13a88faa793498c4b0802900324f241b2893b11be232408d94e6a793498c232802527e60c24492908507520eac83384f320f5060e3b28182a4c70e941d488fb29e20a5414b8289247a22d44be891924de02b493194af12a2237c19a904504a256729b5c29504fe4cb6232892ea6371dec1ca52518e9a1d0c3724fd39fa6120c8854fab89b257a24efc43b074e0ea46ce446588ca277c4b04cf18ef60e5a4efc021003201cc8cc499589de394426b498f86b633c24c0c77b26551f0616f820486fb04a41be87c1266d255e26f8150928700a401080250032588a492c3a9075625444c089748e230d9c8ec4465916a258438891d5124a34241c3857d004200942bc857308ca18c43bf8419226608e4383965122aa081416f925088cb3eac4a1836523b20e941d48464928715ac2bc83a50752277a492c1d726cd1c46388896091d700a41d280190756452a388c8df11f652dc388861505162462388c71107520e941ff8427296e15f4014856b004a15e430f92b7124a09444a1870702de23ac010856b0ae6006429a839903be1e0403885cb24ca0814a64932c92870ea41d5931b0a0e06b43a79154924b4764475c299132a250c4ab87b7131d1c46a5b861d0c221c44475829912491c461458710a65b0b7c8be52ff8de24f6292fc1a524c1491630e94b6a42b1dd41ae955b2429470635994b48303042c3488180a297046c25850778d6613aca5a4fc387520eac9e94fab8c760e9c1d480b90849391e88490f3090244426cec62f083934260b1931a866f074c19b93588e6f02e439b4cf1a24a492266bc3050729332e18286b505d2068c8d847c58aca15c42e38cca8d7f1ad41739245026911863418466887f44dc98b415382a6561421f8387287a5a6c89b86bf08c2452cac28cd70bce1f1263fc9dd052a30723e2d58519ae1f149c88387287a0e9c63f4cd790ae20b6416915498ff20b42dc913702724d5411c934f06464bfa5bec34f15f52c4e57d8b1318fd118621f846102a52c7e58a8cfd0fd6334256ec7e529b9224630a924c8f8b4be498b940c88c301d4b2f86150fc1054e21f8387287a11842d6949b2c1a47dc9e49317017218ec2b385690b221654921813926aa054c44895f104ba0ad417486df238e134c3e292ff22a613fc92f47c58a0605bc1b591e082a701d4230843f29364c5c921861902a61f1414694a28f8b10fc230949b262e490c30c951888cb112c1ff4461887e0144afb807500b611943e286d725f246ec1778051105a542c039803b08c210f48fe8add23822f0256ec05f2d462c7a3e2c4652376016c02883a7287a10fc0f5882d25f2331489b924b0d7e01cc01e803b027216e4230838709a61f147ee80d724ba4c4c0ea8cd726d633c425c82511c8e41dc7d591c116f90afe15f8f9505823df215fc2bf0596408a3e2d2f9226e04e435f84d32376016c1d3943d03d620b466295f10b7210f49258231252a0e1ca4380d722a649740ea936b06ee0ca43a184ff23ca4eea232c05b00a210fc0f5882d25f2331489b924b0d7e542c039803b027216e4230838722f636749ad81db019e07548a985e90f8a134c8c6947b252a1b9c352846515ba3f0ca5e8a4c8f8b331402d92f9226e04e421f83871b3a4d6c06781d503b606fc8bd8051074e50f492586bf2a1601cc01d95f10b721184684932d262650ac1b88e4704ba13a42f6927f20ee1f1432590488f8b43743e295c72bf94cb61c39295063e1d7c27486cf20ee52f45aa4d0983d634226cec05b087a521a588c1d305fe214a583d31728c609c2230c4612d3601d40288073007a3f742034461a87a10fcb4d91370d7e01d402895f100e600ec01e8461265a3674588805b2aaa0e9c0f5882d0b724be409c84d319e212e4a8586e72376316c583843d20c92c1e5448ca515322c1a588c05b249655541d381eb105a16e497c91370272134c67884b9198a0e1c213948722a64974aa987430dce46ec9a0832916223eac69555538ebe13fc9dd4d9d874e) (q (ReplayFast.packedGroup 6 0x92c8e995ad28fd092ead6824b03de07b4192922f12220ccc7fd424b83de07b4192922f049609dc1a4894a84ef07bc0f68325245e24a413b8279115d092e0f6824b067e3fea13bd1d30649092e125892904ee09ec472427792524b6c13b88dc849707b41928929049623b4451828711ca18440f6900a91db0cfc482434984ee24a21a0c92904ee09e44584325864a24141a4432591da0d2411e834103de07b41a6835712620c9446e48ed869224a41a0827712d1238637686ef0de244c21a4c8e12b5a249c483834911c724a40f581ed1ff609847f248e186822346ad68910919f233c4af827d1251233e494825f11d9230ea408928868324a40f7802703d607b400b95ad119e2384474892703e60d044c288d71186241c1aa810102363e5a1a0d5ad11c224a446788e903e607bc0f5890d0682241c150909a919f233c96d95ad11a207bc0f588e291c3238446792db2b5a24a447f82751245238613d892891a324a44a4827b1215233e49f88eb128e233c45f82991325233e4a39625127e23ac8ec88cf12a222f4470898b005225540f788d112820184180833d1df624d4150894891c30744494809f0a5a07bc0f5893d11a22504030830111c23bd42ad81f3129123864a088d112520dfc0f78027002e1b5418293f7129203f408d81290f6a23840ad895492a3251c14089288303055c0c04947927e23ac49488a7050e23fa49fd47f1251238e182855a918715fc2b6857b0aea230a467c991119e24fc0f781ed067a0d544a9898511c5233e45d88cf003e005c0368ee2919f23f403088ce926b0c1477f43538662241a1a0c353120e24d41a0894486a7251c19e83531219251e493833912b1250e0f781eb0ab524f60f5926492071edc481493b83da09148014933ac8a0db2199c33311ae0cd4486433386660d2c46d4931922225a41a0894a925f248c4b3833312a924b6276854e925757147604929925a24960f581ed0fba215c037c01f03d6005c03788f9111315b42ba85ca8f1b1e34444490f8afe15b42bd857517e923e693288f8920b07b447dcf3704823fea475c61529f5239e0f781ed06c248ba470c1ef03da0d7c19248df86ce07b49fa480f85ce0b943a2880e9197070492a88ca91ab13b4259402982da00a2464c36b032122d635a8306914b131497c489989d201aa42ec4df1261214e36186cf0ebd196e329865b2c8d1c0e69f8b290a3634da380c7550e8e1b822bec6b10b7511de7cd88991f563f4a232c1a5035a06321d5c03d00e10ea600c86ff0e06598a1d3c48d08ee43b21d2c489090e11cc87841e78a32148c28f8d76823b3d8486e81791f5900a60f781ed0e0a0cb2012ca272cfe281c4e440219f66430a00cc93b119200640f38025004211944b083ab0ed200a4094812b04f62172014c1cd023a251c1d491a5020a03f40a8898d247a02f402f877b0afa00a41d283a70c32279415986df0dae3e147c1901f24ca011c73e43ab875625e2010d32d03cd006608e92630032008403943ab8e0213b4a0190770756214a380c779023a008400c9263245a01ba1d4c11d0042006421383a924c622941f8806e8753109c0128947023a0e9c1d488d5114a1de483b84ed12e223ac46488b512de04ac21681c912da3aa420f928912ea027438088de914b25e4452802491ab109c46088d5084e0e9c1d48b7c91ab0094214897891831de4af948a59956277a1f1c76920f5079e470811d03ce0f8c2769077114a0eae6848019005204844a383a5075625c4464896f12ea04142278fa51f6a3f2c36b84931f992296222885389da237c00c8029024241dc4a3811d075625c4464896f0256229408090a7029a25d449287af1f8624ac19d91b724ee25fa1f1c979128623041f1846512c248f442948c191f64dac45a48538ef6251c08e83c32c2a3af4497832f11aa2414ab388c087c7109c0128947023a530c1428349068e0cc41f192451266239c4ad80ad25710f8e1f189292406243a2b9c777112115ae3bb924c804b008400c8073004a23ec49e8853004215cc102856b246d24be3bd892e90a722d43bb80210ae6081491d892f10a62582497c11d004200644f28073125e498a49ed36b11f524be36f926490a709f44974025823a214c1828961127a017c93186df0dba25f447d83a712a2476c02f929724ca48f492b8631084e251c08e893b12f227bc012493d803200840398853060a25841d383ab1c46251c08e92630dae1b7c36e88fb24ca0b5c91e893d09da25e44be88c912e21db4318812b2b36199a49ec029074a00641d581211da24fdc49e498d916a018447d485392fa4b7c42988fb052a22d24a8c8b511f601844644853a5be4d4c1d391db0042006403991c122d648f43189297004b02b44a3811d0052008401280192c4625b44bc9303295e4a5446f89512a2a0cd44bf8bf910a614544c651c18032008403991c0a6a74b7c996c28911f54b7e4b0877b08ca48f4407916aa10b1ab4842518f884a112a4a3c8c9128e0bbcb1e918f12c1488615a8cca928f00842b58573003201bc910923d11f60c0c17d8961128e48de2e59264928f0bbc3bb91af034645ac4a35221a31e11928e6d5d11ddd24ae0ad8157125547062239564a31f0bfc49d516b8d6a0baa8a5c77b06b20e52380c52f02061c023e7c37f0f9d437e86c848121bd42162279520a0f7) (ReplayFast.packedGroup 6 0x74c17f8ab883a7342c29c8d5d01fa206c3f987b110ba2ae20ccc1a903620634a13836b065e0da460f8539186e2ffc29a88a3114e1db41b18c170de6074c0cc8c0f036e1d5c07e88ab05d20a7c8d087e30fde206c17e8b58915714e461b82ef10361fcc3d8885d14e1229e61d836b1acd228e2899458889f14d429c8537188631142278c3a914314d429c85371ae235dc2278d66913f14ec44f85110a26351c2158a28913f14dc29d889d0856354a44eca230a3a28c21c6c5370a7650ec6a141998d5a0bc415081990719226e6da85d5285e393c1238e0e8bab1754716468f9d2613cc752468d835206c40c685f59b6a03f405045f1825641ea2d2cddf09cb139472a44fd8972386c257440f8d4648a21eec46d0cf61bd439843b793923a621a4c6010c1a16021a0c6050c2e346219fc42b085a3592141c1cd0202148499c933684970e043bf867e80df00e41d8400f80de1ddc007862f049619940378615127d092e037843b001d078e35986e4820f04ac6bc40ff9f9e44747dc40298a363e92007c00f116600a407f842725c6257a07fc96b085625da014c33f1165003e007802912520a04453409f911224f2014c929050e003e1a488bd03c603fc08389771252087c125833f001e0d6413f88f2801f07442968929013e087c197837f1142258c4a586290052239c4b28969126e056428a83b70eca238400793588497087c49488db06b20a0c46e410781fe092c494810705062442125c0ff069224a41258279123d092e45e892901fe078c125827911ad092e494824b04f22434014891c849707442968929013e087c197837f02b21454083890d123622741ae8629124e241c1db876526b21bbc007c40f2712212c27e88190ba2216c347800e820f09e449440ff83c622f41a4821f065e24a41bf88a3116e226c45d88af038e14cc0538629005222e40ac8515049622ac1a0835d117e22b41db876526b21bbc2079389109613f440c85f50be2216c007c68d122e0f7408380ff0b4a003a125c029117214540ac821f065e0d6447388b1117e22b43b689e327120b2440c41e3917a0d2449488b304fe234c47e8929116609fc125823d12f623fc46f890303c6251444f92be849722f44bd821f06120dd4125890e917b22f447fc939125222c413e88a6917b087c1b2893e869324a41a488bd04fe23fa1a4c3491252097c10f893f06ce24e4b45827d11610d268428348927324a412f827f2d150d261a48938926f24a41418936869315b42bf83490d52430e276909b8efa110c2a7434983de0d242219064a10b4abc4bd50778b2e55c280ac1632281402e2c986a894e7164430f424f94e6093c53a84dd1885016602c945e9fa705b4382938508d60ca27e5c99303193f0e0ea8dc703193ece04685e9046d3eb605b802a83031bc40c04fab87124fb414780ad13893e960ac920f298a53727cdc051075513f60ac81c709f93e5e8c8816e9e9b139c2a981a30f713c3e33d84a124213bee2d781eb0b261b348b396471deb179c2c04ed18b5e172a2d8c5b12c551e363c69084803300649094eb180325a0a74fc0192d311f1600c87c49d33006498e4e8980324bc273ec019260d39be00c91e48d6f006435b46078032181a0cdc0190335209600c8824818b0064062416b803205aa719c01921dd37d600c96429b8f006496c4d9b8032583a68cc0192b51342600c929c99af0064b324cab8032598a301c0190c052df600c8eb0944f0064ab14a0780324bf24f7c01926fd277e00c934c939300648f949b580324d3a4c9c01925d1264600c8f0e931b006488d4881803222024c5c0192391261600c91b492ff006489e497d803244fa015c0190055160600c858092f31ad4274935e92eb400c1208f3e92e340547a5495782561db44ab496f8032459c2f386b68bf31c3c2fc496d84ca259e12b957c8ac3225c387879f0f46217c43886970ac2224a4b0c03701260ed24adc1eb2bda499248bc1ef03d6245a2ebc1af0bad18860e386208307071c0c143a789120e9a1cdc3890735256601b83b092ab001c94c44318a7210c21aad17f06a90d4e3578352925b1de4496495389d2444a4a8c77b19ad253607a91589293163c95249478efe1baa410c7731041073e0e981ce92831abcb19493b8eda3462000c0011be924d60008e6e926300046cd492f80023a7a485c0011c6524160008dc691db000474448eb80023a62472c01904be24a491f48e388fe4faa468c1c7246518863b292808297071c0a543558bc626d21a9c5712a890ce61aa9566866708f431043258eca47d213bc4912b95092e0f6861129bd087e0f6824b12520ccc13b821f1ff509de19288eb04ed0c96ad68339064a248a19cc90504970d4c21383390496521c9c34353ab5a0d4c487432584960c94494828523aa24421a9c92904f656b419c81ef03da0c94917835311c6474c4974353ab5a092c19c81ef03da0c9491788d12c6e239448683531221239649d8f3e91c7111c19c48d1925207b44918955043e24ec7a6433984960c948ea833911a20cc449c48d1867207bc0f68325245e24a414188ae867307bc0f68325245e252c49b833911a10d26013801702350cfe1418928866707bc0f68325245e2532125c24b064a1874a7d824b849609dc11f88e284ef24a419282771156474ca404277a90624a2125c3251252)))) (q (q (ReplayFast.packedGroup 6 0x172a239c4730a6a14ec2258a0f1c6911ce121817f014a091c23986df095e03bc32c80750c2a14dc29d8dc107fe004ca17811b02e216946d58aed2629169629d85371b8201e405284711c4238d46da858f01922582239c24702fe11cc0524247848e090c0bf80a50a7214dc1fc83fb0bea19c42d291c30bdd1a3629b85390b4a470c71c4671814a50dc25486711d3a3a6c74584bd1d6d17d612183fb07f2029412385390a6e17d4a1b84a90ce23a7474d8e8b097a13cc65446718a6a14e433884091d263a3c29f84bd1a6119c629a85370a76348468f853f0d1d17d60d88243035206341fd817f0dbe17d46ff85d31ba117d60d881a9031a14d422a8dc91bee174e0bc8afe88ab14fc64b444f93ce389a123ce2713ce05fa121c2470e921d44396817f014a14e429b8e551c16393c6ef858b089e079438785d3048638b42fa83a10f8e20044f38e2708aa3884a1b84a91c72175471f84bd1ad911560528471075d090e72a8e4f0e1e113c2c5942f1c1e090ca118e268487174c0f2839f0b4e090c8c342479caa382c727858b03ca1c3c2e9833f08aa38b4a178e0f2846389c1cf85a7230e091c6da44559caa0cfc0f28e4f0bea115219fc6710ce60cfc71c45f58a7214ec2cf85a707a2389a22ac3a10ba639542c587c710b220c443c8455112a38e4a1284e48ba717442e98e2d285e383a2f7c6df096511ce36f84b8889f19ac3388e1b1c71102e052840b1ca905fe0528e5502fe102e7108db5014203f443b84b7067f5094709417f908239240d481b102fe02840bc80fd031a06ec29a81a90a760cfc1fd8c751c690cfe3a887490e5a393c322870f169105fe3a88749067e0fec396817f1bb10cfe0dd8535035214ec63a8dc882ff1c3c3228d40820f137c69a40e3a2e600e408840a582fe038c0528063041a3922052c5370a6a029408387490352102c8d795e7089e0cfc17f8e1888171b54071438d9c920664031433f814a041c521417f814a041c29a853702fd06661098d8e82ff2b545e685151795029607180a508fe11cc0bf81990da6166c9d58dfe8333038c0bf859b014a11fca14417f9b0202960719411020e02947398495023e37ea052c0e32822166c05293ab1bf502960719411014a516a071c17f0ea21d2429c85370a761cb4071962d07f2008c234833f03323ab423d8e7e833311f40cc433f8e921d440bf872d01c60fdc30e8611037606a429b833f1872358414980d714450cfe08387490ea205fc39686110c3a038c29d83f7071a06ec29a81a90a2a351461d85ef067e102a2f7c1bb0a6a06a46e480910817035c512438d837606a459b8ae70526035c4d8417f820e05fc2fa8b3882ff14d429b81e702fe144428b8b4682ff14dc29a81e71686147459f40e3820e14d429b817f01c60e3420581e70a3e18446ba440b8a6e2c9a1c6c5110a2e14645a386111689038e0bf85350a6e038c28c851f1a6d038e0bf80e3020e14d41c6842916510e3629a85370a762cc42888b2e81c717bc1c6940f0816125c071440b9c0e3a8424a840a8bdf11f423d8ea108170fec73f438d9d5a3a6c24983fb1ce505fe08385f51672187430885ef02fe2cdc573828d15a905fe3a88749020e17d459c87310c22187429a85390a6e14eca2c85151872355c6a1838d1ac21da414895e706ba338c1bd81570d1a102c0bf8ab28d1b14dc3ad82931afe09ec51181f1277231a22fac1070a6a14dc2fa9361166917d629a85370a42146c6af45ef820e371429a85ef166a05e408f8df28bdf14dcac381071645113e08385350a6e328c65085151601041e0d481b1020e06320e9c78724365012071c1d31c0e11f42498dfb01c637b20e9c4891bfd041e34681d3020e08f422785f50de617bc44d861f10721964a17885c913717d4379856f0c02172a42ec1bb0352035c44f89749073041c11e844f10721bcca0781bb1c72187c32c924707fe227c92c89e71d3a12f474146f3a9be50bc9d584048bdf509c1b48107281e14dc30885ef1a0a0a446b045ef847a06ec0d485ef01ae0fdc2ea45f58b221654202942f29bd113e2278535194614d422794270de6341c1ad8ce50bea359c29c85351ab214dc6af8749035246bc177930523623322379c535089e041c0dd82911aca0a3c9238a248beb14d422785371abe503ca1381070ea21d241b48d070bea1cb430882911ac917d6395889a889f17d40e9d40f03a611f423d921f24b21b4c73f41d3a81e38e20ccc4931ce5041e08381a903620632083c1d30332509c29a80fd281e041c1b58369089e30146118dcd0142217473082ff14e9041ea07942701fa0664083851703a614d462588a1196a0d946e680a10de6398442ec85d0dbe3a9242ec4890daa3ab2379c5351a2e0bfc562410783a60664a13832f0a6a06a40d88537188a0d941b5818d195e344408382ff157d041e29b8535195e35dc3488767281e03f408384731cc2373475686d50141041e07e85370a6a32bc29c8d6b157e072c08341d38332509c29b851d0a221bcc42e81d31146311c1b28d1291470dac1b48c2090bb14e429b8d6d06d63102379ccb106d6300a0e9c1990a22509c0e9836b0a6e30ba0e9c19909b6144428e9427065e14dc0e994c305fe2b020e9c1bb084e47f444f4199833214dc6934199a84e0cbc29a81a90362228c4538199187e0d940c68ca71a16) (ReplayFast.packedGroup 6 0x209e2c8888105a920662528c8a8f9f111c30a84068f8f0e0466585f50ba63bd2125c24b0f8e051c0a18f7e8f8f3b840a28ecc8497568477440398072092a02cc03900b11eae01c8efa8b6300e42d847a980723f2a32dc0390cb51e4e01c896e8ebf00e4429475b8072596a3abc0392d391d4601c95528e9300e49dd470b80725a4a379c0392a191a5e01c91828d2b00e472e42b780720ada33bc0390ced1a4e01c8d488d1f00e499f468d8072595233fc03927cd19c601c94d48cdf00e433f466d8072591a334c0392c1517d601c91848bdf00e4a2545d580724dc22e9c0392591171601c93488a7700e49a840f3807203ca29cc039132514de01c92ca8a6b00e48ee452b807245f227ec039243113e601c911689cb00e48e344db8072262a25ec03922cd113e01c9170871b00e48cf433f8072455a123c0390cd103ae01c80ea842300e43af41bd807206f20e9c1d5144d026e01c867f013506ee54e84db153506de0db81bb179a137c5e441bb89c257520dbca5d14be136c53041b19a321b920d4c409008e209c21a400d807201641ea4005801a001404a41838ef213ac69c417f8bbe094411a8fb324f100e601c8e4282e7013c945413f869e278a09ec1591031043eada84db09c22a9a071ccf509be2a5a06ec6010cc9034e2cb8246814b08e42bb82b480c7008c11c404980224c4201cc10f01ba00e40248daf09f2050472480a500c6084425e84a71b1e50f471080491c920294238924f0ff64f7c71340a1990e32242898c8c807300e407180491c92034c05284711b1e3864710813d1caa0cfc6da80a102f2523c16487a910f904f602480d3260104469d686e8807304f401c8049022104f602480dd00c6034c70c80491c9216240528471076a074c3fd41119b5e043e02480d3014a1d243ab93e50dc5038e06980491c92486c05287490eae037403182130dd24c242538e2081bb05fc024c4bd014a012424d8e39097a029402484a70e921d4407185ed0e5a0372071c0491c9e0fe471680e300920fec71a40e389e601240d483fb037614d429b853b01ae285206ec0a5009206c425e84a903521712037c80510524fba024ce2101ba01bc27c84bd014a012425584711caa0cfc6c7858f006621ec8e887ff0602217c27e87090d25037603784f9009200eca0b82091c1501be02480dd0076505c02484f901ba01bc19f858f0076034c0528471037606dc0d4875705d6038c34a869327aa0af43848e4f1c261644076945326460acc99485770c3e491c03a40e38b1e029423890a480df12f403780a481bb03746c7858f089e011c82580c31b69037625e80a5009201be2558e548093034c05285d3096e509471080491bbe13940878ddf1caa06dc0698757284a0ba492184bd014a11c429c85370b1e45cc3ff885f00de0374237866b0d2901be052847122e61ffc42f88030f56163c01c84d90eb606ec29a852b0a6e14ec0718113027a04fc0bc817302f61a5434c82710cde19b4385870f03064b3c63887cf1a9d012671080d3014a174c25b94250baa01bc6f38e071bc619cc15e804880df5094069806f021f398c72d858f071901bea12806f05920aec72f406fa84a029423885350a7214dc03780dd01be11bc6c88e5f0cd605042c79173021e1ffc0b8885f2a022912037c06f014a11c46c88e5f0282038a037c0a508e201bc33985ee80df02942388dab0282044403745ef8b1e45cc9f487fe8bab175401c80331b1117566f680311b29174e36984bc89fb14d429b8aa91556144c55744f981a6386225ec0d3014a1d5c9c187490352034c8d785350a6e42c470c845588aa0c0417e8a9688ab296417f8ba6881700ec08d4199860a046c0088204821b1b5425c41079a7e03660838aae81a7043427c80d91c42034c71f81991bbe39543a887490a6a06a40d884551c6a0fec3968e4f031a51743878b08821b04340f884bd01b2034c0528e21033212cc226868c8333034c71f810d03e235fca1b819881b30eb427c80d9081602941d680d309fa16962b485710b9503660528471021a0eb406984f9097213f471f8e550b1e0ebc3fd87870ffe217c33581bb0a6a06a431f85a51c924f5473b8e4f1b1e196406c8e350196169e29f8a168b4b486c2df44f9821a07c425ec6d500c5090ea1983f281a7043405281a90362090c36f80d322ca013c73b80731b5e12dc951844d0d1a174c6da40d3821a1b7c12180a5097a12a424d8daf0ea206ec3a48535035206c429d818d09f21cb41fd861101a6283c6e481790ea21d2429b84f90e5a2c9c1fc85d4897b38846c786df1c92486c10c9308871b029423883af0ffe217c40187ab058619cc424869702e21c2427c424383e21b4c031410d84861b5c705810d287a389c2d38243014a11c471f838d1c4217bc7248589075e1fe43c28a1d1c7245e46ef8039041a4bba1c6c10d287a389c1219441033338e425e85350a7214dc6978d310baa14fc1fa8e34821b382c12180a508e214d429b8d8f008a169471f81991c4212b4a208ddf1c72038401881430d461b54522838d02e2019c3c9810c8333363c70582430bea486c0cc93088beb1b5472445ef8daa090a2e2c18d09f1169636b824288e7144c56c42478bbe1cac128861e848705fc121824708e6164405286df09fa15c42d244f98a6a14dc38184f90a2a144c59645a58b8a)) (q (ReplayFast.packedGroup 6 0xbc061949f11f6177c2c8821f0b5e16040d48265070e08f41468215204a17f436d85d30cde1a34808904302da07a4073903f0812020421a88230f11264ea4f898b0b22264c32c8ed09327262c0a9949f11f6087c0d48265070e08f4820934b12c20ca20b6c08d2c5a47fc0b691a91fa5262e79b80751dc6030c8248219138925ee1fb842492df00dc49b863f047d25ae09d81bc92d354244b28fab174d2596144828b1409258e744844e92c316442ef865910b24d5411c4945928a06a24a5cba7051e27124a2c6310229249e493861e927f1d343a186e2924f0e1c48ec2650b5e21ea487c61f10f7346426d423f847e112a2e1c61f119a16043ba928486af1c943364329941e08fe8ec90d28353527c43d93ed258a069496d890f0c7e170c11e86510cb208fc7d993450652454c00d92070352092479f8ec11e5e032c10589c483533cdc7719041207e3f9481e80c9005e082c0d4423f8b8621ec32c93ed25b6243c96391d92312184448e823f1dba032c4d78357143524767719047019626bc50b8521143521ee2e1949f0b22282c47d823d1fb6474c29441f580ca1e443cc9147100607d42ac887a921f08f448e949e8b87170ca4f4409a07e102481e45c38b8623ec11e9345010a249c06881db121e0352493c23d124e23ea49bc58925d923ee47d823f04923cc22e1c939126e24fc12485c31d8124fe49c8ee30b8708642e1493d87f63ce249bc23d123b24dc11e8f37048224747fd4939a09209247a34937847e092448e8f3084f301142d182190066162413c47cb88760f422e1d527138909e63e585c304f22bba493d3552689247e1fd903a865316bc10f93450bbe164400d8089046a160489086ff065124768ba934492370b24826491789fa081a488d4070dce165c68c490f888e282a486c0ed0055241e025951e91fb23f4483899b0216265a483c103020a26aa47ec9a113ee04044d848b3a01241a47a3907f11664232473c1d502c20632471c9850e59236eaa48c0691a7209445e40e181c22772458c97d09ad225e0d381b901ad007e00f82ef00ea58f49ab9165009a191a3c1c8e700e9191e8b58cb88bf3100c046825685ab209428340df8e8a1d54332403582de06f200fd16511fa03f49d3949b0b2a00d49ab88b10036007c00e804b009a238447180df00ea074c46386d505aa00d445893570096037c03a88c7274e007c0e9916511c2013400d86470daa0c1c12b86b50db63fc439685f88c8f097406f45f9860e0dc4a68825685ab0fe430a861d0dbe12cc2e5857108de49e41b893f283cb095c18b825c81bf037c03a40e1921e30a206fc0350dbe00d49ab804d009622c406b86d5034e4e9c00f801b2936238c00e88fd0b2a03f425986c90db6037c2e580dd0b02117c34183f3089e100a06fc5710b8e175423784ff0df20b542014035a2ca4d5c02588e1003600d411e8195268a431201ad49b26ae013447180431162459447e80fd0bf20fe47f190291e6a40b4455902b03ca0e7c01a80c900061024040879b0f06201407080df121a0f822fcd033116240b481b86471e6a03248b28fe326ae012c470801f003623f49d3847102f2225c201879b0f3e1e8c483914f108e21c42b78b0d0bf20fcc7fc903909e2236c11b84a111a6292c293490f885630c2486c4f1205e470c8074907a6ae007c00d83f907ea4e9c2ca85cb0eee1994a3389912352521c03a49039f4e128c8634901907a138a0d8c6b7036123fe06e858091fb23f403a40dd8c560372397d345046e551c2b7872f0b9523f69ab88b10096035c0ed88e7009e23843539357003e4e9c45881d30092012c06b81db034e521c473804f11c2006c2e3877711fa1994308860106920ddc35b866f0ba614dc25986df223e4e4c7c048fdabea23ceaa3957c91cf4d5c00f93a71162012c02788e10036165446395e50c2a095c3bb86651322562448094672c69238e44c93a691c3456caf7827091bf2eec5df88dd89be296246dc1d300e9235e4f58a0504fa2712469c61504ae100c9eb9385285922fe2e982b2917b17941f945038a06175a45dc323047122e64e2842b176d0a8e2c582a2916f0c8c11d48b3806a238a458c8b100e91e96a9195048d33162c38785f91b6e1a6204dc8250135044e1c183a9042101be0708179006a01bc3d2811291634d5c00f803d009e007422395ef1d3216542e5856f019e0fec45988b10daa58f435348b1803e013c00e8e99003622c435348b3819e006c12e825704760e0c18b853491630e04b1e877b0a6a13941cb831b26da0da47cb48afa31a49e48e1427597fa2de413a8c50915b41cc0bc8f3e91573cd481981791efd229e64c8c8f0852325a450c5210a262c9a038c5951b3e00f445083f5087a109405b8070801300bc00444418882457a451c1d50a75228640f961c913f2f044e28bbf103e2cea3dfc4e1020a0bfc3b683470f7d226e2c8960c81f3015c02981bc80cf03e43438e288063011c10d81410062019a44ac5890b424edc14685be91034dd4098846e905b331441694fc90fb21f44408fcd09263ed2440c47b08fa3ef243ed2cd1fb121e637d835d0e6121de4be811928d12176317843b22a61084a9e48598b5e490c32b89b50b021ae41084853a3621dec9aa84f920260e5a424c38105be0b743858841811206f241cc6b528c120c60de8dc7048d) (q (ReplayFast.packedGroup 6 0x8c05882930eaa06a44e4870129420e3c15781bd1eaa1a22149c25f12520e1c10882710d7216dc102428b80da1844073823d21a602b41458363261a4d54a57428b847a039c1b6831100da184486986170e561c8c39485df04be24a41c38d1904221b8c132830705da28e43d6406d80da2aa431892ad0876039c3bf823d0812097c49483870516075c1ad818d276a4c349f880130036008c058805b024220c41948849086a532410884e92402478a145c0e700da18342ef823d06ea0c6455c406d847a14a404b961f15822aa41c380e705260a2c0eb835b261a4fc4009801b016201b4102884926c90a2e199828b051a2694180823d0a52025c26580e706ea151418c81010ef608443598a2d1486272c99a4a438a425112149c23d0a52025c2b4961f070e039c149835b261a4fc400d802324420812149cad9047a14a404b83330996039c1ba854506321dec2fa82110d660a4c52189cb87320d446d24293820214844e5829317aa2b9c5cb49cb937e272c573c2f528892b664cc829314c52b06554823d015a59d41328be3047a02b4b3a8aa92332587c30c921c9553039c11e836f081208bc5544ab98c62097c49483870eee2ace68c82109553039c11e83771552494c1244aa984be24a41c3961f21a602b40ea967501a203e40de820502621ea254dcd85176129c617c8b98949313f4102499797722f0c4cb8bbe948727341498bdc9473092422394f287170e2c7fe4a319e7609047ff4a27892a21f250ac87d093248aa4fec6ff0b0108fe008823e8d774a1435d858093d73e3451c908a93cf598427749b5954a340c26f8d06837706ec27084dd1a191c760e6871c9343145c688489d913a14442898a28933b07344ce49978a3a48224c9c68901e6116c09d498b8efa59224b7c66f096d25a6939874713c9259675894b880d3030c03442e385c63b5c0a28f1a92c33d5c75f81451d8d252e3b79190928b247c3488fa8927b03cc90849399eae3b0a493d34b2859247e48f8495092e42f248fd0b90932434248ec4931f4d23ee24c849721e51af62478491091643e22d8c5b107a91ae635e86b90b01238612f89290c7218d435b870090471dbc12f89290d8a19dc75847c18bca08423cccf23049a3e4a3c8c6c50da208423c4d3f104d91d2e2ef85808e27008c09d45c5a01209047a345c39e86090480245a784be24a41c385df04ca243a2acc0c31e8510d62e28189030e25aa204c31701124c321e4c3170379038e0718cf8873f52fc5248aa486af1c8c394821086a31b2c36e8210869b021405d434b9a321b8a1a2c3451ec106a631c81a8868b03240618f0c865316dc3e042e3828e05047e8427983e2001c2e982e30eae1602124c965129508fe00e8e3283eb07d46268b1483eb0d341a58b2c83531d543a380970bb2554475886e281cf039c0fa84470352039c056823f1e6e09248cc80d103aa09e41488b1506a23202124c23d0352527c47d85df01ce02b4124804f047e3cdc7a294f307fa474c73b85292c3e3c8c0c885971c6205ec15f8afe847f08f4a4f88fb0bbe087c0d480e7015a09240b6823f1271092610f967504e21d1c3a786391d621cc211fc249293e039c0fa8fdd207a0fec81d80370b120ecc3fd8787112907d607388fb293e06a41c3821f047a035411f81f50c62258491d427996560d2c67d423f928a07d607381a9015a231ca7940e7a93e23ec0d4821f047a09e4073865902da4c5c11f40e784f2527c1948657035218c407382491e7e07d479c83451d82032c2c888fb0bbe0e1c10f8357073e16042d7896911c10e7e33685d3057e27d21abcf3f24b23d0cb3785a71e890ca60738249035209e479f949f11f6087c11e8328868b007c8b2931683eb039c1248f3f293e09e42c888fb0bbe06a41c383451d82032c0fa86310cae0d5c4b4915a86af087c2d785810cda174c7a58f33058227d21a2c0e704923cfc13c949f11f606a41c3821f047a0d14318865712c225a41384345843e0ca60b69317065107d601980e7049206a412f83451e5e011410581f4868b08f4a4f82790b2223ec2ef861f03520e1c10f891c84f3527c0738249068a24f40d480e704923d1c1a280751d8208f41ab93171e5e08fc31f827886af23ec0d4826504c6039c1248f470b12087ca4f834500ea3b0410c85df047a51f43fd878706ae3cec1cf863f1c190d5e1248f45070e08f497c85b900b610ec86983570b863d2c30b871309950d5e1c38356873f25ec11f434581ce09247a38f3f0c9606a41a28ec10196286431889fd255a286c1a68a04868b039c1248f3f035208f40a9934b065218c44fe92ad06890d5e2cb801906ae187a073c39f01ce06a498b949f047a0f2432c823e87930e7c0d480e7262e527c11e9041065218c48ad865712d10e7e0738fe52092168ca9f81a9262e3cdca4f823d073e25bc48f439f9e6e54fc82080c9138905b62c885df124d039e47d81a904ca527c2ef8387043e08f44c585910b5e039c32c890e81cf264c771949f11f6177c4c58591043e16bc2c081a904ca0e1c11e80e700b64be498980c50dfe113c2e190d281cf410479b802f0186527c47d85df0b22087c2d78581035208f481e934b008e039c03287910f321e14402880302da157c2ac948d20760fe481f84090e9505b681e83cb079212ec0b6840881cf40f4023839f1e6e) (ReplayFast.packedGroup 6 0xe142c086b90ba604d211acba705e22e320caceb52615039eb2b8234812f320454b810519e501de4f794ae8087010c04b8077032a3f6c44580e70ce20c14afa884e8ce3039c04b8195008601dc4458fdb0ef646bc0d295f522a9039e04b8195047a039c021807711161dec7ed83870b22003c2ef85291a322192124c3f70a9a49a43474195832a025c03a4195832a09240218671012e28d49308857016a59320cac671008601dc32b8249235e0694930953703460e0432886590b22025c007952312ea52140ca8301137e180449b85d319552376aa081b322a519c603b8043049216442ef80e7047a0e0446e890308120e3c338808520262ae249bc6b905d123761248903276a010c11e80e7012e003c03b81a522b616bc2ef86510cae164446e90130f8e595a481c0770bbe08f407382490702010c04b800f15da258a479c961127123762c88ab8912b06cc2fe82708e5f17243bb85c70d92136c089836e828f0224a18407780ee025ca71407784921dec3978387012e003c02180e7047a2bc431885c90b8e01d4a6f80770f8e595c809833f09ca084489690c50d66051c10a8a6111ba297a42cc2392ca216bcb2b47dda67a456a124c09704911cbe04b8a3486e70e1c138826d067e02c4809423184620c44144c6b905d9029e336896e812f010c073823d014e025c2c880d714160e1c14440d78b220e04b1e877b0d921d5c06b861e8513564c30f872901af1c8c2ea85ca812f035c0218373015a08f4053809704e216bc90e8619070e537c0a980e726aa404c2fa833f0ef20a248964373808608f4a6f80a701ce282c5768381112a58f206bc0d72332029ca7940d78372029c02180e7047a282c0ed963d01a21b2405494df2a8e1c2a053c04301ce08f40538387015a1f7491d86310e5e164432c959324ba035406b8859148607541b9472f814e111c3f04291811208e2053c0430522164432c86570ca2035411e9487112e010caf695f126aa1cbc9f6963d03b6186436a8539014d0a463bb804301ce08f4148865527da0e04b1e84e515da537a148c0d50cca4d54479428d84163fba144d32105220a241468d0e85230a4454d4895812e1392148c8950522575a44aca5709be2eb2432c7232bea0842430cba30de22f7a04bc0972add1ef63de8a3b021629e2400c58f2b02425a25ac4b508ee2a923ccc6bd1fb1026e04d82108dff02a44ef4653825a14842898b408b8b4ee42e1c7550e8e1b92224c5ad26750f261c1821107170e344fe42758eb206d426a424d9206090686581431e0908ce37f832c82ab29645df8ad315322ee2021cac1008601d2036c3c90d29010e0218ac100da039c11e95f126aa57b4a6f8237046615bc1c18317251a09340aa8a0b0fa2076c1ad85390f310556a9d8043958201b407393552b8253fc021938d0b860554008802d007a0e2c2e2858900da2b040a993ed1462186444a81ff10ca2cbc4008a59177e13841da41558b862b040a9941700e62cbc026806b11bd010e0368ac102a6039c9aa95c129fe4fb40ed94f9146217142d08043002200b401e838b02aa4ab48eb8b2f126d0556560806d01ce4d54ae08043007653fcaf8865300da53fc9f68eb30efe0e0411e86190dae029e45f824104e9010e0368ac102a6039c9aa95c129fe4fb475982ef03b60e048ed94f9146217142d095ed2be2017ca0b807313de2cbc02185350892035c5b48bb714b205545df83fb06fe029c29981cd07161624706886110ca1e1440083cb097604ac27787b508e2493a58ccd190dc12c362908b1895db179c5864ad9958604045a24ac981e222fa382c70529dd20d63ab870684832bb44b882411fed196e2cb865b0d511e6656c879902022b2441a4b2f8b8a211410682411fbd15ee2bd856d0c3d2b06560806d146926fe4df82f513311c4e00d8712961b0c6411a4b018cde48421f6c3ed22a52b06aaf8ac08373069c0dc80d090731dec41c4aef8a3635d23e8c7d114c52b9e07c81fe95b32d9413d8b84958301b4a7f4aa98e9a0c541764997984a119a036c06d132e2aa493780749553265c03694f3155201d2521c77114861c8c27c4aa9a4e61c340ed8639236248724cbc99715522b0431886110fcd2aa603694f324de09224cbc06d04be24a41c380e7065e2b04318885724de49840d681a50162014c1248af10efe4ab43f393b5084e17b419482110dda2aa44e28bc3177e07449ec899713be2b4a560d4f729c52aa62e282191d82090476e4a438c62097c49483870bfe1dc4305872314731ae41084a2d8e9a0c54174484f81ce08f442487750e460e1c136915500a62922424d61f2c96596221ac053040901b621a80e7047a213c424843501ce08f4036835b00ea4d54056823926de214e2b7921c847f006c11f406d847a039c21a884900da097c494838700ea57c49aa80ad03b6035c213877b2c7a214c177949d28ea09c429a81bd046218e4093813b1cde0934a608a2c849b21141269676945b29645698bbf13b62ee24e5c40f1075269681c900f05863dfa427c77b199620e48d884cb0622075c3908374909310d48cc806d0ef64934a7144cb8ef646c4182884f0be910d6a79806d1472198a199cba729862efa149c30721910a2e3b785f4835300fc8a4406d81ce01b439587230e5208f420485df04be24a41c386110c2e0a2c1ae930d0036)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e4a42cc76f10b134362b4861e97d7010c5f5949516a934269e290309a072df42114cf5939209c2672d1f1140d2bdeb04827d15ed2bceb04828115e5338e87d849721ed194e3298bf899932ed45868bb0998b4e74027939b015a09ba65fd41722b932c60fc8580995f00549114ca9888201d2193c471064d329e4f58b4c99431b143ab86b6991b16841d748fb860a568a329c53d0ca517c615f8f8082271ddc089433d89be17c20c0c33d030100664928018859b1a441664491892223ea564c1b51591115e01b8456990f4e4474c4c7580864c9a638c5671cf92fc60219176931b24944c6429d80860a72333cbf11c2d071e342866680e3071c8df401f80e2007a43cc77510f131a622191968693062c1a4440984a210224a9c13312a5062e0c5800e89fb07c427e49878b6e08421bec1c106f900ce01989868e170e043854343839635e2166c3430599115e02184568de70e1437947c987421f222a1c33d0a8519a62ec866898ab45ec0fc947a8f33121c3cc46bd98aa1af4b3e4c55a1e643d424b8fb6989b107405d4799891a1e6246bc8d704fe0a5462a4c478dbe0baa518d4d314613106160901c85fb0bf454e8c8906022ec217ecc4105fe0bf45304c41950e0c0c5c1493786062a121cdc39b272a33f2172c93703d60b920f2c25d03ca0dc261fc257187208ea61dd3550475289e23f8a2721e130e612b831104b930de0fc915a985357c4129831f0cfd309e22a8b7898431a1ca81918c983f553c6844c178cde134a608c3610475303e75886e4980f03d40de4c0389d225f43c184d697ff3bfc105909e94bb25645df89e3174d25864b08a5c97eb4f3c969918097e308240034a8f86060bdc5474be3946e2b2c17f8ad095432b4c5e1834f174d29c63bb86e292d725ac5504a4794e2299243fccf92bf221fa0e2c1c5148d21fe69f8703148d1bc669f8d2919f2337c9818c970de21a4443f4bd59a7e2aac6948cf92ad62ca25e5cbdf14c22f345d8956b15b52eae5d58b28948f1d9c5234add9a7e2ca467c8add179521fe3b392a910fd2f2e59492b519bd2f2669f8b29192e4c3c6944bada6aa562a5d5cd3f1556330c64b933319bd2e5e4be84d28f8b1dc43e286610c563ac43804b679f3a0b0c84e4aa3811208ea50ad22b142a48d443e418baaf6062a223c39b2c0111062238440861b0c3412b47cf8a7a26fa3c1c0f30e91110606a844103162d9c3c187ce953313645518d1b15322c825b3c6ab031511063bb818b0c2a11025b2c05b0b5a53941e84b53932208425a1c0cf019a06f2598cb53149a2d8c5a68b5916b62d9c5af4835983a20d454d46bb8d760842570cd9b09c929d63bb87c48c430d0c3104a43ab320aba4adcb31180923fe5378c0d297630c20c5c04303162d52473cee104163f8a451c6311ab5216668c8b190e3e0842333c3150561130e07c8202851b0a3477543c984323ba20c5c4470eee062c1e484c3029f010c0a786648987196406a87770d6a0e143ab86510cb2171c2e493552bda32ac34785d3261a534c93782032b3d0f262238666835f058c0d7438d86ee228c1b7435389b24c8459a418b888e0d4c3bb804310b2199c2e485c703160e0496d89e50d921b7c36a891517fa130c06e814f29e221ec1e485d32be20dd44f58b4328e5062e0c5838c8ccf1ddc33388c38086053a1c6c04318390d4e22384d9271a1ddc0c58043071a17242e3840d166a30740ed948b06a6130e48a88fe871b13649c687770086506c33386e10c5618b44ad86b70819062e223804303161dc40a793788317111c0c5804316920e241c6938d09861364521438d90b248ec0c5804316920e2446188e70316010c5a48389081a0e3459d836f204921663bb81eb1cea49bc31887e12b26495c89c868f10b1239e1c48306918709f46138ae12a2a2fc20c5c44711860cbc0ea9247035a02ac0c580d491874abc1c488c311cd0e3602184d90eee2cd435986e5280e0e342c9869d0b8e2fd2473c38900862d245a08a752986109c473924706de448a53aca751822312c61d8c05039604a43b381051af1239e92380ab11ce482c06a4b4986060bdc53548c391862d0e22381d29683010c206cc2b081a30c241acae5068e2ff20d7c1af0bae058441a4b3b986a0d3c5724b398cfa0bb2469c8d30be9086e812904904363b8a59aca6f253e30c2598cbfb18125454571493392660dda107c0071c2e083c6c54b2f8cfa2642266c4cd095d2b065a98a4d05f22d3a419c1f1040213f600384fc87af53f42d6883307ad2a6e60e94c3186129e698594fd1c45290e61a8a6f183a2b94ab58c2a9477239c1b7465f8e861d3c32f48a18a1a1c0e38188a1165a145469d4a35ac8213a42508c6c92b32f0c5df852115a509167a28245200d01be23f806e88d74da456a4093806e024c4ac432788d611da0b2c32b02ca22fc1934a31870a25fc01581bd01ea0bb2505c7130379062e905818a93fb2b4c52c8bc316f20ce45df462997862da45c68bb716f22e745df8bbb0eca18a488249bf94b22f0c5c68b79177e2ee44b7c129288525ae5da82fb197d1bfe2f786fe92c729845d882f9172925865d582f9172124e65eb8a6509be2f7a481c53512d5222e28f851d15bd2196346933b0b010ebe2c49439075d213e31895e28d1f34640894671870606f2288c5111685044608886e285e3) (ReplayFast.packedGroup 6 0x229c442877b060a0e5c1978927059e01ac41187d90b7a1b5436489b513d60fcc46590150e0a17b4afa8a5309ca1d445e486ed08ee14fc0e647d9a4ba076c3bd8397124e0e043d6948726b62fac75e82570bba186c58c87af8f821aa2167d1f715dd052603a87bf2bda57c4463803d290e0e040ed87ad26b64d5429c8ca908e205244838883114e1dec18286d709d25034411889e829301d43df95ed2be2231c01e83810f5a521c0ed935b26aa14e41778ca900be155c45388852546292c08081c102a61dec1828899072e12e4197868b198205243d787d9059d294e1c08ebd118635624a0c89f1281249e7d9835927ad232ea6f8257049d1f06ab6866c8bc317843e0489fa03e3e147c1864b1919208e1c088bf055e0acc6a988c28f53061c3d447bf825a32a402f83070d6a249c03a95ed26aa57c4a4387ad1182294c0a9864d09b24c843df81bb0daa007c25c464d817a227c6328ced114e2214a33901514961ecc326876d17b91efe63280bd113e1c0418393210bc21d3c1778ced114e2214a33901514960d1c6138bc50376232c3df88232a21309e47095e4924f0c1c35a812d1952249c03a95ed26aa57c44da94870f5a294c0a98c27103e4d2c46195f502e6350a613c6df060e054c990801f00ea0fc49aa86d50db633b44428b3909720a5c80a81bb297e3e325c2c4bf1549296e11e8a5a924f0c1c35a812d1952054c03a95f1290e2e141fc803d00e622d4a69825718724cc449393d6970b0c1c03a88c102a632a402f8b850dae4c84af28c9d1a6633b44538885251e0a5c5258d3d0eda1eca5c2c3070d6a01d465488cf26aa1eb4a4395f114a604b4460805f170a327436e84d9008633b4453888516720a5c80a8c2714961ecc3b68c5b24d6312264ec15318cb4d2caf24c278dba13641c28ced114e221459c8a4b052e57743d983510eda1d9c461926b1af52e1618386b500ea32a446793550f5a521caf88a531182054c38093212bca207c69993b9114e0b5c4f545f9811a17e45bfc8c324e61a9a5bdc6fb0d512cf68b782ec967322f4a3385f495df0144a31940d0ea231b256ccc8119fa2a5c19c8b1494a70e145294561892e15822f2c5e10bca0d42531cb870c422b2a483c0750dbe58f2096c12d00ea57b4af888c7007a0ffa096cca902a604b403a801f0802194e2c88293abea172c2d78d76825b24dc09641d3a98e2932096c4031952233c021829309b20ffc01e8599077e50d4039941700ea074c0258907112e521c9738509025a526432948b5918608fc35346538ca620d2096c043114e33b453189cf116a04b2531d4ad0ca718744fe412d94960d1c14b953f025a18744618356825b292c1a38a63025a194c5774a5fabe2297c03a4a6394960d1c5fc8ad91af62b0c3b3935c92af0b0480c47c996fe2e0c528895716ed17c612f804305ae07e47c28f83203e17c42c085a11b5a09443358f870f923dea52fd20b0bde102a49bcc2708aa24dc6404a539cee343c1764941993a328c2148ca48a5719dca64852a85270a4c20149398ede32a446788c30d4e08fc93993b9111a47b42f38b8f060e07e4758429380ea0ffc01e9487112e359c654807507fe428c00f8599119e1eb46ab95e5015a564c9dc8cf51a320a4a48cc8cf11861a9c93995930b8a14a2447c04f2bfe22362fa8a488f774a3c38dc22506e10a4e3808b39052517164a089c910b10a0e92183070b8907361418ab70502073463542839272246453187630e36223444787b10fbe1eec5298283172a2b6c9998ba294a7297c52a952514a50a0e26f828315ad298e5ee8b3d14c524665658b7b170a24645c141cd89be07343278c64967b137c6668d73167a4ccc6744d77a77257926b8cd09184e40c2699c8df01c60a5c6994d0f8076343ca294d6d81de102a6b3c1db1abb14d40394d5986ae474a6abd16507fd354e95b956c9a931dec35a88fa9a8730fc1764d3b98720ad269cc5e70bc61e4269ac85329f932c69d0879099431b446504865a4ea219245dc5e71175302e7dd9447092a44525eac06b16692cee59d8c1c979f1dbc3984a93834a109213ac2750d7528e61c28a3885ef0c0c17b8a9296db2db4a8884e12bb2512221fc43f26952bde7b881771f9d2bce57b8af3052e58225e5d0e708fa43a25c9d21108ed291e523896a8a0b08445a191e30a0a1012429c229196101b606680cf168601b40a3885329392b0692591ff0e6d29b65368ac0969319145e049b58ade159c2e541bb837626d255ed63d00e929b65a48c0b05f629b2465ca4b19da232c28f8bd491972fe45e5829717262f3a0ddc471037606dc14b84dd89ba2af456144dd89ba440a081c1030a46232a697c21127723fc2596c51f0a3a2cb24dacab7136a349e14b81b698af315c5b64d15abe238ccaf24d13a6ae08fcaf24cbb9a562ee414b8cf282c305845514ba9888a2cd25c7c74d0e861b82557ccc7155e34fa58ec45b0b012bde57b8b1c918f27bc4634b7187ea141a52dcfb329bd026e1c3804f065207e4aff809a94af11ec8854a4faa2224ec96a8a57149e0a1453142f994b62e3c17c8ba8955f52ec5574a579762295c49d92d4866f2dc45df8b9d177a2f0c19b8ba696e33f9c4228dad1b192a3e1428b7092c325845478cbb05f62a92687c1d50a71292e5258b28972734545a28ac32ad635ea0a8c1512976)) (q (ReplayFast.packedGroup 6 0xec44ad407d88e2002c03a80cf019a02f465482ef00fa1b5c36586dd09d21b7caf693552be2024c1c08619072e240c490956111960c5c21e845f17d658541ac8035096e1404460862888bf186436e86d70a064ee4a4e8229081218e4b0a80352956160422f84b69197294c8ea92151f2d22ee5ba8a631705024e65495e50126002c03a807d0dae1b7436f830709b20bbc38693b91186089445d861d1b4122ee21e935508e202f43dd825d07ee064446089fc8f7709441b8901516721012049cca92bca0c1c1c2807500160b745a1807d0dae1b749aa843d019a0884049861d013710148c88b388127002c03a80cd00fa4d54183838505ba2d0c11082d719521b5c36e84e92bda024c04d422191860d4445d91548137033c066825d04a612dc30d809a812710f4238838d04be02f4021831d1f0625c4049822106e208947fb900c812702f40b8901516721eec0408092863b320464c829716f104369f9831d04a501f6086807c8a0b2a2c51e87eb150101f603a88cb0c32002c21e877b2be257b4067839707020bbc066807d1206248425c86c50d4a1a74351831719ea12c4051850108e202f405192790c52141442280371fcd141646d8628862f331490e85b308120c5c282407d80164d54af6843d019e1dec1cb8619070211c405e8153084e32a435996412402550c43b883b0d1601f4b16802d1942034cb0f8cc506b223d244bc897146d23d63818bab11b62f0c5bc8ad327122ef246dc0431fd221149e58fe6919732a41838153021a01d446795e5070a2384939857d097234e435b48c7a7722faa460c0431fce21147f48dad25e522b61b28190913f010c5fe487790ee01aa44bca5114aa1edc532488d86025a82442c0432c3521562cb87570e3e187a416c5650d51137626e8ab6859b2f345ca8adb17460b345ef45f78c8a3e422afd059008651241cf96771fce0ecc3fd87fd0f0e21ac2fb855f0b7e3e42411c9fb1336137c4fc47c999662a2426f8cac8afb07e42be471b84ae1c6c12e47c1918608423ddcf8720da0b0c80b464b801610f465489b52be2102c06680cf007601cc026853b264657b4325853502c6061c1f9911f080a57d411f93f31902010c46d47b3830e33c23d6d3a30f9113062608aa48edb324464b8c99150a3b5457f46718016033c183877b072e1db43388359175919c63388b548edb1b1441d83070ef60e041778cb11a5e0c6c12b94df0c5219c659a94d88c9b325c54284df192517e639086a88bcb0e1409c94e522f62d0ca158c21063a20b471145dd88ae2d0a29fc00b019e32a4368830707020e5c83b80d30f82140e662870c8983328c63c951b1949115e281878287b730845a143cb85fe33220a5c0cf019a0e1435a8a3102962d0a1d8c04317f629a41818b4c82973f1415a831d04b1052693c918c825b563c33e80f581ea03c433882b080fb480420285e107e500d61c0838f06b200d2005c075290e225c005803d1ace01d43d69487112e0ec4005803d2146007c0a4812d1952017c467807d09b24eb452f95f100e6505c8a089ef116a5264973825704ba052c9dc8da10f75052e57987d92a22576c0a588f48763002c1fc812c82e723f414c839e801701d41e5800b24ba05cc48380bd02a6052482780431e7e417483990711fd600dc24383b10ff2200c3c287a3143a000c8378171115a35b47c443cb801604b40a4904f24ba02f402190751e7e41cc2c480370766200c3d1800327b605f4801892720810b3e6f48cba8297052c29f400b926e002a072c76f0dc5002e2038149205a04b42ee800b0b2232a44678d19060e01d43d683850b224d54af895f50bca172c272962d0b5e2cf203ec153029232a4af28075015a1eb4973806b059d002e0a98043029204b41ed902d060e0e1422b86dd0dae01d405e904f20ea38bc79f890b20ba36b401b85a107661fe440187fb0f0a1e8c3c3809500064f6c9db85bf001601f403d817120065264324864110aa0f2c4608a3f111e039494186ed09824a9a22bc14902a640b41838ca9264201d41f882cf9a6641c20a4c2cf007a01d444b948708ae01d4a438897059e00f46b380750f5a521c44b82cf007a428c00f8149025a32a402f83f90bf21db426c8a5f282e273c326476d859e00f4851801f029232a48648d1488af07746ae42cf825a32a402f82cf09b2115c483807526aa26d444b94870f5a297c0a98c6507e64054a0188a7110a33b4525864d0f660a5c3b68d3c8f531cacb34464b8702102c0eb87a923f5115e32582cf09b205240968ca900be01d444b94870f5a054c22b950b26b64d2c40f81d52a222bccaf18dcb0d4e273c47a95db0fb224ec29f87b317160ce23ecc61d04ae09741b093d68a7f24ec3d98bb488af01d422b8ca9280614fa3dfcfbb1816338a22bc0750f5a521c44b814914be40d479a90271156115a329c04f02e625b444642cf859e192e0a48abc8bcb1644afa960d103d14fe67688a705fe2212167c075080e054c3d6814919520fc403586531a6635c20e6c2570bd22c4a0a4c12d19521efc1c080752bda4d54af894870f5a49740ed88c70a724d6c01e8149039a241c3bd830511821b5c2f288a707e6405452581531046407c5f589410c963af49878d40839b052403a87bf2bda57c4463803d07021eb4a4381db26b64d5429c925d05de04b4654805f0aae) (q (ReplayFast.packedGroup 6 0x884a0b8457005a18d44b683f70c3632ec3df831d1f063e146d683b30b421fec3c385bf23f20a5c04b85f081372ddca618b828127002c03a80cd1952026c04980f324861b342d286d50b2657b44f281d281e7024c04d806d001601d40678ca9020658f43bd839703760ec40798f8d29b206dc1668ebd06b2095c9558c3a859b010c5a68b59020a1f420dbd3b911865854a74839e81e701d4036809b0126040cb1e83b10ef6002c0678397037632a407982cd168206dc18b961505cd0ec6005843d0a7d0b9e4228fe7006e117a166c06d013601d4081800b02a61dec0798b411d7a4aac067839706b220240358c8b009a4a4403940f380da026c04981030ef6002c03a80cf072e06ec02184271952140c079821d01a6093c0db8ebd2c2a4adc4228fe7006e117c1d841bb83e248742d9895505cd03ce6548103001601d4067877b072e026c049850301a60874492963d05de0e0403680cd02a6109c404806b0cf603cc02682e7277233d40dd88c30d42585495b8227005600b41d8845f0f9e0b3222fcfe72cee157c24785f687633da4191c45f1a510b9e90e84f90aca17e20ddcca900be4ee446196150ed9040e049809b00da002c03a8153084e32a402f830723da43240818f8d1a1206ec3d682e72772315c08295da85cf487427c85650ae25a220ddc3070d662024b4a8c8b206253a44e34103860e43240a98ca903761acc40496950cf61aa42b2921d139e4ee45b64093813601b403a8ca90c321ad44678093136a1b342d286d50b2657c48058ed12ade28e417386fb2855024e65480750c3201b40a993210376026c7c6809318ae1a9c9d8810b020a2bccaed8d0929b21b440f895e3251a2554464882c812701d4036809b02a632a430c932103763e3404988cf001603340818105064612741d886a119ea27244299154893b19ecb4643b1820a376ca748aac8647054c9908619070a010c6548939166248e453b410380ea01b465486191975024e6548092813701b40058075019e054c2138ca900be026c19189b5248616949aa95f105660ec455e877b05de0e5c24e89eb098211dc908806b02062facb0a835904763e3435e87bd092a42a2081c1270016033c1cb8abd05de109c02f8503112a08744618ebd2c2a0d6425a8b05196a2a1c0818c7c896b14144ed952f161112761d8800b00ea033c65483230702169403680cd093a24f423b84bf09691276005832300da01d41d88043081a3af47b480cf0ef60e5c1ac9615065e32a455e86c905de026c2d293552bda490c4da8153084e12ecaa1802d093a2c4c2f685912bea09d43768bc927b229042708b22893b01b47b495f1056657b40058075019a054c2138ca900be140c67a821d0b061db47c18f8507661fe43ff8785107a465424e8691091e3e7a24ec4e308bf2c8c3f58cd88763026c654832300ea0a0caf24323813601b40058075019e03342138ca900be1b9c5c7870105de0c1c1c0877b0dc20e5c27c86af0d664ee449e8477062e13044f58ac9129a2d0a18bc1b709ba0a045528c6b09be319a106d01f041a3f8204dc06d00ea054c65486192642026c2d295f1242211dc65d409b995201d4036861902a64c843738701062e06ec4f5809a862f0b5c19393b918ad026e65480750127186418e407d980a3004604953114d101b60058075088a002c03a80cd195201f4b1e88cf012601b4352869d0136490c0e9ccf52bc9054612b8d2f04b9026e03a807d2c7a32a404d95e4814722340a8409b80da024caf886a30d3a1a94654807500fa58f4467800b019e03341c3850319ea272490e856f013613a43af890306461c1c80a893706e240944558afa813732a403a807d2c7a233c03686a50d3a272404995f126aa1a8c0a9809b03a64a5412e8371202a21dc05141d3808629b481a94a5206d026e654807d00ea58f4049806d119e1a9434e89c90a060e1c351891904a24a540c889370135029644b8a6081370e6c812406d80ea01f4b1e8ca92bca024c0369243001601f4af880752c7a033c0668ca9070e140c14193b909d21b643a788c32bea55bc481822504ba15a4938809a80db01f465480752c7a5794049800b00fa57c437384e912421364a5c893f26aa01d4b1e80cf019a32a41c385032772240c447921d0ede15bc2b882b300da4a5418b809b86e2058c98f406d8086002c0368a6d0472449488f895a812732a403a807d2c7a233c00580cf019a0e1434980930d4a1a7404d86cd1da2172cab7855b19ea1754a1580a50d4d026e04980751952002c03e963d019a026caf240a5862a30a204dc153093a1a7435283851952233c0218cf5139207e48aa86b710a6179c59a875f206234240e98b4c812701d4654800b00fa4d54b1e84b909d2029436c89b501261a9c35f8c3f07ee22bc25b4093814a01d4654800b00fa033c06686930126156c9dc88c32bea55bc2b48d3a812732a4005807500fa02944da80cd019e4d5425c86d9087a0e14b1e80431da21644329896d22aa024c94a825d01361eea049c4d90472404c37d83230de6447c0c78092814b32a403a807d2c7a52e46bb8075195201f4b1e95e500fa52e435a8ca9001601d406680cf0d264d5425c84e9271e136465f963d0086455405292952b4e32fc06782e903564a8c1b88317a23e0c72052c3170de6029218bc2e903564a8c1bb911f0127) (ReplayFast.packedGroup 6 0x51c45de42cd94b20bd45c642838506171c22786af06910afe18082f3151909f692885c30086473c3bd85f504fa0a7614e830105e629aa14eca4d05ea2d3a141c9b50b22187c2e585ab06ad08fe056953c8443088411f81e58086079213eca69169a0bec5fb423fa63624da11acc77150a0bec5bc42218442010c5fe84410dce26d49288bcf14e6169488f9031166a10344a982b31afa0d4ca72916d16ca315421e8595080d08861fe8936841b012c15a41e5a62a3b820e9c1e70a3a1442081c6b5020503fe88e80ff0916242207fd11d0af203fa067c6d10cda033a0e6c7990d79040e4e48102837715dc686415382f63cb20a8ccfd19f2144c67b4029965234dc0148d3e82974e546278c9a821341bc2409078820715f426d40cf8e0e1e42066c7e52525028e46f89fc80bf010c02f407d88821a9c46193b880e733bca7e406d856a55b433f405f925223a41408922809b576c1108a7f04fa2a7a025c0f1180d00f6869915b1375002e0258381007a002c03a95ed26aa57c406785390f66102a025c03d0076054c0058ca9119e012c00f83fb26ae01d49aa95f1009222d4067812104ba12b40c3939f0a71012e65488cf007a00ec07e800b084e017c03a80cd019e012c2d293552be2505c039840b0242013445a94890a76513c036916b00fa136425596170c960e1c33393b1046a293a03ec03d0076002c025941700e6013465488cf00ea033406793550b4a57c4205853b289e01b48b581212bca0a0c3528cf480db0c1c3648a308097002c03a8445007a00ec025800b00ea033c066803d007632a4af8941700e6102c026853b00fa45ac03684ab273e52e45a1823f030e4d1c9d8406d807a00eca0b8075195201b4af2407d807a00ec039804d001601d406680cf2be2102c29d8171195222d4a0b9355017a233c0218427060e0e1435a8b431462061c0b1945104ba17b430e833680db23849dc404babe2048201ec1530016109c654805f00da007c01e83fb26ae505c03a93552be2013402580bd019e028c1c083890a6a052c177807d077e111421e83f50b0615a42cd877b0c320e5cab0810309b21b2c27794a908da540c22b84f1202a4644a66957904ae097c10e8109053a1f4c3ea914710ce05447c2901f0b424fe42e0864516ce42aa0a8c1d3098104260218fe9041a59dc42280810ba20f942608815100a1e8c4348003012a2fc40848f90820701ac081414b80ea58f4051407d801601d4222800b00da01d4067935701460e0429a804b009a57c49aa803d282e0fec0a9801f084e32a402f877b113218641cb956102964eb424d86cb119601f41b28151006a1d3c5b8407d89b255841778043118601f41a8820d203e1bb418d8b5b169e2d845a886410c921d020a5c0a3001601b403a80cf0ef60e5c9ab83810a6a1864ab0804d02a62264177804b26aa57b401e941707f6007c02181030b361a7467a843d0ce1040e30c80430e024ee40818ebd06b20734212862929b208343264103966a536465340a3801601d42228ca9001601b49ab88b52be201d41fd8153003e040c9d680a3077e13bc72883f50ad252a40a5846d13ce24fc80a850d0ede0792051c06d02064eb426c800b07f601d46549357009a00f4a0b8153003e109c02f81bb139e13a48b594b9127e1eb49dc96392a22576c49d80a2837701b4081849b08e24eb426c800b07f601d46549357116a097419780cf017a012c9aa95ed007a505c0a9801f084e0bbc18386cb029628c43358685055658e41b883f502e20ccc0218fe92cee211404085d100061e6c3cf87a3100a217c43883e517e243fc9ea908c820701b40a9801f02060efc2b4859b0dce052e654800b26ae22d402695f126aa57b403a803d282e0fec0a58306820701b46548153003e040c8648d128207002c03683fb00ea32a49ab88b5019e012c02695f126aa57b401e9417060e1ad40a58a310d3a1a1c259406d801601d4222806c81e7285443e8497144d025e3bc8e0481270c1c3bc86b50dc101b6036807502a6002c2138ca90126136427795f1012e241c36f86d30b4a03cc159810318ae54449d881bb138e2234aed8221852e29ea0ddc2bf1bd2530c2369015036f2a0c7bf41039952002c04980970b4a57c40a9807500da13bc48386df01e6490c36c86d3070e4ee446195f5020624dc1674103899211b45a1901523220792079c0f322f5025e04980751952025c36b963d2bca01b4049800b00ea025c36b963d09de57c42f286cf26aa57b42818103045206dc4e793b90c72259449b89be836f13e40dd81b70e3e09720dbc1f1243a16cc0dd89551bb60972081c503070e1b3c461866d27721d7c90e85e70aca2dec11c4097812e002c03a80cf00da1dec1cb963d05de1864af88ca902064e6c5f58ebd2c2a0d641578221041a26fa081c097001601d4067806d01261dec1cb963d05de18641c095f126aa394427780cd084e32a4281821d02063af4b0a92b7055e06dc1668f83137e083490e85b32b7e13242ee42cd85de088602f876c83a72dcc5c18a51025212d20dbc3231a59040e461870a812f32a404b95e481e70e1409c83db1c45025e03680930016394426c84271952017c04b83070dc61d843b78cbb063a24dc4a28aae812f0e1c036809300164d54af68e5109de01d406780cd02a632a409c8e23168630848bd930b0dba)))) (q (q (ReplayFast.packedGroup 6 0x2a549828abe856f41e41658f8880c7179c18f8063056d15e65df8b9d17861fac569453b80364c32291c52315b514465508a5c898f030cb1f4345868a03240658ec4893b0214420429d81da19fa104c6b329c1037e1e983d929c100f606f8615007907d60fa8b3a83cb2c5c682851b1a15053e4d88a230a3628a201ec03d02673064141403d807a037c1cc85910ca21df4220800f0c2a180434787891375037e01e8443080d02ee2638750807b00f430a80bb02661ddc220800f14ea4e2c33080df0dc618ac35b814f03ca32e20a7c1330eee11040078a7527161b8c330862b0d6e037c0a781e5a9ca13ba0a7c1330eee11040078f0714ea4e2c37186610c561adc0a789be817700f430a8777007a4cac76d835906ce352409980430a2211040078a752716198c33086e3084e18ac35b80bb0412079201ec13300861444220829d007a06cc8b58a6d1e0e2d5214ec777088235248d781a503ae456c14e849c8413085410482171ded127676d832f008611047838b4f16be29344dc8ac7025214b43d281010672030424e8b6283cb18fc05284bd03ca0bd45c88b890a862e6205dc777235e075c09993650cc2053c28889fc8097007405d804a897b2e545c182f514c10dce23892111bd10d4e390875e829f1104007862b0c5a259209bc31f097904ce3bb8441026645ac35a88fb0366456c2604133888215e42208137029e0d4c328861502660dcc4dd4353829e11041a9863109810d4e0a78cb9026e0cbc3bb85110cca109c4738332829f08840a7429d80860a743d241e5970e2dd45c188ef11e20f94565414f8eee1444220814f0cb207941a98582829f1ddc8d781d70b4217242e385110882003c06f86c7029e195426d853a829f1ddc8d781d70a2219940a78c590a7514de4de89d1139a0ce44d341378eee11040078edb026e19442d188570bbe14dc65545a3888218544dd41379db632e42d085c90b8e1ddc2888441001e037c36385a3084e195408984db0eb6239c2d5915b035a069409b818f088d16ae88f95348b473b6c22087e1098116862e387770882003c36980df034e194433686028af30e1c1c084c0826f3d4477f8bff018615e202ec13700b9029e27480a7263d160e30985ed08823b6c995835911ce27344d389d10c42270229bc61508823b6c2c193f10a6e06b40b4915b2689160e42b89ba8af3270ca6189cc80bb02dc02e455f936e28344d6453f923e3e8c48e8fa88a77239c4fe4539913a289229ac1a51bea0632289c6fb06d911ce29084728a23144426c86150265144626c80df81be4e2ca0345038ab632e227cd0c32289130646b84f881bf426c06f40c5889216040628c1688cf19bc233445f8c623392078cef1057a3b7a06fc441001e069c53a80df01e109865c18b8715961fac5ba40f184c21ddc07892510b86140a078c2610b92110400780f1132219f42ad822081e31b042608e3b0b9211040078a750eee117c125811310ae06c4288855b22d603c46f2451184420982281c5f50441130613083b111be539411042618882003c53a81a704c2037e06f86550a06130206fc5c90882003c53a87770fc2037c3329205026a2cbc37244c18eee110400792510dca17d474484c10401140e32a81f1000e1724220800f14ea1ddc36087ab0cda092c08984db063a32ac1669261034a06cc9da8d25285605749ff4261a0621ddc1d888df0d661b94a728b790b9211040078a75034e140c32a8431022632ac1588c71171a2da45ce82a11cb2426422f82612159140e220800f14ea1ddc332831b0c5606c227ccf991389137610a8ee68993045c50344c184520c72256c01b187d043e0878b8488db16549d543f1ac32190a0d3c3f10982110400784ad0882003c09984c12bea19641cc8551034a069c236915513750c5e00e8316898313041f8c13307320fc422290d287e304cc1cc83f121a51306099844302661df40a742f792d60bdc52344bf938a2e9c14d8bc0897b179c383432380b60c8a25ac04b056512b63008910893b0d745a8449b895a1012245c8b9177d12060f6845e88db177c3bb85c90b8e3a2422f86e4827b1da409e445f8f26092a22bd2512c71113eb2783b0881708442ea863c87cb189c03843db9dd2085481843b18fee239a1a9d1ef1e010cde35c82ea864753941e8946b0b6a0baa139c63b017209ca18ec5af25c10c6e52c8bbf09c22ee218bc01b02de03e217dc5951da10bce2d19308859f03e494542cda51600746f242bfa26e4284035424b8d9a1b0426d866d201508d60c380f8844308d415f82cc843711044fa420fa2da44dc26784d10b6e4282099c2210d160b3c0218b5518622ff409991ed0fae2cd420686b30d461ba461a877b183a306ca0c821b05e630ba099c22100862d541078c31122a0b3c2c981330882171c98a8f031e0a103434e86a3132230d425e8513104a30ba099c2210b26010c5aa820f14de0b3cab785a50b9640c459a824b0b5a1b0436685930892202409984a5274a1aa43a89287023d0b3e141804317fa0c04537428380862d5213ec43d103d088613e90310dce4ff42e1925104420a0c13e92512c720b3c02193151e163c14a758f0885e751c41bb42cf888209f41678043166a1acc372877b294630ca173c5952c190b3e5aa844124a258e446f8a59177e2f0c5e084e10be62ee4867851312b2) (ReplayFast.packedGroup 6 0x16d64d78a1b133e0ce44fa45378a6e26622d5c17902fa3ec22bec88b08d5118e4c684630a71157e7e0848d11f914e6472826a89ef411c76782190c31132610c8eea897f2374269448d9ed6030c78b4489853209fc63944318d222f0a1e7d1bd04e100a6014955902950d4610c8ee4865b0f3c3ae855e86270a6c59b414b897e0c4c50c82971409033e2b891c3110100a6af2802903da09440678351065a0354213821d0bda0bbc112861d07362b740a5802905de07b412880cf06a20cb430e80d5084e1b8c1328225073652cc0dc85df0c360fdc82387030a1a1d0c2be8b1886a3579401480cf01aa109c128821d05de21d4112835109b218741cd8add208e530c5968cf286a300a411280cf10ea0354213912704a20bbc30e86e3073641140878fdd00d50cb6a59870b2961052e26c94c30be1033e0678a3282132f0414d89c4819f1224067810909d24be42644109819e00a412882250c3a186c244826304ca0e1c08486c7065a108a084c0250dae122420f88a50969033e014861b0912098c2ef81ed019e1324ac185b9163a083a067c02904a2089430e861b0912098c13285df03da04240a586c7087e214c0678024821300a412882250c3a186c244826304ca177c0f6841f0b721604335814b070e17b417786f1004a033c26c83510dae1a1434188250212109ca6181510bf1033e1c3843109ee49fc067848c89ef283c8204431883e1234ac186d10861132620f934b0d8d122698b86c6883f112c1fb8736865b0c1c1a886dd0dae07b42dc91bb1a6a2094335866f0213042419685ab096a14e424480c91e6d0cb625a8648821316d408486a4830f27ec644829b196501de08c84c8805301dc36b8253030e0354a5980770c3a0cb48a0832f084e13642f682ef06e200a41fb9278865b187420f8253065e061c06a842700ee13642f682ef023e0d7c37894c3065a33ca20fc253030e035489394b3037201dc27b80410c3a1b042f7832f084e13642f682ef06e200a4382841f2bc913de129832f030e0354213807709b217b4177849f0c3a1b043858371270a00a60148ad919f100a63818bf90052325a20fc70d00ce12da05bc41f083a02dc85b446581863d2a196ccfd19021c7454b431385320a5467d42dda496016c4c6962104d50ab6100869309fa06261f491e2830f1b3c51940eda0ca27ca03bc0ed030e01dc3798a3280ef061c30e807701da492c43a81891cca322c362844b2a82043c507907083131c042329154830f579412980ed031243340c39265097d061e360825300ee03b40c4861b0c1234640c382ad20ee1b4433c852a855b094c076818900ee492c866870122aa06cc02d8a0f089601ac087907083ef180c0b481f71a0e359414d8a2483ef543c55241699446341414d8d6081db1874360861b0c1234641298077023e01041b880ed20ee47ac15694b302d200ac183831303ee28ca076c701171e187403b811f060e03b416b926502a903b61298371065a06b4a599155146500a651f89e31a7e00a45948d37155621fc27b88d880ef03b403b874100824e8436082dd146652cc89385ef8bde3f0a16ec61d01da499417787610c3a03b4932864a81db01dc02086c101da0b74379d4b322810b7636794fd0d8e0b740d2815d01650b7625c85970d3a2df44bd8d0281db0c1c16b82530c3a1b04379407784a6187436082ef060e1ad416e92650ea2449c17680ed00ee1d8606a84270a211d463a08a328c970bbc325431383560c4c176474191c209b216ed41305ba1bcc385c11700ef046403b46f386e21bccaf242dd860e0b749d0870b0312045c08c818701f220c405986c68e17504c1b88a330de74e8447091550afa06b45c7832c8dc7499428845dd83ce074c2ee89b305362d1211ac1f103fe001c11a46cfa4961b1e25f844b141e49b211ac23502451b060f588f88c97199c28843218c9604844bf80ed05d90b6616c82db0642175c0de46b9810200ca352cee7209e3b6483c457d99420c1c2dc857c8d2753f40ff8d5b00a61092343c52114820cf459246718a42146c6ba8d11053628ba333c9c5178210bc5df46638e06411a310c621042102ce0598fac8ca7014c21146258c4a188c5b5464d993227d414c8b788b6b16d4820464b80264efa310c4fd0c7917c658a8cfd0c423342047c08f12f90b0624682c10b5512362f8848c8c9327dc641829b19490c860de83210419190e59b8b17053626c2320c97f05d918667ea81771ee5180e6858d69053628a225ac603096a1862314c4eb07a50e9e3379216874b0e941d34619a0a2416a301d0912ca641522fcd0df21c9160e78c8f1108fa3c4a244ccd31a160cc467343a5874a1224249858289130e9452b90f485830b04243848920b511ae2358bcc8bef2a945dc8061142117c62f884870912436a2f8d0e30926435a2dfc7450b7d11d60f89137000e13543a28864874f391c1d390f908ea4432246d0e121ca123486c45e582c614222eec9a11a2d145e5a38517167d17061fb918e821341cc0848bca8b7f1d343aa86ba8b5716ac82344b5892611ec841416582ca0ac4ab6875a82cb0cac0b281ad2ada12d204cd3c10132020480045b592ae41e22d5cc412121168e82282c1a1160b0480d45a18e9a1d543ac86ba81eb03d4159427384e644dc39b458388fa43aa15bc2b720810c7e5488abb158a)) (q (ReplayFast.packedGroup 6 0x9a6b06801e83a32ba413441cf839e07420e4c1cf0abe072450444f78a3614845ec415382a613da2afc1cf03a22a722a0cb0d2afd0d461a890568a7306ec6ed445d804611745cb453791860c2c1c3821083a307444ce40b3816622fa136d261086a09b2149c913187909d6050829304e9148e29685310a66352a26ec4dd2059145e2be852317bd1236047806a89130fec242c615005111be7588d190ced118e1008d5b23c6261a216c23b1546021450540c98192123217cca3f12c60be45d984730c9d108610c8ecc869b098c1a6441fac0632f2163d033208e0b1c84842c58b920b120e6c4d9039903fe26c80fe87db249467a43ab86b64b0a104c77904110e0e2ba8a74868b2494638411d8bc60472196c1ef12190c7e0f6874a8627003c220892285bb300caa142d38366264a167c221137d0b2e3bd87c6858b1ddc347423183da08c213cc1ef04f10ade10f860685573154a7241d3a812074c28b42699896311428d8aea84cf4acc43c852882a73b3c10c85ab02a63d9a122c245208d023e0d581b3011d07deaa6955083cb032c0be817b1e49061e7958f77090a3db20b4ceeb1de2124c772415d9b8e063a065cfa1216605e47a840c981960324764414f80c6084208ec2672a7903b64e4915481d703ac076891b1f0103b616382c51f2903ae812903905963dfa050c7450b4101ce3a295aa80cf28cc033802900e60474128861d07f61de41fc8599249624b4944854f077e45141b884eb002a49e423480a113e6079401240a18abe41bc0a7847d01d5019e519802900e6047430e85ed04a20fe4925844b141e05a41dd90730b3203b403384b309b21b7427480a105560c1a050c3bb24960e1c19783710bca028429c826b034a0572050c2ef141e028414f81f105ae09a40df815129860c7c69f93990fe61f7c1698ccf05362802050c0a12986061a033c06708c503b603980ec82d30cbc839816906be0adc832918d0bca07dc075849708fa3efa15bcc9b0c9214740c3416986e249e483985dd0c8619c4301411d80e600a42cc861d023a1de41fd854f09da0efc129819102d20d1447e8f80823b00a430e83f900e60fec0c8825302d2047450784211465047615b811d15fd0abe5948b2509be2902027c04f07550aae16b82ab131907f689b87370d250796156930f03c902de21094fd016d07964d78b2b085a2c82075cfc7220211fc88340939f9e4444242910880e700a42cc803f03ca01cc08b80932bea3b4407540938052079425184a900e60c1c35a8117007e16643808b8f0c12024c075cc871465024ea09800f0d12160451981fb140d01ce014803f0b3201cc36483070236514c0748ed105d901ce01481e5094612a401f800f27421c045c783f901260c1c08d94530092078435a802301d203ac34482ed07f63a7c03981f9189905ae16a850903fa05aa0f2cb330053002c014416987360894196414f82d2180c0a781e50a360c4a156ca1b19fa0a6c6a042938d06133a059c383055d00ae01580b307d90366257818108dd028e92580a2816b560c05a80b907a5028e16e805b0aca3fd2014c0290dbe028c9be80a32ab2187405180290b2203643bc8da52bea3b441b883070bea56ac55440d9814647640a540a38c3a00a414982ad032646aca59842701460d949c340a3a9660e0489381db26b602ac903919901461b7c03540a38dbe0e0417782cf01461b54a78828d021e12e407e80d91a7a0a0463042ad85260e0401486db0d921d5c36f84890c3a226c2d295f509ca0ab444c920103464bdc38342ad85260bbc30e80290dbe1b6c99585911da2107c05195f50b4a14dc2da8251131a0ab206cc5410d0e03622dad5090559156614c87c88a6f00a436d82930c3a4cac2c889c51da226bc50d8a170a420a3220fd4f1083d12260148293001e0e0430e859105de1224128835906ca1b7c3648305023e26fc44d95f50b963b4402094f109ca043c8f184491012550c27f96068913164417786df0db60c149958397137e226c2e581a309124cec087452b84163b9a244c11f02e63e3220fc5590a6d0a4e01485910526052a156c27f053231bc2444181ab4a12e2014c029055a060422291aa830300a418281808563499416b8bf2830300a4156864d2c7647641b3835903be1e046708181083e499415886810a55107e670811f17e61b5c6d241c3a12a08647784181938a2f045e18ad3173a2ee43b181c3030109a69ee875b04d2290a156c0290b6a0d9c1b2838f06b20cbc1c085ed055a46648d594b3084e16e41c89265060a2b9a1c8cbc316de2efa156c0290b6a0d941c8835906ce0944197841f141e492c3339265060a0ab220fc5ed060a16e42f7926524da44dc225841f07ee1a4a2f7ca5917862e34569895926662e722dccc9b192e2bfc97f8c7a8a5755840e3852b27b915662ac8ee88b6b00a41e186090c36187410f80290bda0bbc4a8877b26560e5c0d285ef0b72109c5078667087e16d426c8b190be210bc13f8c628be3267ca2a84df0d6e18cc50945b58b6a10bc6a08aad16560ce464c45b98bde087c2dc84d90be22c622f7ca170bde2efa2f8c68b0be217e4326832516560a6456945f99a820a645e145f1935e286c19289f48b7327f42dc8a170bdf0a6469e45b98b6a16e403085ef0eca52ec96a8c7702022c2a2f7cd412a36331a2dcc2991559) (q (ReplayFast.packedGroup 6 0x57e21c942c810f47540439497224609648aa8234810f057c89d91d502ba1dcca05836b118608d41c3808704221b0c3964235a55e0c2a043d24b22aa021c45e415fa9121dcc0af93a5244e1bd4396415f8ee6502c275962882bb05741b5940b02be18740ae4181927e1cb20aed2dd088a060400e940b0a9a4abc007801502ba063e1b490d2823b404c08e821083034abc96e84450ee606043ac82348303063c461818084e713b4012418f956a502a0c0d1d525ba111400792af1c22502c2a684050c0a06042db818e8333002c9b24181835a0a448aa830a82bf1cd4a1f8404824332ac5c7409f8aca165c2cc860d013e04841ec83ab02be36942258273017218ec25c8181033209c2139c3ab07ee0484306859907b2057c6d2844b0e6e02e41c385970b2215a42b2827b2c6209cca81927b037a56541349227071e0b040e6804306a909ce31d883904e607f49f8415f8242057a1d5c1210c1a1c520aac47124220e9209ec3810232091a090c5970b221b9c09085910b2e002c71b81db013e166409e857d24c904f66d2813d09720552090c60d29e9027e090809f001607542b0409f824207541d5818d0016027c0d343ab801652ca13dc3a504d10486005812102bf183486941218c1a159c0eb827b1b4a112c1fb873701720f8c97c812102be492a090c3ab03ae0e042cc859701464c342048013004606340de84cd02410f8e6d29317089509ee1f1860d0b2249945e08b6904f62d521f1c60d0b2e16441fb8da5089620e40fe43d98b2e164437342d985b203d21e0c5690aca1e9a1bfc1910d022b921aac1910d022b8a196d19b270a4cba167c441001e1cba127c39b15ba278c58f423587021d4c29b4117862a0dd206bc00b034d02ae00580d4813f0f0c09e81db07020d941ad800b0d1e02ac04f81170016076c22083050afa499406b86df29be369412794f0813f002c0ed80d1027a0464220809e8157002c0ed80d1015e02ac0549199027a04642208235013f027c4f74235865a002c01380ef022e29e411a9265240e1a9209ec11903b60d5429e83c3001603448cc80a901560cb41bf80ef027a29e44a9811f06d20b3a1bfc00b03b60344220811b13de0d941b481ed0af504f600581db01a202bc1aa853d01fa0bbc18288df02790d564418bbe845b0d6407b4159801646aa0a6c49f275d04f62208a5917822e345db8bbf025210a41f141198076466400881db0702449ca59935b023204f43bd8305072e047c2be822d029a499436f86c929e20d54a6f920711322ea406a414d845a046408f81db0ef60e5c182813d0076034404e83812966449c9ad80d5084e466400880fd05de17741e083d906aa537c5268b4b16ae2b1c5a7837f0a664a6c0e08129102e20743e187b102b2055c0a68b5d16a213648ce87b92b21177608c811f0076449c44c822d03b60c142be813d01aa466422280bd11be177452d8b548bbb00ec01f849b0d0e1772116c1db0ef60e5c01d83050afa04f408c838101aa109c8cc80131d7a095c5898359045a1b24932955901ed04f60098441007e00a401d9199268a04641c094b303b6449c9ad80fd0ef60c141cb811f0afa0cbc06b86f12c7649941c094b303b6449c9ad80d508820fdc934813c8de300ec932832f088200fc01480d501fa06ec1ba912f088a1c1409ec043027904661c0803b2966076c06a9199007e11048ea81190dba1bc4b0f8669088a130c9328305059d1bc6220803f0dba046401d86f123aa03540ed838105de11143bd8305226615f434794df17fa103437f92650dbe53c237fcb4f149a2d8c4b78b5e8de300ec08c8441007e1b741c081db23321dec899868f29be2fb45ac828118791b7601486848d9f005c01381208817178420546698cd229ca09ecb6116ba2b1ca56813d16bd1b1e3b783410c0a303a360c0eb223e4e1ca2945e39186243a116c5e3045a34ba352c6b31161145e12b840c88d7145c23544f78d4a2b6c5ef8bd308b213da352c6a50a4214545eb845917b51a9656b8adf08b211ca34ac075034d1a4e2c8887a8d2311647a685530e9a545a329c21105b61d6a161c2511186094416189a303da16de1a083568587177c42e8528854b0b0c15241c583ea2b9461a81c51839081e9e88653040d10be61989dd085e30c218fcc3518621d9447f414f863e16dc0a7468fa24e034405686948c9b010c59a406580ca483441745dd8bba1932344d1272966075437f94ae8d0f12a4202468586ca0972341c21105be245a340c6811e522bda340cfaf1eca05e4870467194760dda335c0431846541c62440cd819a565a327c599005119368298fed299e3ba21aacaed06aa0842325c2d701e904de2e9813704211926161855e8c8718cc202412f99822a9c0978a8c8bdf010c2f74633a32222f4396452b8a563faa30cc8b31f2109a60218c2a822309a408845d78112175c2f388b68c0f0f4c1e88011221d180e2208b7e8bf3373c8bd45f1918a20d22f7d54b1879177640091c48a271cb428987348b731be461245b5982a30ac6068c2d0f1a30ba207c40f270515ee2bd8bc68a0300a412b40f787222de2045c0f70115090e3a6874310a9022e0458501048516ae264908c87930f2484345a18b42424c2c590948b43161c2c290968afb0e04a59919915cd1586220951c8abf162c2b042698b2a09a228dc3fb04ad) (ReplayFast.packedGroup 6 0x47fc98680131605027e8f485df03da034c0d2809f0c2e348c3b9843901d6053c0b693190baa178a0b0c5d50d8d053e8f485df03da4accaf586fb0baa1a4a075c09f0c2e36940758089061503ae8f485df03da171204fc529013e5a3a069d2410a52027c2a840898016022407585df047e053c0c991e901a607b406881a303aa0e3430b87230e52058411b817f01aa004c00d8023087a0fec13485b110ca11a41d285ee82c3053c2ef80eb047e064c06881a3071a185c0ea836d0372058413282308373022407585df047e064c0ee414f829e474c2ef80eb047e06e404481dd860e069a0dcc14f0c2e03ac06981f702c24acc37d8bce82c309c40fc85a6829f0064075c08901a6177c128861b00160354a599127087a0fec1fb8489270e053c191932105ca22bc25783a5023e03ac648414f84a2002c06a848907fa52cc9c383fb0c3a022406981610082047c257919b223e053a0b0c3fd29664e1c360814f829e08949d84089a806058430e800b01124664a7a4161801602248d3801907f600a400594b3011202b40c990cd044a0944213816109b2034c2f6839b0372218c0fc95bb033222ec052911f01d6047ca279025058e46a41e541b9801602240568193044a09440b0814f873632e4812408982c2177c0f2814f0a523ecc2cc83ff084e111404482ef29b6177c11b801b2c3e29cc13d81db04061b8a044c14f03ca14a42cc816101a6002c7d983ff088a4acc93c85df046e0224009827b03b64d040fa86c12162411a0a7c25103ca05842ef81ed0bda0d6c1fe800b0156449c0a783e30b7a1644768956f1a32111421e86d9076245ac8ce81b905f207721f1c1e50156109c128835b07fa05840698199127e52e41f185f50ef210a21f1c16103ca09441ad83e307fa32e21f1c19907fa0776550902483732ed45478be0829f07942ef800b224e06e4a59825106b60ff40b080d327ae08ec009849d03ba0f8c0cc8447029d0cde30d8336829f24fc0a743e3801613642f685911da21b041d888ba86b700a41fd80aa83cb18741ad40cb83ca032c7ac81771f4d0d6e06992b310f21a9a0b0c161015a05a600594ae82c3177c0b0938704a24acc1ad86a681a7002c069414f8a1a198a069c3f101a60ff41f185970bbe07b4aac91272b761b343698d190b5e053c0b48337197240c21f8c6d507c7165c1f883e30a510fc630e83f10332034c1fe80d5084e52ccaac9387085324dc2884409815a0fb21f8c48901a90f8e0f685970ede177c38f8d1923d21f021ecc5d90c790f262388b92875f0974608825687572864631827f17810e4e519802907250bce13b80928427084c17943698dbe007a1aac33f09ca069a1a8d3e321190d261b6837507020d5a18fc1b305d210d2189c4f32ccd096631a825885bb1ddc37242d98e9a1d543af42cf8cea158a160ccb3088227ea148c085023908ce9139595046509be7709035204e3a8c7f14269a37212e2117c5d305b1083e10795391595083e08088a8840f1c4c24e405d8ef60c143c7401f8c2a007c220800f0c0232aa00fc05d0ca2195c336866f041e1964b3786150882007c0d382070cb208bc78a805d0cae194400785c70daa13941d4834907f2174c6ce826f04d20c1416780430b462752137cf1529e24fc44dc848b12e909a6b27853b063908be220801f00ba195c3288591001e1804103822f0b7e133c3378caa845f1854326405d8c2a0e1c00381f107020172103c5ad0c2a069c36486590cae1944134822f040e0fe433784bf07e109a62d68348845f194432b8615034e1b54103866f041f0e942578268840f010c2a48b5482d3136446f84490dd1053e0cc85af076104861059576816700ec8a1407d8d6a039200fcf9b003d017603e89ba8057002c18280190702010c31f83130882230c05986590daa139436f85c70bb60ea42ab8121262a3b9c77480e1081a2cd4989820712a60174aae802b0356068c9518375258902ce182801924ca05a43bf83811186174c1e080b3029e00741378a49034a071c9624169860a006446192ad0efe0bbc220804302d22bc41078291262a08ba148c56f0bbe09b2117c427008618fc189822f09b20c7a117c60d1631083e00c8af1060a499489b88c3255a1dfc1c080430c7e0c4c33686d71bb61b143c883c919420fec59a820f267648049d281a30366478c0209155045e0b720b4c30524ca006446192ad0efe010c31f8313088208043d281ff106615942b7859f0022015c1fd898b262a05a436b83c908ea2cd20b4c35117e62e3c7768eeb029a160c1d74019918605a438a90d30032455442481a52361006600585df14e6006493282828033587c2ef8a7302d200640218b550e2a098c1c390d326ca49b4a64829123b2077c20481bc8523010c217416981560066b0f8019001606e4a59804302d20a44160919929ad0b0635381db04f50a46461860324e6076c26141699186231a00cc2830e2a0e1c4618019001606640d383b1104e0cfa00cc1690e2a0e1c86983f72c3e06ec334844b0e6e4c5c05c9137003220e20b4d0d30732369436b83fb21a63694021800b262a13b40b48c2a84f7177ca9942598dee17aa0c7c18f119108d64e49588831f4b94b0b415d9b36584a043d2af010e064496e844506d6063a043d2dd02ba0fdc96e844502ba021c3b992dd02be46b4629836323fd))))) (q (q (q (ReplayFast.packedGroup 6 0xbb411b90b70b6d08de37b872125a1053e2ae85850c31027e3b9809f088600942a786d30213110c30892a1001e5194084862d0c5608da075c6a32289027e95081df21a500960128471016a1dcc8a2801501d6027c30e92d72322053a04fc0eb004a11c405a8773228a005404381df0a260fec1fc8611013e155441581a107ba565449940eb810e0094238811f01d5024e04982772b923e520a7c08703be1dcc26583dd1b4218741b6412fa0fa05e47c541119e7a3d041898f44804b00940888611029d04463b9802507f6153c26c8611010e077c49684eb192233cc5918aa51a5604bc3e6402584c61dcc3968735004a071c0ef80b5254248a418386f7001e1dcc1a593811b3613b408880fa84c7021c08f84a903be0094914830727010096950826303be0a7c2218024853f1dcc05a92a1001e238c2d792290a9e15540d18c4684c71dcc3968109029f077c9508025829e00920c1ced706163b2a0a7c3bb016a4a84007877309f224b4276882107f6272c0d191910e5a238c2d785ad0b4a226437d9375289e033c46a41098886197a07dcc910bee4fda049c27701263e5423e8fc8816b0ee4043811f0c2e1dcc2cd859524521b8495081df0b2a27a44f981df0b2a185c2cd87730ac606e46d09191077a0ee405a81ad0366098c47283a50306119c07d829f2542077c2ca86170b361dcc39686fb13d21cd4043836d037246441dc80250212053c4e18b9b15a22ebc06387da816b185c3b9859b0e5a1714201854d2542077c2b486fb037202d46d0922923220ef41dc8271064208342e993f701d625c40618a108ba71dcc8c880870e5a1bec201854d062e417a2e2c6170ee6166c39687350ac6077c37d808706da46443ec942d016a589a2b1c1df0c2e166c39a87730e5a1bec043825706d902d62ca859b030602d2190c4670ac61534a894109a44a31a408441618642058216cc32105b1081e1908206893b0c8424e45bf8642194a117c321045d16de19086828b6b0c843444137864204da231c32108c510b6190842c874f0c841d345b1864218820b2c32102c902ee19080ba853b0c8414e40c5864203121a9c32106a5119e1908466814f0c8405340638642018a125c3210495169e1908b00841b0c84106431786420c5a124c3210491090e19082428b470c8469c4583864224f22bdc3210bc1159e1908d2e8ac70c843c1455186422b821abc32106ad15261908ca08a8b0c8432d454386421aea29ec32110b114ee1908a488a6f0c8457344f3864221ea07cc32101f10036190800c80b30c8402c44e786421eaa272c3210ebd136e190875a899b0c843ab44cb86421d22261c3210d2d1306190868c897f0c8433744af864219b224fc3210ba9124619085d289030c8427244758642136a19fc321067d091e190824684230c8410841bd864206f2234c3711f010e163dc84592bc1099600583b083cf0c8413287aa83a7074c9b181e71ac614846af406d892a0e12025c32100da008c025445d8366468a0efc1df23b10d266158c2d214e30ba0efc39906ba077ca9592a12482021c38886cb08ba230c1a4445d8dae0c141ae81df2922021c275827b09b2010c2a28c2b0b6a14646174449864232bc15a867f109e1692205c3210db2102a223c9c924e50d56190835487171d341c5442f8aa6112a08ec3210efe18c48ad95090162047209fc521027d10ae27485f8884b18c48d8826724bd0ffe19089250c62366c570833f1da61a521f8c3210f5d0fb6318958887c7086c35186f90dea03621e5c3e908490eae1d5829928dd0e960059264870f16941f68a32824317244694045808a04821c2c4931f290e0646190d324e606e21b4c03f28a505fe190817e84a700fc203422b873607d41978253044a08acaf5434d83ae0c1a1a3caa5146e042c5284321870e0e040dc406980d21e54004430d81422e5a185c1791e3d0be632280c317e9093e381824e85e7101c202843b285909de1798277092e11fc88542e58d7a12440e68495222101961b48114808f011c03242d38d662cd2166c04318fe2d52165c01f12210b1e01f93fa846b07b411a4291802a1172031c74300c509ee3b99190839f139c34841c9839214f40e7405380a60d320f8c60f0c9d02262208088800f110400781f1000e1dc45a940ed840a15c40f5856501da07fa053c0a7097106d60da82d28497164c1254273859a4812081c385020500d61b2803482d707ac0b542698d9e0c8205dc0bb1601037e90380de84cf07b416540638e9e018a124c593090108fe0f68852846f3ac4b1c423189c2150a10dc6a32c71079622081e504b907de191932083cb022412941dd83960d1c17f898323bd06e626084412bc901c6038862719a1061e64b8c8f114e10ac10d417f893a08da0b6c3590619034e5bc8c5104fe27d204fc0d309d6027a069c8c30ee6185c8f485df03da034c95986fb1565034e30b809f23d207b40bf80d30a9a061c0b686fb130a4c340fc8206830f05fc9f886fb02d905fe3b986170bbe07b438f846e82db027c069854d23d21dcc2ef8731028e0fec30b8087011207b468c8821023e0a4412480f304e60d7413384cb040e4c32069c7730c2e02242ef81ed25c6034c68c853681a71bec49680d2829f061c0a78f9508fe3dba0a7c47d092e3c9a075d5c301d63e5423f908281d711f424b8f8a81a7) (ReplayFast.packedGroup 6 0x42600081bb0cf606ac90b819b021201cc02a83ad0a6614b437c84050b2e05ec3928605043e150c5be8d20837701cc0cd81ab00aa0eb400093d30a0e101433c8dda8357066c0848073121601541d680010a6214b425284ab0a0e14243a68743034206ac3dc8523087a10ec24d8a2b1ade090c14d8485283d066e21b8109921610e400081090956066c09280ee83370424299852f000212ac6d28cff121611142218a1f05363542084c90b087201cc02a83ad000214cc2978531080a04240bd8779023e179420d925a8213242c21c85330a5e347c95e811e80e7242c084843900e6047c08487790a6614c492d84eb1a3901ce48580010a5e14b425284ab033601cc0dd8411099e13443a681ab0a1634da0ddc90b00021294255819b2ce601ce299852f00e6104468f8125839e1d140924073899e01cc268419b833603be48585330a6203ba0cdc52f0a6214b429183e91ad505ee252867b20ed05be0bc8527108e51320afce41016638aa092c7430709042e23f845281df10e468e408b965234a40858c9680ab387c485808b000214cc29785310a5a166c07783f5024a34dc6908d3112ee01540b1819b16fa06341e68a92824b03bc0ec818d02c6040e299852f0872347a077cdb30a660fec1fa8125005e377407781791d76040c74a412587ea0004298852d024a361c6f893a9275a0f1c2388dfd12022042092c3f50002057c9d481251b45057e0008471094203bc0bc8ea71d2a143c229412582f203be299852f0a5a2c845948ea9164d022e70f92e5000336cc48580ef0002394c092808a829f14cc2968d290872346a092c0370b160ed409287fe8003053c00083f51c550006729808b02de053c73680ef0116000472985330a6239e43878e3d108e21b46cb8e5702f6057c13d83e91a9a11646a3417b886e0fa4299852d0a4611646a2416f9ce22bf473c414f81de394c04585331c8a2044092c8471c7a3902084c52f0a5a59cc07cc3e91a6d03be7208e530926022c729870f0b16387c1fa85331c56010c70e40b3810214cc2979679046d022e0008e4c80b3131420883d30a46022c2a68058800300040928e5301de02cc07c8dbf021237ac73c83c7102220343c58807029e39c423e8450829f24d40a78e6b02de16449e68e7a82df24d40a78e6b0a6614c49e683c51cf6167c32c85ca829f4ddc262817b0ae215dc2b4857f07a2105427941258166394c2c796851b6503e605980011ca6387c2c7966b027636ca059c109000206f40778e531b8639b46f88e950a5e14b44a484930ff21ffc3c28829108e11442938e8d02e2049474080f91b3202cc0a7412582de124c4a487f9105211447468709006e23b40bd81251d2105ee9bb84c50ae21f2c0dd4109800206f40778e530a5e14b40bd81091cda126412c41258a6214b409241099ca603bc0de800102f604242c3820904ee04242c3817b0412096a11bc52f0a5a59ea0bdc5330a5e14b46df8dc3093245cc6e987f90ffe036c402884707ce0f841ef85271b7201e42e6817b047236f41848311054a36ea084c237053e098c6df8dc31baa164432c91731ba61fe43ff8805108e0f9c0848db90e1214a2131c29f0a5e14b41318e6d04b345cc74a82590ffd0a7e24c8277892e39e2131c25b0b1e04ea12dc52f0a5a0f1c6eb8e7884b305e46d44237920a23b449a858f0413126409d4001837a394c1fd8599120a23b4497852f0a5a0f1c408878b108e082400084972cf508269d584a308e2114447541bd87ee242a0b7c52f0a5a252424995de81df394c07783fb047a24141fc88ed02de24c404083c722d200220b7c5990a5e14b41df8471078e24bc408878b108e114429388eb02f2128c00040ef81de242a09dc3c710165072077ce1f1b6603bc09d8e52829f14c4296858f006e0ed43fc87ff100a20f41e384e31d2104ee01b858f07ee0ed43fc8805078e38aa077ce53239636fc2388e79092e11f46f58e7101de24d411e83f71cda02041e388150f460024a398d92825f462c9e641258f3a51da088c4eb0ef2078a084c52f0a5a1492081c043098d03e629985312cd9037e6928cb881973cd477080c3204e40a44289036816b00a412e409f8b4a1abc16e40998c1617fc29e406f977201bc22082971a55020e21391aa80df317c679805383b602b400580d0806303e429d40258212027c96b8025016a4a84007808703be1dcc351869b25ca4ea48a28013002a50ac13182091e1e09dc16c803107ea15ec2aa81a1034a04941f98cd71a060d4c27288cd1832140c0658acb159e2b44198902480631a8c950800f05b2082400a801300221a6c96b861d010e1dcc20185b9087215340b780df006209644e481030b020d4c09d85bb04b6014c0de403185b20054a1580130022446411e87092ae608dc0de84e5027656242ad85b10b9a0a7c018906b1f2642047a4908f20420aec0374031a232053c2fd886910de20143cb87a10616020c04c812f006205e45108f8680633e3c775803120c1020e798811101063cf2185c35101323d1a14fd03711560a7c2c29034853f17ec43787a101323cd213bc0b504c6027c084861d2542003c0ef87731a461ba41fa8d1904b228ca131c025013e4b5c05a86a3228a0054a15801300221a6c30e92a1001e077c3b986d70d8a348c2a9843907ea06840d192692d0e31b430383070206)) (q (ReplayFast.packedGroup 6 0x110405e90bb21aa3d6c461858f006601e4040807f217e42bc319840b044a21d41b8839b216900ce0218f091eb600cc85d419b888256f2039c441001604ec2e189b50b4a16a4add9127032e1d5421e863d23320c1c039819b12da0bb20cdc5c305ae066cb488d3b1185066e12f84b9064e01ba039c00b0b5211044da843d0c7a46641838445015a52bc2d295bb05de449c3aa8049294e25b4176944f008630e403985f0827711043a787470275065e22095ee832311c42c18476831f083c1a3418da58204dc3ee417f840209cc17840e781ce08e20bdc441001e171c2e487770bea209435a84750bce04dc65584bf22da0f5c97c83ce82ef097412b835f1b4d05be8cd84b282d30dc461c837682cb00fc20241638aee09d20afc5070e05053e5348a8704ba095c20c8359043a1412099c4410c7e097412b841906b208744d589f113fe1fac160412d892234ea092c4d7082e117207fc58f2b9903ae1058f78815f1a8401280af01d619f437d8e0908120ad401192c101fd03ae3b780af004a1cca057c0af03420094392871f01120cac2df81e5118502be01284410cfa049407587250e3e0224057816505b6084430e88c281d70094a4b80eb025a19f410686fb051503ae075802503c903ae01280eb036619f409285a302fd049620480ad0c9503fe12a80eba3a6180a057c1ef16fa02bc117409180460aa411d40258e561a843938721004a17d44b3867d0622392c0118234804b01b4390872b0436009433e912929264f0c8cd832d18da0d84188809129da2b944d4834881231c84395821b0cfa1c9c012919b292631b4048922d021d0246390872b0436466c33e93c306c21a841598015228a44a407f8c2b062201b465791cd14222c8c552809102863c8a025cc1904dd0096025844101d61364393872b0e420cbc0f78125275a035489386d709ca109c8b589e50da6335c609802526ca537c12b91cf2b9d0496025844101d61c9c39587210cfa101c933843d080a1a8435a85f50da61b5c9c784f50af616c4a72404b8e5619f40928361056a005402541259186053c075c72b02bd012e35080eb080e101439387210cfa07bc0af81250d6a17d436986d70af627244c885b10896307c2a6917500960d84099415f81d6101433e872105660cb4011841309c903ae33e815f01d60ad20afc15f01d700542cd80ea82bf0d84461867d0566053e39387210be904ee2c9849f0b9504be27e8202824b2df41f58a388217097c49489c882131c7c39288c304210006000837c820b00043da410380024e5a060c001018103e6000819e81df000442d40b38e4e1c84108406da68601b48ea82cc810f05742fa406d80da063c0ea91d500161582036c06d224605a2036c36b06c602ac213844123aa021c036840523fe0e02036c8c3065e010c220808906ae49cc169806d0cd501ce26c8bd480db29bc5fe8b11183901660e686bd05ca01b47e740558882015450b8cf9051e30c202ac44100aa148461a8a1b051e33f202ac04315c9014636b84b4800302cc00081051216014402a8125029d015607780b280a3242c08180b28003041407c890b1b660154297852d1c82042400081790a4e210c42388290ffe042c1ce83f701f2242c74380591d55000648580f900e601540008def25f601446f08d87042604ea084c073000204bc084813b8da6380a084cdb300aa00dc297852d02dd014648580b301f210440288628820b0154082813b092a120c7578ea702be3a14084812f1d71042602a813b092a04140848eae8277041403980551c0237f423d8df902be37bc097813b1c05057e71280f8825f01542c48db3006e04bc1d9413b800201cc08286d31bf90416039810500a903e6039805501f2057c082c48f090e380207cc0731b660154000852f0a5a03e474a8df11d2205e424a8527108e1ffc92786d31d2d03e66d98001078e204442380f9020a1b4c02a8db3027616240398eb9046e380a082cdb3078e20143fc807300aa04140848e030b125a12084c6d30001041602a8001092a04143698eb8820b01542c4947881f301cc02a8db31d5e37f424a8236816714bc2968d37016614cc485843b2ce102ce02180b3121614cc296843d1a4102ce07c890b00aa0eb400085310a5a041422583e9080a165c0b18ae518860424059872b0c3e1acc3bd84cc82c7242c2258055075a0fa4202861d0002058c238815e82c7376c64586790a0d057e0398db302be3772059c07300aa0eb46d98e671f02065c0598e68821301cc6d9817702fa3802082c52d020a3124611829b13c10416485810507d2112a082c0f9121601541d680010d161cfc39c852d080a49e42f6861d08962c3c08281631af604246754163a4f214b40b1829b052e27320b1c0010d161cfc39c852d19aa345c084c717110e1f8c95a821d02f5041629689b3168a0a6c58d40f980e6242c000852d020a10f421d80f90b2e0fdc0c882c30212058c0c681d702f7492c4f6410980e6242c082843b087a14bc2968d75145e0a6c68888ad0086311207cc10500aa0eb4297852d01f21012082c52f0a5a14cc6a7852300e601541d6810508b213a425841058a5a14cc2978d4f02c601cc0c681d71a022ac40c8832f00aa067439c8d45020a38042438343193d041629685331a8a2ac40828c9e80e7042400081bb00e601541d688190809) (q (ReplayFast.packedGroup 6 0x2c02186b109fa467437d81d109924c5478e4031a26e230c1c78031158209f438a403183fa0d74018924b040214dc9b68832806317a40a38319006100e601a88c300321dec35a8839060a332c4a885f50166479c08b40358032002c01a830526c900d60068019074a07f401a803906ce1dec27e8359031100e60068019074a44dc01a86370ef60e5c0d2842303fa0fdc12e403580320e9400681fd0016081410084352142006c00e843f07ee4d941f4803480570064006877b22990066006800b0ef6014c0078061005646bc0d28019007217242e3843b22c2184406e913505e20b1423183b0807300ac02980190e2a002c01c83b080a316b424f83cb23c500e64da85af240a080cadd8050803300ac030800d007210ec00c4039a62e16bc925877b235e06940d18395087e355466582670bea28b48f081972b5e4c4a00cc00d262e16bc030924b0ef600ac1ca800b05f656ec00c8355063249f200cc00d262e16bcadd8ed105f6018401592b71da6006419f91e107d2101200cd2b7001a4c5c2d780612496092401583990ef6479c029800b00ba0f6c0f1964f09b60064024803880570184029800d0ef60c1436f86d500ca017c98b843f249602e444a85af05f6593c15f81fd226e10e404685c1003a0fa42d2815501b200d40154065887601948b04061801a18ec317805f8756014e6c1800c8057010c14940198ab2208a006c0190ef600ac1c1800d074a31d4330924d0402080c3158051895a332a006c77b001a0e5400c802b23ce0e64029805f06b21724220800f0706002c1d8920525161ad4665801d009205fca15865509ba061c030821500a23dfa030cee128da3b3202fc441001e002c461835502ba0ea41ba40538ef600348d781a5072a00ac2e480190706002c21286312a524984b2b807f07061724212877b235e06948ad964f003a18c49308249128e109c22083ff03460e648f3800f0016010c114812d00923a2465591190dca13042778471007204cc0a780611dc23bbc7668ef105463b7a01cc9a5042a4fda006c02b0b921104007801907060c14364800d11464814b2785fd086a120418e81132cae007441285e701ce00d601a825c801b1b54364830505de00ac2e48441001e00641c1800b00861dec00688c3262a0d54089882509b600e43d293f71d8203f402989d713a627640f982a11de5014e021827f018e02fc5f38a6717ca2fbc1bd812902b6041201cc11d10ad003636a86df060a00ac2e48441001e00641c1800b0ef64cac0068947256e18c41ff952915e20d142138481112a5424655882529e201ac1978039055e1c0c5d5810f020e3374259876501fa2342028c0d3027a09fc5f4899e801b0064015877b0daa1b2418285c90882003c00686652c2218ac4c8825704ba2c4c493838f06b2004c00d849d010a100452181b52289003636486df060a1724220800f07061dec32a825704ba120408985d7071e179c216800d02c632aa015c0190ef600ac9958051060a03d44da80e10092047c642964f1626002c029963b00be283c29540e180a203d436a85a50dbe0c1400580e101d6481476885af2c9e0bec15f83c1003a0f2402984b901f503ae0758ecc81c3014407a86d50dbe0c14015877b2656002c070839f02de32649fb89eb02862ab2070c02b0ef64cac0058299050203848cc813d94fa2bd40808c5081c3014407a86d50dbe00ac3bd932b001623f402f8557141e14ac76883c120ca038207ac02b0ef64cac005813d031603d40b9819b88423e420c5c3a500a20c1400581db0af904f61d28051060a00ac3bd932b0092047c0ff80f503b602b409e40f580a2002c02f926d2c76283a02fc77b00be112c1c7949081c3326414c89f480a3002c3bd80508057002c3bd802b00a327941cc819f031500ae3bd802b00be0e3c461800b00a2499436f88c7085d01463bd802b00be0e3c182800b01c2112c442949100a21ac435783290d8a1b2421a80f527c22fca028c02b01c2112c3bd805f071e52440219315110a0c144618019001608440e3819b085e4f8436f84eb040a3bbc77683a70aca19149d580511879066e3bd800b27ee1b5c2a940e18ef6017c1c7800b060a15f202fd1d9072e076c225402b860a002c021802b24da14ac90291b3262a3b9a015c04325c6231200cc00b008600ac02f80e10032066c9bd88c4833749b429585911da1038602f802b00161dec07089e50732062e50784dc81c307c405592e3141e49b4768852a80bf1854220802b0016010c46180650732038426e402b83361224015818b00bd066e005877b033e19649b2402b891206740158da50682066a0cfc9e50732112a0cec6cb091200ac0ef819b94a650820cbc5af0b2209e209dc2ef0eee479c49b407fa0260d5203cc41f12c501ce6cd833e808b022493940378b3210ca019c0330e8e01cc36f89e5126d00ce01980730dbe04ec0cb800b017a010c01b90bd1e163d742c680450d72430201bc19b00e61b7c0cb80371ea61014022c8c3033610f4039874f0eaa11042058c5d008900de03986df032e409c01b80330b16010c05e92f50336065c03c8405008b230c019819b087a1d1c03986df13ca002c09d874f0eaa1104319840b10ea08ac12b88c310ea110405e8c13044a0dc477f8045213d00ce0cd843d0e8e01cc36f89e50276065c3a787550016) (ReplayFast.packedGroup 6 0x1ad403e80dd94e2501c30980dc80fb036c01d9365000a1ad4213807d2d2a10a203ec00500764d94213916300fa10a2052c9f300420bf417f8b9b1386029475886b7055a08c465d40e7807e032e24280528187147c4f140a581e2030c23282bd1e650016029803b007e004407e80cb01d25a041cc80e71da603ac12e8257065e0d6410e80ed2c7a199c13080a501ea03e400289a681f3087407c812901fe03ec4e680c1174503fe5d280c113a103ee10e87eb030a27040618ee081f32e545cc87eb171103d60528261097a0bd45cc8b890fd62b32076c03d2c9e07fc4b687e681d70044065805301d200fc01d80e71da60e64b40931b2c7a4d9c1ac8251034a03b401e866701ed03a601f8053090a014c12e80cb0d0a00641ac832f02320bbc07e8b8d138a2e745698a5902520302073c44f26c903863b787210d4211ba065c307002200fc01d80cb007a593c65c803b26ca110400289c481bb12ac2a240cb829600440dc80ad01960224076826a81970c1c65c803b007e004406e964f226e4d9406540dd815a00ec01f801107622c1c06540db807e014c06d86dd2d01036e01d814b01b321d40dc40c78e9a28b414e82e8817f1dec4a88ccb0bea0c5414e40a98c2a014a04fc11f03aa130a04ed3b90371020e893916a807358f4000c039000202a404180bf00160c141e1832f06b2220c00c8ebd15b62e8c4308b9503820dec0ab809f0252064c3f4809d01f102fe0008883192d02e62208d3c81530d940f240838072079400081db00160c140ac8193224e4664aac857d091202a4530825702da49947f88480800300e417783050002006452c40019d7a000400c8bc28003002c4c080b900020064569400187860d641978339109a148426c84df010632dc66d8cd90d66064c04e81b300021ee466e408381061eda05cc44116f232640c980ad2d4d027e0ab932480f7059c11140778cfa00943544057823e06da020c32f1535000e020807700ae16bc001928b040a003409c8c6909dd000e02080031922015cb2785fd018e01ec0888131018e00242fe85a505f60dca03dc041018e00242fe81b3034601ec09c84ef05f6027c0c8407b80ae593a020c057001201dc2d7820502620b840d181b3001603449458003199627cc22f83bb008101de001889e801316bc02b928b0bfa01dc0d992610c6203a4004820500f6014c30a8405080e16bc0f5865d0876048203dc22700a501de0d18e770366034402b85af040a000c8d889f2801339dc9459259007e069c50382c70b85001677080c31e69000e2fe80030b5e036402b820505c24a2c0d980b91349000e2d7800b01b2015c10282e102620b4494585fd0366049c02980bf1dc208f488f8f3501ba4554672821d04a200fc81b80c32072403c33982b91c2a11c4813839d0ff2200c3fe80db0f4621ac001800500120a9c03d903302ea224c2e7807681bb16bc31895bb12d903662fe81b30346002c06c84c3023e031c81c8ee1005a00fc0b88f35204e010c06190331b6203fa06cc5af00ae0814170813102724a2c2fe81a31efe2694a0080d9205e1d1c31891af0da632ec23c903081b316bc0f5824a818f16bc0058057251617f4369800d03ce069cadd8256817f015c94581b30173164c0f3869d02164552058d1e3093d026622082e6811b3be40a28efc80cb13b49c0406380fa32e2030c4590e05017e6cf841c80631b7c006401fa3261be4179400d8c62110400787770062007c2e385c900c200340d8805f0d6a17d408985e724c2215c18f844904ae069a006c031003e1f8421385c70c62110400785510d921204089806515e20c1402e826d0bce018c024964f262e003407b406580a600c4220800f0c621b240898551003e0194a96407782ae03e43f4830e80cb00c4318848100c21104007830723e201dc03185e724c206b40d280b113bd018e0188441001e18c436a80610eee32ac25f84b280c318c43bb80310882003c03184810b8e018413685e7195612fc364811301ce15442e48825043a1b5400f87e1084e0194578898103a6047c0498aa500322e7c5e8826115aa4ccc5c8407f862e0812032c063060e018602980630062171c2e48441001e18c424088250d92044c36a8551003e1ddc032822702f604dc0c6806108ce01fc23682f280ff002c220809301f50196018801f04ad018e01885c9003e1ddc3188441001e017c35a80870bea0b7433c86a880bf00c42e485c70c621104136824924a22ae4114869480631ddc318924d0062019202ac9a91f0100c6220800f0eee49340188601059500c60188777249a1104007860d0a92180458c40318eee493430a8777249a1104007856f05960bbc2b28b190d161ac433b86ed00be18c408a84270bda00c44c5806300aa010c0e2406380322b4c5df8bc3064a2de202fc631011a11040078777249a0b2c3068d1900622c6425781af00fe1adc55c857300be456c9308c3703f6018c1a68307131e277c95191e307de081a046c7770c02493203fc777249a18c4032c6010882003c01881150eee18342a28b1880c34c8415f405f835a14d202ec41900a700d401cc019050500d6166844129e900c604c87c480571b14059869b0d42272200cc77b0086002c0068019074a00ac01a8039226e4d9401891d9072e49240ed8ae50e2a2b0402982050092054a029c3a51186)))) (q (q (ReplayFast.packedGroup 6 0x10f4222800b016a02542cd83b9127e13bc02694b30a1a02744b0807905ee147484740b580d600bc17783f507f610f4222800b0062129c27782ef296658f49348cb9013b0c8c05a4095835200bc177963d001652cc8a08047005e0fec2228be3030629644ac81411fad01ae019844100720bec04e4047805e0bbc1fd800b0882011c17d95d2808f00bc1fd800b042e0854790402f87ea0fec21e8441017a02ec05f800100d62f0406480c721263d2483585a1005e02040238043012a418c3cd805b228e3fcca0a8285174d03261fd800b1ddd01ae1fd800b00d6031e02980bf000216542208889136a169417d83fb00160c1c048d12704ae102414480911a7502fe1fd903681770fec81b86d500160fec03580bb088a1b5c00088df0636128441b40bb8dae0fec84440b190ea1c6a054d12709a901fe00585aa80d702fc8494069847e4ee2032c04300d100860148020800f48a441d8595000d017e2c2802f00860be201bc0b10b95007e029931b0052097200ec005048d000e2d780030b95001e0f585af130a3b448a285510d3e001a001c0030b22095a001c5950b22007c05d800306ce16542c893430dbe007408f80050236254c1f1401d8dbe01ac25c8cba8007000c2ca8591003e095a001c0bb00be1dbc0648367015216542c885af268600dc6d096390df2007400181e100fd000e00180c71a4a14fc8c684b71975007612f8003003a031c692853f231a12dc037401dac9e0074024853f014e32ea01bc0c90b2a16449a1811104f648a4b1c806508c2047c6f48036819302ec1b389368177164439a40a98b22019e1b0873480bf15a42d7876f2516481435f801d056a1bec1b082b6806f00dc5dc404f823e0e7c7bf4037803232ea014c053006e00a436b84892d1d00a605480370196019c01483fb25c500de01b86d70192032c0548053091200a402f80bb009e00dc0f881a90c3a49b403380d720e50326064848900a5032600580370152017c05d95b31782032c4e2829b174e014c0f880290c3a03240d480d7915a256201bc0a9019600dc0a540bb8152032c02986d500ce1b7c01b40b7817613fca2b405f80a607c421380cb090a18541fc8a0f0cce02dc02f83a4819711041ad8052815712e402c806e80d71b7c36a805880a3032c028826500a2035c30d8ed1033101461fb80370196014c46786090c363464028806b087a28cc39b80ab262d01ae213844b0016449c03590c9008a06e2035cbc10bda16f444d95f500d6011446f8a592a2218942a54051a8061de49b986e9034a3b441c3403780a2032c00c803680bf226c02f40378b320144000800f1b4a02a41fd80530c121dec995861d0cce036c1dd80eb01ce00dc642830d11be41c2075c77b2656532a073c9591f81036e3bd932b023e063c2358fc080a301443d4966913121dd4391800f02c21b9a028c0d700a203ac30a86090c36360c07340aba9fa44dc97c82ab22d901462b2856f0ae215d40558b7d01ae4c6c3bd936701b60d640d280508157369406b861501ae03b40558a0f2d024c6c00c822c81d7369406b861501d603b6b1e844a81d71854304861b0156039eadd800f01b71dec06d405d80ba039c27686d7031e047c7ca81df01d32de42188bb881cf59745e0405d80ba2f0206ec6350b8618e435b404d8ef65982015c441009a2bcc08093b0804f0284186802708b600aa010c25700a500464d280210021036e68c86e8817f086477740b588564c82052c7430715025e4928446811b1a8c4a54027804e0a42043c16d04b901f61589364807b13dc235403b85de140a018c76f030100ae49283b680430af41648f7c80233e5481182bb134900260468009028640c2004c1410119001601080530022002401f800502ee004e018856a800b0014029803b0e3600f2002c05304ae09740088005002e004c3b8836107da021a008c03b0012014c01f8029016a036c01e8011262e014c38d8009007e005c009802b0ede190a008c05301b600ec01f8009005200f438d8501016a00440028017002a0b7c4b680b3080a4bec03e85690b3a1b7c990815507c632ea03ec1f9045213ca01ec1b90077002418280048043039c0044011807e0024029848504a5002601d8009073200849b2801101aa00f433392bb091500f601d802126ca00240298ed32d02452c04b4011807600849b280090732014c7699681000a109c008880f007a30e407b403d800a0024008880f007e00ec01e842700424d940298ed32d02005c0098097256e0d6408683fd07264bac0d1833680230024002801100fa529c05f407d80fa109c01d802126ca00241cc80531da65a0401f8011012e4adc1ac90b707fa3b6c1c981a50b81025e1cc80f680fb0024029803b00424d94213825d06b20e64769968101ed00860048005002246c40d180bf0eaa1d1c3a795f505d625b409740098076002406a814b00a6185404b4009884e0014029803b002e0054009807d04ba095c35a809701b6047c0b285e901ba0d841d7821b0d461dbc319931703f21d3c49f80c700ca04b421e8009014a27cc180802081bb097438d81691466449c174409780a6095c01d803f002e004401e8383040608a42b5800d12da32ac19f86fd05e501f6002803b00fa164432c8ed122d6020c0d9838680fb001435a805301ba036c08f807d09da025a03ec053000a) (ReplayFast.packedGroup 6 0x4408f81f500a9005e014810901c9005630e801500120224014844500161104a5c8e65191610f41ec91270146265200ac045005258f40cc84412b7100469c381d304890026000844100a1001e41f84fa80030004003803f029a002c893844500020fec1fa80070d0e13bc72881a90aca10f44ca845d07aa52bc09140078086000426c83fb088a002c213800700a60024492919910ea095c12e871b04520cbc0708011015a11046d0827105f600c2004c03900a6000401783fb00161104893825d0012166c36b84a70da601dc0cc80df169240d2004c3fb00a60974197800b0de6449c01c80070002136422284270012004617786df060e01f41994009888200440b4802b1efe191c17d8062800f014c0f2851b0002002c220800700120bec36f83b080130004017800b017a06642d586d70386066c24b855f0d3219147a3400780161bcc10e83f5088a109c003800904c249e45c04009801652cc1fa92691929001e00586f3224e0cbc1fd80072b5e000426c802f088a109c2208bc115962e0c04d86450a2a0bbc32382fb2119001e2788001005e11040048bc10c8a4234019800706320cfa004c00b0de6111427895fb08e6145456f40078b2a1b6401b4001801611040048007002e009c0198595136a1b6c0009127018900060048001004e1b5436d8007277a005423680330882169c0498cba804f00240008307006a009c1de8007001200041fd843d00161104020802d0da202c41f8402d847a00d4013802d000e002401783f5087a111405e8709015e065408795b120ce454443787a1279e3d0a020c027007e001c004800105de11142138043081a01041bf40358016009c01f83fb171e58e400386f3005e0fd4222800b088252cc28681d30b562d248464027804e001c8a2800925620fd421e8b8f0ad2159400083070d6a00d44cb809327c209a404f80ad040500d68b68195029258ba013c007001200042208cba802f005c2b69144800f002c00381eb11f211044444007800e3d1401e800707720eec0048001005e0fd4222800b004e1b5425086a3006a011c93c82d500f60e6c1b8859f1ebe3d9c7a78f63074217442c281e9059d011e2228702806b0c1c495816b0e05009e023803d000e009c01783fb088a12cc02689cb00c200d2026c047001600242598007004e1b2404c80a9077211042e582fb000200bc1fd84451e961c3c083808d019e0c1a023c03d0776002400083f507f6111422092e50946011c17d86c906d232143208306808f272c5c7815e807b002c2da4035820e1c3c7a54007801616d4013800900020fd4222800b000e4b9436a86d10d4600f401a82af0e0605f40bc927908d100f600380090da2000401386d50d160bbc1fa84450016109c01e803501c60abc1bc8767069e537409f87ef0fe221cc38c873b0e7a01aa01ec0070d46002436880270daa11140058107006b449c51a4007804e11140058441006a001c01e82fb008e002404c800126420c1a023c28d11bd00f601a800707f6272c004800105de1114213807f0a2100d60198700800f0ee41dd800907ea0fec222800b088252cc01a8ed1000e2e3c45040358016449c01383b907f6111401a89cb074a237c25d86b3007a134a01ac00b001200041fd84410d921b6c2d289b500a6449c12b825d0ace008c69d8289060d009e1dc800900020fec0058441004e0bec2d289b5060e024401a40279e860fd4843802f0016419c02f8ee8801358f4023903107f610f4222800b084e00240fb894301c6009c2078107009a11140239031087a00240fb83fb004e103c0838943005e110469e85f300ca01e40dc404d827e16d41574027888a011c818843d001207dc0874009808e40c41fd8445009a002428b8027008e40c4222805b01c5009e013844500de2aaa03cc0dd24e501be0e58379004e011c1fa83fb087a1114005844112ee34f46908cc30ed6188c207805b1a7e34c4356806b0fde565c2da95f880d7040c0778cdf0dde49e469b4027888a0fec0239031009a002401385170016109c02d80d900f1016e004804d07ea0fec22083bb00b6095c48a405b811e123463684a105ce1b9a013c009008e40c41fa83fb088a002c0718a970d6640c4270895f19e60eec207808f18da1ee4251815100d50026026804720620fec222800b03da019400480e3152e138467983bb081e52cc89385b507de31b42a0844d049900260268065001206e4023903107f61114005842704be02b4a578027081a01bc12e832f01862902013c445015a002ca57912703da011c1fd843d084e0eec1dc80530452089c03c80a1004e016c26a4079a0620abc207813f020d00260268065043a07b40239031005e0fd41fd84450016109c05e84e10372097c03794b30b6a014c11280090a12103c1274009a062128c25093c720723dfc479814300121924782406580ca06e2035c2411efd019622280b919f2002c05680d1037e52cc22294af043a011c1fa8c311652089456e8cdf24d20cd40668d36809b0fec8628047808e58f465c40478016110402382fb0105011e00581a70dce4b9435a8445087a07dc9c7963d07f6449c379825d02d23492017c00b009a0fec01782ef00d61b9c97282e3219247b4b1e804707ea1114a59850d22820194522828b197101967ba8f1f21fa0204032404d80d600bc17783f507f6)) (q (ReplayFast.packedGroup 5 0x25e45dd40078006001c0018053000a2bc495b877f08323b6c9da8ed3034a498412886eb084e006407b4005800606e400280078052004a002c0030372014c3bb88910372000c00684d900120724318800f0b8e172419f8073104a0294002800b027611543818017002a1d942a3801110960e8c4a7800712e5005e50289c50606267a00acbbf052a33e2008c0030c7e010c008829511ee2b4c1f28b9c802325740388b148017003c0dc8003001a18c40398005067e17242e380a50da6136400480530c2a1f84213800b140a285caab8a028017000c029861500ea2be4409870f2255002600181b918d2014a002cbc319fa0a5450d4003829600140298019138a0a1c5b48003256e26041828b7907323b4c3338390800700640298005138a0a1c5b492b7173a2e344c08ad314b22de41108129000500160028cfb00322f02002c3890295000e080833b0181000600580d50002014c01c8005001602c401c81b8800300e40dc80030d361a8400080530072025c0858069060d000601c80532686000c35086a30d36047c000810b001200ac7bf400980061a6c350800102161d540298039000a002c2208cb90012553c0128cd7224e09546098646801332e43aa81350b6600ea000c0532686000c3518039088a110400086b50d861acc65c9031009e349c02b400180a64d0c00186a30d361a843b78039000a00042228427088202cc10882550df6369c9dc806909ce32e437480090022013c26c94c3052e5812001c00300da0052001c76f002e0bbc0298039000a111422092290dca13bc65c80310006539200bc43d00a6585c00a8023065e014cb0b8017007200b46798039002e014cb0b8005084e008c1978027060e1ad408f80010ede3684202963901e601642bd80b6805b047c0028001084e530c40d84d915321fd420287ed0155009e02b94c309b2115a011c0050e69005e01c84450882005c54e8ac3052e298200bc039088a01b4002805300ce00543b791910882005c69e829719f1005e5e08bb117062f3456d8bd917421dac28c81dc802b0014046876f000210f43218da1004632140534011823e022c7bf400981ca1a8c0368056800b004400b8053011200a42228427001207ac002802712d2005430e85108013002423880290002002c05e804a800b00a42228427088207ac0138015178229645df94cb0ed23dfc19e80050092514c5dd917b03fd009e01e8008802f24dc014963c802b00a40cc4009801200460198045005258f40dc4009888a00242778e51005258f4044800b0882005400b85392c3e0fdc89394b3127e1434008838d06de19c411981248023002ca598445270e) (q (ReplayFast.packedGroup 2 0x6c589400b8006014c00486ab084e008410e8029000a106431f805d2b5e09741ac85788013001400f80210052001c002805306b20e3c00481b3010a021c96084808013000c0298005071e0d9c1ac832f0daa0bbc20c801d0032000c0038053000a10644e28b9d29962b4c52c80c11f2a04a409580e9171a) (ReplayFast.packedGroup 1 0x4003800300a600143bf841900123b6c1cc8ed306b2034c00c8391084e48c42454009800e000c002877f00a600a400486612c2618ac00583a5025e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33540 : (runProg 6 (evenMask 217) (s33540,get4 s33540 0) p33540).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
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
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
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
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h24 h36 h70 h76 h82 h84 h88 h90 h100 h102 h110 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33540 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,(R (R Z7194 u18 18) u82 82),(R u1 Z3 1)⟩,⟨(R Z965 u84 84),Z4834,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u102 (R Z1973 u70 70) 102),(R Z5334 u90 90),(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R u102 Z2782 102),(R Z6155 u110 110),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u1 Z201 1),Z3861,(R (R Z7281 u18 18) u82 82),(R u1 Z201 1)⟩,⟨(R u24 Z1189 24),(R (R Z4967 u76 76) u90 90),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2144,(R (R (R Z5532 u36 36) u90 90) u100 100),Z2144,Z2144⟩,⟨(R u113 Z2953 113),Z6571,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z471,(R Z4244 u84 84),Z7822,Z471⟩,⟨Z1408,(R Z5108 u90 90),Z1408,Z1408⟩,⟨Z2339,Z5728,Z2339,Z2339⟩,⟨(R u127 Z3164 127),Z6822,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z694,Z4634,Z694,Z694⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5230 u84 84) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2540 113),Z5902,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3300 127),(R (R Z7042 u18 18) u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3690,(R (R Z7225 u18 18) u82 82),(R u65 Z27 65)⟩,⟨Z1046,Z4880,Z1046,Z1046⟩,⟨Z2027,Z5368,Z2027,Z2027⟩,⟨Z2806,(R (R Z6196 u18 18) u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z309 15),Z3931,Z7340,(R u15 Z309 15)⟩,⟨Z1236,(R Z5011 u76 76),Z1236,Z1236⟩,⟨Z2170,(R Z5567 u90 90),Z2170,Z2170⟩,⟨(R u124 Z3002 124),Z6652,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4300,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1492,(R (R Z5149 u36 36) u100 100),Z1492,Z1492⟩,⟨Z2364,(R (R Z5764 u36 36) u100 100),Z2364,Z2364⟩,⟨Z3210,Z6881,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z742 79),(R Z4744 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5253 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),Z6012,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3378,Z7107,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3735,(R (R Z7241 u18 18) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u24 Z1079 24),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2066,Z5403,Z2066,Z2066⟩,⟨(R u24 Z2866 24),(R (R (R Z6219 u18 18) u82 82) u110 110),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4056 u76 76) u84 84),Z7666,(R u24 Z359 24)⟩,⟨Z1295,(R Z5050 u76 76),Z1295,Z1295⟩,⟨Z2209,(R (R Z5611 u36 36) u100 100),Z2209,Z2209⟩,⟨(R u124 Z3099 124),(R (R (R Z6714 u18 18) u70 70) u82 82),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z579,(R Z4410 u90 90),Z579,Z579⟩,⟨Z1509,Z5184,Z1509,Z1509⟩,⟨Z2466,(R (R Z5787 u36 36) u100 100),Z2466,Z2466⟩,⟨(R u63 Z3247 63),(R (R (R Z6911 u18 18) u70 70) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4772 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1765,(R (R (R Z5274 u36 36) u84 84) u100 100),Z1765,Z1765⟩,⟨(R Z2669 u60 60),(R Z6067 u70 70),(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3462,(R Z7154 u110 110),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z158,Z3793,(R (R (R Z7261 u18 18) u82 82) u110 110),Z158⟩,⟨(R u24 Z1130 24),(R (R Z4933 u76 76) u84 84),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2116,(R (R Z5469 u36 36) u100 100),Z2116,Z2116⟩,⟨(R Z2907 u88 88),Z6472,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u1 Z415 1),Z4168,(R Z7723 u110 110),(R u1 Z415 1)⟩,⟨Z1381,Z5073,Z1381,Z1381⟩,⟨Z2255,(R (R Z5671 u36 36) u100 100),Z2255,Z2255⟩,⟨(R u124 Z3118 124),(R (R Z6752 u18 18) u82 82),(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4516 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1535,(R Z5205 u84 84),Z1535,Z1535⟩,⟨(R u49 Z2518 49),Z5844,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3264,(R Z6985 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R Z810 u76 76),Z4795,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1893 u38 38),(R Z5311 u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2738 113),Z6107,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3579,(R (R Z7175 u18 18) u82 82),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R (R Z7199 u18 18) u82 82),(R u1 Z7 1)⟩,⟨(R u24 Z975 24),Z4855,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1978,(R Z5339 u90 90),Z1978,Z1978⟩,⟨(R u102 Z2789 102),(R (R Z6170 u18 18) u82 82),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3874,(R (R Z7285 u18 18) u82 82),(R u65 Z237 65)⟩,⟨(R u24 Z1193 24),(R (R Z4976 u76 76) u90 90),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2148,(R Z5538 u90 90),Z2148,Z2148⟩,⟨Z2961,Z6603,Z2961,Z2961⟩⟩,⟨⟨Z477,(R Z4260 u90 90),(R Z7833 u110 110),Z477⟩,⟨Z1447,(R Z5114 u90 90),Z1447,Z1447⟩,⟨(R Z2343 u110 110),Z5735,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3177,Z6827,Z3177,Z3177⟩⟩,⟨⟨Z709,Z4680,Z709,Z709⟩,⟨Z1606,(R Z5235 u84 84),Z1606,Z1606⟩,⟨(R u49 Z2544 49),Z5960,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3321,(R (R Z7046 u18 18) u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3697,(R (R Z7229 u18 18) u82 82),(R u65 Z32 65)⟩,⟨Z1053,Z4888,Z1053,Z1053⟩,⟨Z2038,(R (R Z5374 u36 36) u100 100),Z2038,Z2038⟩,⟨(R u63 Z2826 63),(R (R Z6202 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z3984 u84 84),(R Z7388 u110 110),(R u79 Z328 79)⟩,⟨Z1273,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1273,Z1273⟩,⟨Z2177,(R Z5572 u90 90),Z2177,Z2177⟩,⟨(R Z3016 u90 90),(R Z6660 u110 110),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z518 15),Z4312,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1496,(R (R Z5153 u36 36) u100 100),Z1496,Z1496⟩,⟨(R Z2373 u38 38),(R (R Z5770 u36 36) u100 100),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3218,(R Z6896 u70 70),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z746 79),Z4752,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5260 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2621 113),Z6023,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3418,Z7117,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R (R Z7245 u18 18) u82 82),(R u1 Z104 1)⟩,⟨(R u24 Z1090 24),(R Z4918 u76 76),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2076,Z5412,Z2076,Z2076⟩,⟨(R u24 Z2877 24),(R (R Z6224 u18 18) u82 82),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u24 Z369 24),(R (R (R Z4084 u36 36) u76 76) u100 100),Z7677,(R u24 Z369 24)⟩,⟨Z1304,(R Z5058 u84 84),Z1304,Z1304⟩,⟨Z2219,Z5634,Z2219,Z2219⟩,⟨(R u124 Z3106 124),(R (R Z6727 u70 70) u110 110),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨Z586,Z4458,Z586,Z586⟩,⟨Z1513,Z5191,Z1513,Z1513⟩,⟨Z2478,Z5823,Z2478,Z2478⟩,⟨(R u127 Z3251 127),(R (R (R Z6915 u18 18) u70 70) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4777 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1788 u36 36),(R Z5292 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u124 Z2684 124),(R Z6076 u70 70),(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3467,Z7158,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3810,(R (R Z7269 u18 18) u82 82),(R Z166 u36 36)⟩,⟨Z1174,(R (R Z4938 u76 76) u90 90),Z1174,Z1174⟩,⟨Z2131,Z5489,Z2131,Z2131⟩,⟨(R Z2911 u88 88),(R Z6519 u110 110),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4190 u84 84),Z7753,(R u65 Z434 65)⟩,⟨Z1390,Z5083,Z1390,Z1390⟩,⟨(R u124 Z2271 124),Z5695,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3122 124),(R (R Z6759 u18 18) u82 82),(R u124 Z3122 124),(R u124 Z3122 124)⟩⟩,⟨⟨(R u79 Z658 79),Z4550,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1542,(R (R (R Z5212 u36 36) u84 84) u100 100),Z1542,Z1542⟩,⟨(R u113 Z2527 113),Z5851,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),(R Z7017 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4802,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1899 102),Z5316,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2745 113),Z6127,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3595,(R (R Z7180 u18 18) u82 82),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R (R Z7216 u18 18) u82 82),(R u65 Z19 65)⟩,⟨Z979,(R (R Z4861 u36 36) u100 100),Z979,Z979⟩,⟨Z2004,Z5348,Z2004,Z2004⟩,⟨(R u102 Z2793 102),(R (R Z6182 u18 18) u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z261,Z3879,(R (R (R Z7289 u18 18) u82 82) u110 110),Z261⟩,⟨(R u24 Z1197 24),(R Z4987 u76 76),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2152,(R (R (R Z5544 u36 36) u90 90) u100 100),Z2152,Z2152⟩,⟨Z2984,Z6611,Z2984,Z2984⟩⟩,⟨⟨Z483,Z4270,(R Z7845 u110 110),Z483⟩,⟨Z1478,Z5135,Z1478,Z1478⟩,⟨Z2349,Z5743,Z2349,Z2349⟩,⟨Z3195,Z6842,Z3195,Z3195⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z4718,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1645,(R Z5240 u84 84),Z1645,Z1645⟩,⟨(R u113 Z2568 113),Z5980,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3351,(R (R Z7050 u18 18) u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3704,(R (R Z7233 u18 18) u82 82),(R u1 Z37 1)⟩,⟨Z1064,Z4897,Z1064,Z1064⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5378 u36 36) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z2841 127),(R (R Z6206 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4006,(R Z7479 u110 110),(R u79 Z340 79)⟩,⟨(R Z1283 u90 90),(R Z5032 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2184 u110 110),(R Z5580 u90 90),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6676 u110 110),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4348,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1501,Z5168,Z1501,Z1501⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5775 u36 36) u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3226 u110 110),(R (R (R Z6902 u18 18) u70 70) u82 82),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z750 79),Z4761,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5264 u84 84),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2632 113),(R (R (R Z6034 u18 18) u70 70) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3434,Z7125,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,(R (R Z7251 u18 18) u82 82),(R u65 Z118 65)⟩,⟨Z1111,(R (R (R Z4923 u76 76) u84 84) u90 90),Z1111,Z1111⟩,⟨Z2104,(R (R (R Z5421 u36 36) u90 90) u100 100),Z2104,Z2104⟩,⟨Z2886,(R (R Z6230 u18 18) u82 82),Z2886,Z2886⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4110 u76 76),(R Z7684 u110 110),(R (R Z400 u70 70) u88 88)⟩,⟨Z1341,(R Z5062 u84 84),Z1341,Z1341⟩,⟨Z2237,(R (R Z5653 u36 36) u100 100),Z2237,Z2237⟩,⟨(R u124 Z3110 124),Z6738,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨Z590,(R (R Z4476 u36 36) u100 100),Z590,Z590⟩,⟨Z1517,(R Z5196 u84 84),Z1517,Z1517⟩,⟨(R Z2502 u110 110),Z5829,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨(R u127 Z3255 127),(R Z6971 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4783 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1812 u100 100),(R Z5297 u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2706 49),(R Z6084 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3525,Z7165,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3817,(R (R Z7273 u18 18) u82 82),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1180 u88 88),(R Z4945 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2136,Z5499,Z2136,Z2136⟩,⟨(R u49 Z2920 49),Z6547,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4199 u84 84) u90 90),Z7758,(R u65 Z446 65)⟩,⟨Z1395,(R Z5088 u90 90),Z1395,Z1395⟩,⟨Z2295,(R (R Z5709 u36 36) u100 100),Z2295,Z2295⟩,⟨(R u63 Z3128 63),(R (R Z6763 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z671,(R (R Z4568 u36 36) u100 100),Z671,Z671⟩,⟨(R Z1549 u90 90),(R Z5221 u84 84),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2531 113),Z5859,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),(R (R Z7027 u70 70) u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z917,(R Z4814 u90 90),Z917,Z917⟩,⟨Z1911,Z5323,Z1911,Z1911⟩,⟨Z2762,Z6139,Z2762,Z2762⟩,⟨Z3615,(R (R Z7185 u18 18) u82 82),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R (R Z7220 u18 18) u82 82),(R u65 Z23 65)⟩,⟨(R u24 Z989 24),(R (R Z4865 u36 36) u100 100),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2015,Z5360,Z2015,Z2015⟩,⟨Z2797,(R (R Z6188 u18 18) u82 82),Z2797,Z2797⟩⟩,⟨⟨(R Z272 u38 38),Z3886,Z7320,(R Z272 u38 38)⟩,⟨(R u24 Z1201 24),(R Z5005 u76 76),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2156,(R (R (R Z5548 u36 36) u90 90) u100 100),Z2156,Z2156⟩,⟨(R Z2991 u60 60),Z6631,(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨Z503,(R (R Z4276 u36 36) u100 100),Z503,Z503⟩,⟨Z1482,Z5143,Z1482,Z1482⟩,⟨Z2355,Z5751,Z2355,Z2355⟩,⟨Z3200,Z6873,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4734 u76 76) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1657 u88 88),(R Z5246 u84 84),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2573 113),Z5999,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3359,Z7058,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3726,(R (R Z7237 u18 18) u82 82),(R u1 Z44 1)⟩,⟨Z1074,(R Z4905 u76 76),Z1074,Z1074⟩,⟨(R u102 Z2058 102),Z5398,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z2850 127),(R (R Z6212 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4030,(R Z7648 u110 110),(R u79 Z346 79)⟩,⟨Z1289,(R Z5041 u76 76),Z1289,Z1289⟩,⟨(R Z2188 u110 110),(R (R Z5598 u36 36) u100 100),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u127 Z3057 127),(R Z6691 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4382 u36 36) u90 90) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1505,Z5177,Z1505,Z1505⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5780 u36 36) u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3235 63),(R (R (R Z6907 u18 18) u70 70) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4768 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1755 102),(R (R (R Z5270 u36 36) u84 84) u100 100),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2636 113),(R Z6043 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3454,(R Z7133 u110 110),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R (R Z7255 u18 18) u82 82),(R u65 Z129 65)⟩,⟨(R (R Z1126 u70 70) u88 88),(R (R (R (R Z4927 u36 36) u76 76) u84 84) u100 100),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2110,Z5460,Z2110,Z2110⟩,⟨Z2897,Z6402,Z2897,Z2897⟩⟩,⟨⟨(R Z404 u88 88),Z4128,(R Z7693 u110 110),(R Z404 u88 88)⟩,⟨Z1370,(R Z5068 u84 84),Z1370,Z1370⟩,⟨Z2242,(R (R Z5665 u36 36) u100 100),Z2242,Z2242⟩,⟨(R u124 Z3114 124),Z6747,(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨(R u15 Z622 15),Z4510,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1528,(R Z5201 u84 84),Z1528,Z1528⟩,⟨(R u49 Z2509 49),Z5839,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3259 127),(R (R Z6978 u70 70) u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4787,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1817,(R Z5303 u84 84),Z1817,Z1817⟩,⟨(R u113 Z2727 113),(R Z6096 u70 70),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3564,(R Z7169 u110 110),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z194,Z3842,(R (R Z7277 u18 18) u82 82),Z194⟩,⟨(R u24 Z1185 24),(R (R Z4952 u76 76) u90 90),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2140,(R Z5514 u90 90),Z2140,Z2140⟩,⟨(R u113 Z2943 113),(R Z6555 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4214 u36 36) u84 84) u100 100),(R Z7765 u110 110),(R u65 Z452 65)⟩,⟨Z1400,Z5101,Z1400,Z1400⟩,⟨Z2317,(R (R Z5713 u36 36) u100 100),Z2317,Z2317⟩,⟨(R u127 Z3153 127),Z6806,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z689,(R (R Z4576 u36 36) u100 100),Z689,Z689⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R (R Z5225 u36 36) u84 84) u90 90) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2535 113),Z5867,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7037 u18 18) u82 82),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨Z961,(R Z4820 u90 90),Z961,Z961⟩,⟨(R u102 Z1956 102),(R Z5328 u90 90),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2777 u38 38),Z6147,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3632,(R (R Z7190 u18 18) u82 82),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R (R Z7195 u18 18) u82 82),(R u1 Z4 1)⟩,⟨(R Z966 u84 84),(R (R Z4839 u36 36) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u110 110),(R Z5335 u90 90),(R (R u102 (R Z1974 u70 70) 102) u110 110),(R (R u102 (R Z1974 u70 70) 102) u110 110)⟩,⟨Z2783,Z6159,Z2783,Z2783⟩⟩,⟨⟨(R u1 Z213 1),Z3866,(R (R Z7282 u18 18) u82 82),(R u1 Z213 1)⟩,⟨(R u24 Z1190 24),(R (R Z4968 u76 76) u90 90),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2145,(R Z5535 u90 90),Z2145,Z2145⟩,⟨(R u113 Z2955 113),Z6576,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z472,(R Z4250 u84 84),Z7824,Z472⟩,⟨Z1411,(R Z5110 u90 90),Z1411,Z1411⟩,⟨Z2340,Z5732,Z2340,Z2340⟩,⟨(R u127 Z3165 127),Z6824,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z695,Z4636,Z695,Z695⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5231 u84 84) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2541,Z5930,Z2541,Z2541⟩,⟨Z3317,(R (R Z7043 u18 18) u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,(R (R Z7226 u18 18) u82 82),(R u65 Z28 65)⟩,⟨Z1048,Z4884,Z1048,Z1048⟩,⟨Z2028,Z5369,Z2028,Z2028⟩,⟨(R u63 Z2814 63),(R (R Z6198 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3978,Z7356,(R u15 Z315 15)⟩,⟨Z1259,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1259,Z1259⟩,⟨Z2171,(R Z5568 u90 90),Z2171,Z2171⟩,⟨(R u124 Z3003 124),Z6655,(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨(R Z510 u90 90),Z4302,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1493,(R (R Z5150 u36 36) u100 100),Z1493,Z1493⟩,⟨Z2367,(R (R Z5765 u36 36) u100 100),Z2367,Z2367⟩,⟨Z3212,(R (R (R Z6884 u18 18) u70 70) u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z743 79),(R Z4747 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5254 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6015 u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3380,Z7108,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3742,(R (R Z7242 u18 18) u82 82),Z88⟩,⟨(R u24 Z1080 24),(R Z4914 u76 76),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u102 Z2070 102),Z5404,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2871,(R (R (R Z6220 u18 18) u82 82) u110 110),Z2871,Z2871⟩⟩,⟨⟨(R u24 Z365 24),(R Z4058 u76 76),Z7670,(R u24 Z365 24)⟩,⟨Z1298,(R Z5051 u76 76),Z1298,Z1298⟩,⟨Z2212,(R (R Z5613 u36 36) u100 100),Z2212,Z2212⟩,⟨(R u124 Z3100 124),(R Z6719 u70 70),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z580,(R Z4412 u90 90),Z580,Z580⟩,⟨Z1510,Z5186,Z1510,Z1510⟩,⟨Z2475,Z5818,Z2475,Z2475⟩,⟨(R u127 Z3248 127),(R (R (R Z6912 u18 18) u70 70) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4773 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1783,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1783,Z1783⟩,⟨(R Z2670 u36 36),(R Z6071 u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3463,Z7155,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3794,(R (R Z7263 u18 18) u82 82),(R Z163 u36 36)⟩,⟨Z1167,(R (R Z4934 u76 76) u84 84),Z1167,Z1167⟩,⟨Z2119,(R (R Z5470 u36 36) u100 100),Z2119,Z2119⟩,⟨(R Z2908 u88 88),Z6492,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u1 Z421 1),Z4174,Z7726,(R u1 Z421 1)⟩,⟨Z1382,(R Z5074 u90 90),Z1382,Z1382⟩,⟨(R (R Z2263 u36 36) u60 60),Z5688,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u124 Z3119 124),(R (R Z6753 u18 18) u82 82),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u79 Z648 79),Z4522,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1536,(R Z5207 u84 84),Z1536,Z1536⟩,⟨(R u49 Z2524 49),Z5846,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3266 63),(R Z6986 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z811,Z4796,Z811,Z811⟩,⟨(R Z1894 u38 38),(R Z5313 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2739 113),Z6120,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3589,(R (R Z7176 u18 18) u82 82),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3661,(R (R Z7200 u18 18) u82 82),(R u1 Z8 1)⟩,⟨(R u24 Z976 24),Z4856,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1990,Z5341,Z1990,Z1990⟩,⟨Z2790,(R (R Z6172 u18 18) u82 82),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z238 65),Z3875,(R (R Z7286 u18 18) u82 82),(R u65 Z238 65)⟩,⟨(R u24 Z1194 24),(R (R Z4978 u76 76) u90 90),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2149,(R Z5539 u90 90),Z2149,Z2149⟩,⟨Z2965,Z6604,Z2965,Z2965⟩⟩,⟨⟨Z478,Z4262,Z7836,Z478⟩,⟨Z1452,(R (R Z5117 u36 36) u100 100),Z1452,Z1452⟩,⟨(R Z2344 u110 110),Z5737,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3189,Z6828,Z3189,Z3189⟩⟩,⟨⟨(R Z718 u70 70),Z4698,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u24 Z1617 24),(R Z5236 u84 84),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2546 49),(R (R Z5962 u18 18) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,(R (R Z7047 u18 18) u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3699,(R (R Z7230 u18 18) u82 82),(R u65 Z34 65)⟩,⟨Z1058,Z4890,Z1058,Z1058⟩,⟨Z2039,(R (R Z5375 u36 36) u100 100),Z2039,Z2039⟩,⟨(R u127 Z2834 127),(R (R Z6203 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3986,Z7397,(R u79 Z331 79)⟩,⟨Z1274,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1274,Z1274⟩,⟨Z2178,(R Z5573 u90 90),Z2178,Z2178⟩,⟨(R u63 Z3036 63),Z6667,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4320,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1497,(R (R Z5154 u36 36) u100 100),Z1497,Z1497⟩,⟨Z2401,(R (R Z5771 u36 36) u100 100),Z2401,Z2401⟩,⟨Z3221,(R (R Z6897 u70 70) u110 110),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z747 79),(R Z4754 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5261 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2622 113),Z6028,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3420,Z7118,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R (R Z7246 u18 18) u82 82),(R u65 Z115 65)⟩,⟨(R u24 Z1091 24),(R Z4920 u76 76),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R Z2081 u100 100),Z5414,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u24 Z2878 24),(R (R Z6226 u18 18) u82 82),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4098 u76 76),(R Z7678 u110 110),(R u24 Z372 24)⟩,⟨Z1307,(R (R Z5059 u84 84) u90 90),Z1307,Z1307⟩,⟨Z2224,Z5639,Z2224,Z2224⟩,⟨(R u124 Z3107 124),(R Z6729 u70 70),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨Z587,Z4470,Z587,Z587⟩,⟨Z1514,(R Z5193 u84 84),Z1514,Z1514⟩,⟨Z2479,Z5824,Z2479,Z2479⟩,⟨(R u127 Z3252 127),(R (R (R Z6916 u18 18) u70 70) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4778 u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1789 u36 36),(R Z5293 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6079 u70 70),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3498,(R Z7159 u110 110),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3813,(R (R Z7270 u18 18) u82 82),(R Z167 u36 36)⟩,⟨(R Z1176 u88 88),(R Z4939 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2133,Z5490,Z2133,Z2133⟩,⟨Z2912,Z6535,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z437 65),(R Z4192 u84 84),Z7754,(R u65 Z437 65)⟩,⟨Z1392,Z5084,Z1392,Z1392⟩,⟨(R u124 Z2274 124),Z5702,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3123 124),(R (R (R Z6760 u18 18) u82 82) u110 110),(R u124 Z3123 124),(R u124 Z3123 124)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4558 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1546,(R Z5214 u84 84),Z1546,Z1546⟩,⟨(R u113 Z2528 113),Z5853,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3273 63),(R (R Z7018 u70 70) u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4803 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1900 102),(R (R Z5317 u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2750,Z6131,Z2750,Z2750⟩,⟨Z3596,(R (R Z7181 u18 18) u82 82),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3668,(R (R Z7217 u18 18) u82 82),(R u65 Z20 65)⟩,⟨Z980,(R (R Z4862 u36 36) u100 100),Z980,Z980⟩,⟨Z2006,Z5352,Z2006,Z2006⟩,⟨Z2794,(R (R Z6184 u18 18) u82 82),Z2794,Z2794⟩⟩,⟨⟨(R Z269 u38 38),Z3880,(R (R Z7290 u18 18) u82 82),(R Z269 u38 38)⟩,⟨(R u24 Z1198 24),(R Z4990 u76 76),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2153,(R (R (R Z5545 u36 36) u90 90) u100 100),Z2153,Z2153⟩,⟨(R Z2986 u60 60),Z6612,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z484,(R (R Z4273 u36 36) u100 100),Z7846,Z484⟩,⟨Z1479,Z5137,Z1479,Z1479⟩,⟨Z2351,Z5746,Z2351,Z2351⟩,⟨Z3196,Z6847,Z3196,Z3196⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z4726,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R Z1653 u88 88),(R Z5241 u84 84),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2569 113),Z5991,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3352,(R (R Z7051 u18 18) u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R (R (R Z7234 u18 18) u82 82) u110 110),(R u1 Z39 1)⟩,⟨Z1070,Z4898,Z1070,Z1070⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5379 u36 36) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2846 127),(R (R Z6207 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4010 u36 36) u100 100),(R Z7639 u110 110),(R u79 Z341 79)⟩,⟨(R Z1285 u90 90),(R Z5037 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2185 u110 110),(R Z5581 u90 90),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6679,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4368,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1502,Z5173,Z1502,Z1502⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5776 u36 36) u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3227 u110 110),(R (R (R Z6904 u18 18) u70 70) u82 82),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u79 Z751 79),Z4764,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5265 u84 84),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2633 113),(R (R (R Z6035 u18 18) u70 70) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3437,Z7127,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R (R Z7252 u18 18) u82 82),(R u65 Z126 65)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R Z4924 u76 76) u84 84),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2105,(R Z5428 u90 90),Z2105,Z2105⟩,⟨Z2888,(R (R Z6231 u18 18) u82 82),Z2888,Z2888⟩⟩,⟨⟨(R Z401 u70 70),(R Z4122 u84 84),Z7685,(R Z401 u70 70)⟩,⟨Z1362,(R (R (R Z5063 u36 36) u84 84) u100 100),Z1362,Z1362⟩,⟨Z2238,Z5656,Z2238,Z2238⟩,⟨(R u124 Z3111 124),Z6742,(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨Z591,Z4498,Z591,Z591⟩,⟨Z1518,(R Z5197 u84 84),Z1518,Z1518⟩,⟨(R Z2503 u110 110),Z5831,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u127 Z3256 127),(R Z6972 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4784,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1813 u100 100),(R Z5299 u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2707 49),(R (R Z6087 u70 70) u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3545,Z7166,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3823,(R (R (R Z7274 u18 18) u82 82) u110 110),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1181,(R Z4946 u76 76),Z1181,Z1181⟩,⟨Z2137,Z5503,Z2137,Z2137⟩,⟨(R u49 Z2921 49),Z6548,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4206 u84 84),(R Z7759 u110 110),(R u65 Z447 65)⟩,⟨Z1396,Z5091,Z1396,Z1396⟩,⟨Z2300,(R (R Z5710 u36 36) u100 100),Z2300,Z2300⟩,⟨(R u63 Z3140 63),Z6766,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z678,(R (R Z4571 u36 36) u100 100),Z678,Z678⟩,⟨Z1550,(R (R Z5222 u84 84) u90 90),Z1550,Z1550⟩,⟨(R u113 Z2532 113),Z5861,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3293 127),(R (R Z7031 u70 70) u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z922,(R Z4815 u90 90),Z922,Z922⟩,⟨Z1923,Z5324,Z1923,Z1923⟩,⟨Z2768,Z6140,Z2768,Z2768⟩,⟨Z3616,(R (R Z7186 u18 18) u82 82),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,(R (R Z7222 u18 18) u82 82),(R u65 Z24 65)⟩,⟨Z990,(R (R Z4867 u36 36) u100 100),Z990,Z990⟩,⟨Z2022,Z5362,Z2022,Z2022⟩,⟨(R u102 Z2798 102),(R (R Z6192 u18 18) u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R Z273 u38 38),Z3895,Z7321,(R Z273 u38 38)⟩,⟨(R u24 Z1202 24),(R Z5006 u76 76),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2164,(R (R (R Z5550 u36 36) u90 90) u100 100),Z2164,Z2164⟩,⟨(R u124 Z2992 124),Z6632,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4282,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1483,Z5144,Z1483,Z1483⟩,⟨Z2358,(R (R Z5761 u36 36) u100 100),Z2358,Z2358⟩,⟨Z3201,Z6876,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4737 u76 76) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1659,(R Z5247 u84 84),Z1659,Z1659⟩,⟨(R u113 Z2575 113),Z6003,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3372,Z7062,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3727,(R (R Z7238 u18 18) u82 82),(R u65 Z63 65)⟩,⟨Z1075,(R Z4906 u76 76),Z1075,Z1075⟩,⟨(R u102 Z2059 102),Z5399,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z2852 127),(R (R Z6214 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z349,Z4034,Z7650,Z349⟩,⟨Z1291,(R Z5043 u76 76),Z1291,Z1291⟩,⟨Z2189,Z5601,Z2189,Z2189⟩,⟨(R u127 Z3061 127),(R Z6695 u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4384 u36 36) u90 90) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1506,Z5179,Z1506,Z1506⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5782 u36 36) u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),(R (R (R Z6908 u18 18) u70 70) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4769 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1756 102),(R (R (R Z5271 u36 36) u84 84) u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2645,(R Z6051 u70 70),Z2645,Z2645⟩,⟨Z3456,Z7134,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,(R (R Z7256 u18 18) u82 82),(R u65 Z130 65)⟩,⟨(R (R Z1127 u70 70) u82 82),(R (R Z4929 u76 76) u84 84),(R (R Z1127 u70 70) u82 82),(R (R Z1127 u70 70) u82 82)⟩,⟨Z2112,Z5461,Z2112,Z2112⟩,⟨Z2899,Z6404,Z2899,Z2899⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4142,Z7696,(R (R Z405 u70 70) u88 88)⟩,⟨Z1371,(R Z5069 u84 84),Z1371,Z1371⟩,⟨Z2243,(R (R Z5666 u36 36) u100 100),Z2243,Z2243⟩,⟨(R u124 Z3115 124),(R (R Z6748 u18 18) u82 82),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u15 Z634 15),Z4512,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1529,(R Z5202 u84 84),Z1529,Z1529⟩,⟨(R u49 Z2510 49),Z5840,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3260 127),(R Z6980 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4788,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1871,(R Z5306 u84 84),Z1871,Z1871⟩,⟨(R u113 Z2731 113),(R (R Z6102 u18 18) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3566,Z7170,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3847,(R (R Z7278 u18 18) u82 82),(R u1 Z195 1)⟩,⟨(R u24 Z1186 24),(R Z4955 u76 76),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2141,(R (R (R Z5522 u36 36) u90 90) u100 100),Z2141,Z2141⟩,⟨(R u113 Z2946 113),Z6559,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z455,(R (R (R Z4216 u36 36) u84 84) u100 100),Z7767,Z455⟩,⟨Z1402,(R Z5103 u90 90),Z1402,Z1402⟩,⟨Z2318,(R (R Z5714 u36 36) u100 100),Z2318,Z2318⟩,⟨(R u127 Z3154 127),Z6807,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z690,(R (R Z4578 u36 36) u100 100),Z690,Z690⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5227 u84 84) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2536 113),Z5870,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z7038 u18 18) u82 82),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨Z962,(R Z4822 u90 90),Z962,Z962⟩,⟨(R u102 Z1962 102),(R Z5329 u90 90),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2778 u38 38),Z6148,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3633,(R (R Z7191 u18 18) u82 82),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R (R Z7197 u18 18) u82 82),(R u1 Z5 1)⟩,⟨(R Z967 u84 84),(R (R Z4849 u36 36) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),(R Z5336 u90 90),(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨(R u102 Z2787 102),Z6163,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R (R (R Z7283 u18 18) u82 82) u110 110),(R u65 Z232 65)⟩,⟨(R u24 Z1191 24),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2146,(R Z5536 u90 90),Z2146,Z2146⟩,⟨(R u113 Z2956 113),(R Z6587 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z475,(R Z4252 u84 84),Z7825,Z475⟩,⟨(R u124 Z1427 124),(R Z5111 u90 90),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2341,Z5733,Z2341,Z2341⟩,⟨(R u127 Z3166 127),(R Z6825 u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z697,Z4652,Z697,Z697⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5232 u84 84) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2542 49),(R Z5955 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,(R (R Z7044 u18 18) u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3692,(R (R Z7227 u18 18) u82 82),(R u65 Z30 65)⟩,⟨Z1051,Z4885,Z1051,Z1051⟩,⟨Z2029,Z5370,Z2029,Z2029⟩,⟨(R u63 Z2815 63),(R (R Z6199 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3980,Z7361,(R u15 Z318 15)⟩,⟨Z1260,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1260,Z1260⟩,⟨Z2172,(R Z5569 u90 90),Z2172,Z2172⟩,⟨(R u124 Z3005 124),Z6656,(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4304,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1494,(R (R Z5151 u36 36) u100 100),Z1494,Z1494⟩,⟨(R Z2369 u38 38),(R (R Z5768 u36 36) u100 100),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3214,(R Z6889 u70 70),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z744 79),(R Z4748 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5257 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2608 49),(R Z6016 u110 110),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3412,Z7112,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3745,(R (R Z7243 u18 18) u82 82),(R u1 Z91 1)⟩,⟨Z1084,(R Z4916 u76 76),Z1084,Z1084⟩,⟨(R u102 Z2071 102),Z5408,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u24 Z2872 24),(R (R Z6222 u18 18) u82 82),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z366,(R Z4060 u76 76),Z7671,Z366⟩,⟨Z1300,(R Z5053 u76 76),Z1300,Z1300⟩,⟨Z2217,(R (R Z5614 u36 36) u100 100),Z2217,Z2217⟩,⟨(R u124 Z3101 124),(R Z6720 u70 70),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z581,(R Z4418 u90 90),Z581,Z581⟩,⟨Z1511,Z5187,Z1511,Z1511⟩,⟨Z2476,Z5819,Z2476,Z2476⟩,⟨(R u127 Z3249 127),(R (R (R (R Z6913 u18 18) u70 70) u82 82) u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1786 u36 36),(R Z5285 u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2671 u36 36) u60 60),(R Z6072 u70 70),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,⟨Z3464,Z7156,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3799,(R (R Z7264 u18 18) u82 82),(R Z164 u36 36)⟩,⟨Z1168,(R (R Z4936 u76 76) u84 84),Z1168,Z1168⟩,⟨Z2121,Z5482,Z2121,Z2121⟩,⟨(R Z2909 u88 88),Z6495,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u1 Z424 1),Z4178,(R Z7729 u110 110),(R u1 Z424 1)⟩,⟨Z1388,(R (R Z5078 u36 36) u100 100),Z1388,Z1388⟩,⟨(R (R Z2266 u36 36) u60 60),Z5689,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨(R u124 Z3120 124),(R (R Z6754 u18 18) u82 82),(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u79 Z656 79),Z4534,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1540,(R (R Z5208 u84 84) u90 90),Z1540,Z1540⟩,⟨(R u113 Z2525 113),Z5847,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),(R Z6987 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4798,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1896 u38 38),Z5314,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2743 113),Z6123,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3591,(R (R Z7177 u18 18) u82 82),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3663,(R (R Z7201 u18 18) u82 82),(R u1 Z12 1)⟩,⟨(R u24 Z977 24),Z4858,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2001,(R (R Z5342 u36 36) u100 100),Z2001,Z2001⟩,⟨(R u102 Z2791 102),(R (R Z6174 u18 18) u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3876,(R (R (R Z7287 u18 18) u82 82) u110 110),(R u65 Z239 65)⟩,⟨(R u24 Z1195 24),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2150,(R Z5541 u90 90),Z2150,Z2150⟩,⟨Z2972,Z6607,Z2972,Z2972⟩⟩,⟨⟨Z481,Z4266,(R Z7839 u110 110),Z481⟩,⟨Z1470,Z5127,Z1470,Z1470⟩,⟨(R Z2345 u110 110),Z5739,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3190,Z6832,Z3190,Z3190⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z4700,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1629,(R (R (R Z5237 u36 36) u84 84) u100 100),Z1629,Z1629⟩,⟨(R u49 Z2547 49),(R (R Z5963 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,(R (R Z7048 u18 18) u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3701,(R (R Z7231 u18 18) u82 82),Z35⟩,⟨Z1059,Z4891,Z1059,Z1059⟩,⟨Z2040,(R (R Z5376 u36 36) u100 100),Z2040,Z2040⟩,⟨(R u127 Z2837 127),(R (R Z6204 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z3994 u90 90),Z7411,(R u79 Z334 79)⟩,⟨Z1280,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1280,Z1280⟩,⟨Z2182,(R Z5574 u90 90),Z2182,Z2182⟩,⟨(R u63 Z3037 63),Z6672,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4330 u36 36) u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1499,(R (R Z5156 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5773 u36 36) u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3224 u110 110),(R Z6898 u70 70),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z748 79),Z4757,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1712,(R Z5262 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2623 113),(R Z6031 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3432,Z7121,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R (R Z7247 u18 18) u82 82),(R u65 Z116 65)⟩,⟨(R u24 Z1092 24),(R (R Z4921 u76 76) u84 84),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2083,Z5416,Z2083,Z2083⟩,⟨(R u24 Z2879 24),(R (R Z6227 u18 18) u82 82),(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨Z386,(R Z4100 u76 76),Z7679,Z386⟩,⟨Z1311,(R Z5060 u84 84),Z1311,Z1311⟩,⟨Z2230,Z5640,Z2230,Z2230⟩,⟨(R u124 Z3108 124),(R (R Z6731 u18 18) u82 82),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨Z588,(R (R Z4474 u36 36) u100 100),Z588,Z588⟩,⟨Z1515,(R (R Z5194 u84 84) u90 90),Z1515,Z1515⟩,⟨Z2498,Z5827,Z2498,Z2498⟩,⟨(R u127 Z3253 127),(R Z6939 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4780 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1808,(R Z5294 u84 84),Z1808,Z1808⟩,⟨Z2700,(R Z6080 u70 70),Z2700,Z2700⟩,⟨Z3517,Z7162,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3814,(R (R Z7271 u18 18) u82 82),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1177 u88 88),(R Z4941 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2134,Z5491,Z2134,Z2134⟩,⟨(R u49 Z2914 49),Z6539,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4194 u84 84),(R Z7755 u110 110),(R u65 Z440 65)⟩,⟨Z1393,Z5085,Z1393,Z1393⟩,⟨(R u124 Z2280 124),Z5704,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3124,(R (R Z6761 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4560 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1547 u90 90),(R Z5215 u84 84),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2529 113),Z5856,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3274 63),(R (R Z7023 u70 70) u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4809,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1901 102),Z5320,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2753,Z6132,Z2753,Z2753⟩,⟨Z3613,(R (R Z7183 u18 18) u82 82),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R (R Z7218 u18 18) u82 82),(R u65 Z21 65)⟩,⟨(R u24 Z987 24),(R (R Z4863 u36 36) u100 100),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2009,(R (R Z5353 u36 36) u100 100),Z2009,Z2009⟩,⟨(R u102 Z2795 102),(R (R Z6185 u18 18) u82 82),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3881,(R (R Z7291 u18 18) u82 82),(R Z270 u38 38)⟩,⟨(R u24 Z1199 24),(R Z4998 u76 76),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2154,(R (R (R Z5546 u36 36) u90 90) u100 100),Z2154,Z2154⟩,⟨(R Z2989 u60 60),(R Z6615 u110 110),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨Z485,(R (R Z4274 u36 36) u100 100),(R Z7850 u110 110),Z485⟩,⟨Z1480,(R (R Z5138 u36 36) u100 100),Z1480,Z1480⟩,⟨Z2352,Z5747,Z2352,Z2352⟩,⟨Z3197,Z6864,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z727 15),Z4728,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1654 u88 88),(R Z5243 u84 84),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2570 113),Z5992,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3353,(R (R Z7052 u18 18) u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3718,(R (R Z7235 u18 18) u82 82),(R u1 Z40 1)⟩,⟨Z1071,Z4902,Z1071,Z1071⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5381 u36 36) u100 100),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2847 127),(R (R Z6208 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4012 u36 36) u100 100),Z7641,(R u79 Z343 79)⟩,⟨(R Z1286 u90 90),(R Z5038 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2186,(R Z5583 u90 90),Z2186,Z2186⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6683,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4374 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1503,Z5174,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5778 u36 36) u100 100),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3228 u110 110),(R (R (R Z6905 u18 18) u70 70) u82 82),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u79 Z752 79),Z4765,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1736 u36 36),(R Z5267 u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2634 113),(R (R (R Z6036 u18 18) u70 70) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3451,Z7131,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R (R (R Z7253 u18 18) u82 82) u110 110),(R u65 Z127 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z4925 u76 76) u84 84),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2107,(R (R Z5454 u36 36) u100 100),Z2107,Z2107⟩,⟨Z2891,(R (R Z6232 u18 18) u82 82),Z2891,Z2891⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4124 u84 84),Z7687,(R (R Z402 u70 70) u88 88)⟩,⟨Z1364,(R Z5066 u84 84),Z1364,Z1364⟩,⟨Z2240,Z5659,Z2240,Z2240⟩,⟨(R u124 Z3112 124),(R Z6744 u110 110),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨Z618,Z4502,Z618,Z618⟩,⟨Z1519,(R (R (R Z5198 u36 36) u84 84) u100 100),Z1519,Z1519⟩,⟨(R Z2504 u110 110),Z5834,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u127 Z3257 127),(R Z6975 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4785 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1814 u100 100),(R Z5300 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2717 49),(R Z6091 u70 70),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3551,(R Z7167 u110 110),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3829,(R (R Z7275 u18 18) u82 82),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u24 Z1183 24),(R Z4948 u76 76),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2138,Z5507,Z2138,Z2138⟩,⟨(R u49 Z2932 49),Z6551,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4210 u84 84),Z7762,(R u65 Z449 65)⟩,⟨Z1397,(R (R Z5092 u36 36) u100 100),Z1397,Z1397⟩,⟨Z2304,(R (R Z5711 u36 36) u100 100),Z2304,Z2304⟩,⟨(R u127 Z3151 127),Z6767,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z686,(R (R Z4572 u36 36) u100 100),Z686,Z686⟩,⟨(R Z1551 u90 90),(R (R Z5223 u84 84) u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2533 113),Z5863,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3294 127),(R (R Z7032 u70 70) u110 110),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z940,(R (R (R Z4816 u36 36) u90 90) u100 100),Z940,Z940⟩,⟨(R u102 Z1951 102),Z5326,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2771,Z6143,Z2771,Z2771⟩,⟨Z3618,(R (R Z7187 u18 18) u82 82),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3688,(R (R (R Z7223 u18 18) u82 82) u110 110),(R u65 Z25 65)⟩,⟨Z1023,Z4877,Z1023,Z1023⟩,⟨Z2024,(R (R Z5363 u36 36) u100 100),Z2024,Z2024⟩,⟨(R u102 Z2799 102),(R (R Z6194 u18 18) u82 82),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z300,Z3911,Z7330,Z300⟩,⟨(R u24 Z1203 24),(R Z5008 u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2165,(R Z5559 u90 90),Z2165,Z2165⟩,⟨(R u124 Z2994 124),Z6636,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R Z507 u76 76),Z4294,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1490,Z5145,Z1490,Z1490⟩,⟨Z2360,(R (R Z5762 u36 36) u100 100),Z2360,Z2360⟩,⟨Z3203,(R Z6878 u110 110),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z737 15),(R Z4740 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5248 u36 36) u84 84) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2593 u82 82),Z6008,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3375,Z7066,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3729,(R (R Z7239 u18 18) u82 82),(R u65 Z65 65)⟩,⟨Z1076,(R (R Z4907 u76 76) u90 90),Z1076,Z1076⟩,⟨(R u102 Z2060 102),Z5400,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2855,(R (R Z6215 u18 18) u82 82),Z2855,Z2855⟩⟩,⟨⟨Z353,Z4038,Z7651,Z353⟩,⟨Z1292,(R Z5044 u76 76),Z1292,Z1292⟩,⟨Z2191,Z5604,Z2191,Z2191⟩,⟨(R u127 Z3062 127),(R Z6700 u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z568,(R Z4396 u90 90),Z568,Z568⟩,⟨Z1507,Z5180,Z1507,Z1507⟩,⟨Z2454,(R (R Z5783 u36 36) u100 100),Z2454,Z2454⟩,⟨(R u63 Z3238 63),(R (R (R Z6909 u18 18) u70 70) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4770 u84 84) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1757 102),(R (R (R Z5272 u36 36) u84 84) u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2647,(R Z6059 u70 70),Z2647,Z2647⟩,⟨Z3458,Z7136,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z139,Z3773,(R (R Z7258 u18 18) u82 82),Z139⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R Z4930 u76 76) u84 84),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2113,Z5463,Z2113,Z2113⟩,⟨Z2902,Z6428,Z2902,Z2902⟩⟩,⟨⟨Z406,Z4146,(R Z7714 u110 110),Z406⟩,⟨Z1375,(R Z5070 u84 84),Z1375,Z1375⟩,⟨Z2246,(R (R Z5667 u36 36) u100 100),Z2246,Z2246⟩,⟨(R u124 Z3116 124),(R (R Z6749 u18 18) u82 82),(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4513 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1530,(R Z5203 u84 84),Z1530,Z1530⟩,⟨(R u49 Z2511 49),Z5842,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3261 127),(R Z6981 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4789 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1886,(R Z5307 u84 84),Z1886,Z1886⟩,⟨(R u113 Z2732 113),(R (R Z6103 u18 18) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3572,Z7171,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3848,(R (R (R Z7279 u18 18) u82 82) u110 110),(R u1 Z199 1)⟩,⟨(R u24 Z1187 24),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2142,(R Z5528 u90 90),Z2142,Z2142⟩,⟨(R u113 Z2947 113),Z6563,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z459,(R Z4238 u84 84),(R Z7813 u110 110),Z459⟩,⟨Z1405,(R Z5104 u90 90),Z1405,Z1405⟩,⟨Z2319,(R (R Z5716 u36 36) u100 100),Z2319,Z2319⟩,⟨(R u127 Z3162 127),Z6813,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z691,(R (R Z4580 u36 36) u100 100),Z691,Z691⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5228 u84 84) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2537 113),Z5883,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3298 127),(R (R Z7040 u18 18) u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z963,(R Z4823 u90 90),Z963,Z963⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R (R Z5330 u36 36) u90 90) u100 100),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R Z2779 u38 38),Z6151,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3635,(R (R Z7192 u18 18) u82 82),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R (R (R Z7198 u18 18) u82 82) u110 110),(R u1 Z6 1)⟩,⟨Z969,Z4852,Z969,Z969⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u110 110),(R Z5337 u90 90),(R (R u102 (R Z1976 u70 70) 102) u110 110),(R (R u102 (R Z1976 u70 70) 102) u110 110)⟩,⟨Z2788,Z6168,Z2788,Z2788⟩⟩,⟨⟨(R u65 Z233 65),Z3873,(R (R Z7284 u18 18) u82 82),(R u65 Z233 65)⟩,⟨(R u24 Z1192 24),(R (R Z4975 u76 76) u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2147,(R Z5537 u90 90),Z2147,Z2147⟩,⟨(R u113 Z2958 113),Z6595,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z476,(R Z4258 u90 90),(R Z7829 u110 110),Z476⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5112 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2342 u110 110),Z5734,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3175,Z6826,Z3175,Z3175⟩⟩,⟨⟨Z703,Z4678,Z703,Z703⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5234 u84 84) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2543 49),Z5959,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,(R (R Z7045 u18 18) u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,(R (R Z7228 u18 18) u82 82),(R u65 Z31 65)⟩,⟨Z1052,Z4886,Z1052,Z1052⟩,⟨Z2030,Z5372,Z2030,Z2030⟩,⟨(R u63 Z2824 63),(R (R Z6200 u18 18) u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z3982 u84 84),Z7387,(R u15 Z320 15)⟩,⟨Z1261,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1261,Z1261⟩,⟨Z2176,(R Z5571 u90 90),Z2176,Z2176⟩,⟨Z3008,(R Z6659 u110 110),Z3008,Z3008⟩⟩,⟨⟨Z512,Z4310,Z512,Z512⟩,⟨Z1495,(R (R Z5152 u36 36) u100 100),Z1495,Z1495⟩,⟨(R Z2370 u38 38),(R (R Z5769 u36 36) u100 100),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3216,(R Z6895 u70 70),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z745 79),(R Z4751 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5258 u36 36) u84 84) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),Z6019,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3413,(R Z7114 u110 110),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3746,(R (R (R Z7244 u18 18) u82 82) u110 110),(R u1 Z92 1)⟩,⟨Z1086,(R Z4917 u76 76),Z1086,Z1086⟩,⟨(R u102 Z2072 102),Z5411,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u24 Z2875 24),(R (R Z6223 u18 18) u82 82),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u24 Z367 24),(R (R (R Z4081 u36 36) u76 76) u100 100),(R Z7674 u110 110),(R u24 Z367 24)⟩,⟨Z1301,(R Z5057 u84 84),Z1301,Z1301⟩,⟨Z2218,(R (R Z5616 u36 36) u100 100),Z2218,Z2218⟩,⟨(R u124 Z3105 124),(R Z6726 u70 70),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨Z585,(R (R Z4432 u36 36) u100 100),Z585,Z585⟩,⟨Z1512,Z5189,Z1512,Z1512⟩,⟨Z2477,Z5822,Z2477,Z2477⟩,⟨(R u127 Z3250 127),(R (R (R Z6914 u18 18) u70 70) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4776 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1787 u36 36),(R Z5288 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u124 Z2678 124),(R Z6075 u70 70),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3465,Z7157,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3800,(R (R Z7267 u18 18) u82 82),(R Z165 u36 36)⟩,⟨Z1171,(R Z4937 u76 76),Z1171,Z1171⟩,⟨Z2130,Z5488,Z2130,Z2130⟩,⟨(R Z2910 u88 88),Z6503,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u1 Z426 1),Z4188,Z7748,(R u1 Z426 1)⟩,⟨Z1389,Z5081,Z1389,Z1389⟩,⟨Z2269,Z5692,Z2269,Z2269⟩,⟨(R u124 Z3121 124),(R (R Z6757 u18 18) u82 82),(R u124 Z3121 124),(R u124 Z3121 124)⟩⟩,⟨⟨(R u79 Z657 79),Z4542,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1541,(R Z5211 u84 84),Z1541,Z1541⟩,⟨(R u113 Z2526 113),Z5849,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),(R Z6989 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4799 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1897,Z5315,Z1897,Z1897⟩,⟨(R u113 Z2744 113),Z6124,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3593,(R (R Z7178 u18 18) u82 82),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R (R Z7215 u18 18) u82 82),(R u1 Z18 1)⟩,⟨Z978,(R (R Z4860 u36 36) u100 100),Z978,Z978⟩,⟨Z2002,Z5345,Z2002,Z2002⟩,⟨Z2792,(R (R Z6176 u18 18) u82 82),Z2792,Z2792⟩⟩,⟨⟨(R Z244 u70 70),Z3878,(R (R (R Z7288 u18 18) u82 82) u110 110),(R Z244 u70 70)⟩,⟨(R u24 Z1196 24),(R Z4984 u76 76),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2151,(R (R (R Z5543 u36 36) u90 90) u100 100),Z2151,Z2151⟩,⟨Z2983,Z6608,Z2983,Z2983⟩⟩,⟨⟨Z482,Z4268,Z7841,Z482⟩,⟨Z1471,Z5134,Z1471,Z1471⟩,⟨Z2347,Z5740,Z2347,Z2347⟩,⟨Z3194,(R Z6835 u110 110),Z3194,Z3194⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z4712,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1644,(R Z5239 u84 84),Z1644,Z1644⟩,⟨(R u49 Z2549 49),(R (R Z5964 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3326,(R (R (R Z7049 u18 18) u82 82) u110 110),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3703,(R (R Z7232 u18 18) u82 82),(R u1 Z36 1)⟩,⟨Z1063,Z4894,Z1063,Z1063⟩,⟨Z2050,(R (R Z5377 u36 36) u100 100),Z2050,Z2050⟩,⟨(R u127 Z2840 127),(R (R Z6205 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4002,Z7432,(R u79 Z335 79)⟩,⟨(R Z1282 u90 90),(R (R (R Z5020 u36 36) u76 76) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2183 u110 110),(R Z5577 u90 90),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6675 u110 110),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4332 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1500,Z5167,Z1500,Z1500⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5774 u36 36) u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3225,(R (R (R Z6901 u18 18) u70 70) u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4758 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5263 u84 84),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2624 113),(R Z6032 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3433,Z7123,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R (R Z7250 u18 18) u82 82),(R u65 Z117 65)⟩,⟨Z1096,(R (R Z4922 u76 76) u84 84),Z1096,Z1096⟩,⟨Z2084,(R Z5420 u90 90),Z2084,Z2084⟩,⟨Z2880,(R (R Z6228 u18 18) u82 82),Z2880,Z2880⟩⟩,⟨⟨Z397,(R Z4106 u76 76),(R Z7683 u110 110),Z397⟩,⟨(R Z1314 u18 18),(R Z5061 u84 84),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2236,Z5647,Z2236,Z2236⟩,⟨(R u124 Z3109 124),Z6737,(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨Z589,(R (R Z4475 u36 36) u100 100),Z589,Z589⟩,⟨Z1516,(R Z5195 u84 84),Z1516,Z1516⟩,⟨(R Z2501 u110 110),Z5828,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨(R u127 Z3254 127),(R Z6960 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4781 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1809,(R Z5295 u84 84),Z1809,Z1809⟩,⟨(R u49 Z2705 49),(R Z6083 u70 70),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3524,(R Z7163 u110 110),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3816,(R (R Z7272 u18 18) u82 82),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1179 u88 88),(R (R (R Z4942 u36 36) u76 76) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2135,Z5496,Z2135,Z2135⟩,⟨(R u49 Z2917 49),Z6543,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4197 u84 84) u90 90),Z7756,(R u65 Z441 65)⟩,⟨Z1394,Z5087,Z1394,Z1394⟩,⟨(R (R Z2290 u76 76) u100 100),Z5706,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u63 Z3127 63),(R (R Z6762 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z669,(R (R Z4564 u36 36) u100 100),Z669,Z669⟩,⟨(R Z1548 u90 90),(R Z5218 u84 84),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2530 113),Z5857,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7026 u70 70),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4810,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1906 102),Z5322,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2755,Z6135,Z2755,Z2755⟩,⟨Z3614,(R (R (R Z7184 u18 18) u82 82) u110 110),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3683,(R (R Z7219 u18 18) u82 82),(R u65 Z22 65)⟩,⟨(R u24 Z988 24),(R (R Z4864 u36 36) u100 100),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2010,Z5356,Z2010,Z2010⟩,⟨(R u102 Z2796 102),(R (R Z6186 u18 18) u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z271 u38 38),Z3885,(R (R Z7292 u18 18) u82 82),(R Z271 u38 38)⟩,⟨(R u24 Z1200 24),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2155,(R (R (R Z5547 u36 36) u90 90) u100 100),Z2155,Z2155⟩,⟨Z2990,Z6619,Z2990,Z2990⟩⟩,⟨⟨Z492,(R (R Z4275 u36 36) u100 100),Z492,Z492⟩,⟨Z1481,Z5141,Z1481,Z1481⟩,⟨Z2354,Z5749,Z2354,Z2354⟩,⟨Z3199,(R Z6865 u110 110),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z730 15),(R Z4733 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1656 u88 88),(R Z5244 u84 84),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2572 113),Z5994,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3357,Z7057,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R (R Z7236 u18 18) u82 82),(R u1 Z42 1)⟩,⟨Z1072,(R (R Z4904 u76 76) u84 84),Z1072,Z1072⟩,⟨(R Z2054 u38 38),Z5397,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u127 Z2849 127),(R (R Z6211 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4018,Z7646,(R u79 Z344 79)⟩,⟨Z1287,(R Z5039 u76 76),Z1287,Z1287⟩,⟨(R Z2187 u110 110),(R (R Z5588 u36 36) u100 100),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u127 Z3056 127),Z6688,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4378 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1504,Z5175,Z1504,Z1504⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5779 u36 36) u100 100),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3229 u110 110),(R (R (R Z6906 u18 18) u70 70) u82 82),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u79 Z753 79),Z4767,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1737 u38 38),(R (R (R Z5269 u36 36) u84 84) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2635 113),(R Z6042 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3452,Z7132,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R (R Z7254 u18 18) u82 82),(R u65 Z128 65)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R Z4926 u76 76) u84 84),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2108,Z5457,Z2108,Z2108⟩,⟨Z2896,Z6311,Z2896,Z2896⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4126,Z7692,(R (R Z403 u70 70) u88 88)⟩,⟨Z1369,(R Z5067 u84 84),Z1369,Z1369⟩,⟨Z2241,Z5660,Z2241,Z2241⟩,⟨(R u124 Z3113 124),Z6746,(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R u15 Z621 15),Z4504,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1520,(R Z5200 u84 84),Z1520,Z1520⟩,⟨Z2505,Z5838,Z2505,Z2505⟩,⟨(R u127 Z3258 127),(R Z6977 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4786,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1815 u100 100),(R Z5302 u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2719 49),(R Z6095 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3553,(R Z7168 u110 110),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3830,(R (R Z7276 u18 18) u82 82),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u24 Z1184 24),(R Z4949 u76 76),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2139,(R (R (R Z5511 u36 36) u90 90) u100 100),Z2139,Z2139⟩,⟨(R u113 Z2940 113),Z6552,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4213 u36 36) u84 84) u100 100),(R Z7763 u110 110),(R u65 Z450 65)⟩,⟨Z1399,Z5099,Z1399,Z1399⟩,⟨Z2314,(R (R Z5712 u36 36) u100 100),Z2314,Z2314⟩,⟨(R u127 Z3152 127),Z6776,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z688,(R (R Z4574 u36 36) u100 100),Z688,Z688⟩,⟨(R Z1552 u90 90),(R (R Z5224 u84 84) u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2534 113),Z5865,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7033 u70 70) u110 110),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨Z960,(R Z4819 u90 90),Z960,Z960⟩,⟨(R u102 Z1953 102),(R Z5327 u90 90),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R Z2776 u38 38),Z6144,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3620,(R (R Z7189 u18 18) u82 82),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3689,(R (R Z7224 u18 18) u82 82),(R u65 Z26 65)⟩,⟨Z1025,Z4878,Z1025,Z1025⟩,⟨Z2025,Z5366,Z2025,Z2025⟩,⟨Z2801,(R (R Z6195 u18 18) u82 82),Z2801,Z2801⟩⟩,⟨⟨(R u15 Z308 15),(R Z3919 u90 90),Z7332,(R u15 Z308 15)⟩,⟨Z1235,(R Z5009 u76 76),Z1235,Z1235⟩,⟨Z2166,(R Z5562 u90 90),Z2166,Z2166⟩,⟨Z2997,(R Z6639 u110 110),Z2997,Z2997⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4298,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1491,Z5147,Z1491,Z1491⟩,⟨Z2361,(R (R Z5763 u36 36) u100 100),Z2361,Z2361⟩,⟨Z3208,(R Z6879 u110 110),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5251 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,Z6011,Z2594,Z2594⟩,⟨Z3376,Z7067,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R (R Z7240 u18 18) u82 82),(R u65 Z70 65)⟩,⟨(R u24 Z1078 24),(R Z4910 u76 76),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2065,Z5402,Z2065,Z2065⟩,⟨Z2859,(R (R Z6216 u18 18) u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u24 Z356 24),Z4046,Z7665,(R u24 Z356 24)⟩,⟨Z1294,(R Z5047 u76 76),Z1294,Z1294⟩,⟨Z2198,Z5607,Z2198,Z2198⟩,⟨(R u127 Z3063 127),(R Z6713 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z577,(R Z4406 u90 90),Z577,Z577⟩,⟨Z1508,Z5183,Z1508,Z1508⟩,⟨Z2465,(R (R Z5785 u36 36) u100 100),Z2465,Z2465⟩,⟨(R u63 Z3239 63),(R (R (R Z6910 u18 18) u70 70) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z758,(R Z4771 u84 84),Z758,Z758⟩,⟨(R Z1762 u100 100),(R (R (R Z5273 u36 36) u84 84) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2668 u36 36) u60 60),(R Z6063 u70 70),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3460,Z7152,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3774,(R (R Z7260 u18 18) u82 82),Z141⟩,⟨Z1129,(R (R Z4931 u76 76) u84 84),Z1129,Z1129⟩,⟨Z2115,(R (R Z5466 u36 36) u100 100),Z2115,Z2115⟩,⟨Z2906,Z6448,Z2906,Z2906⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4152 u36 36) u100 100),(R Z7719 u110 110),(R u1 Z414 1)⟩,⟨Z1376,(R Z5072 u84 84),Z1376,Z1376⟩,⟨Z2249,(R (R Z5668 u36 36) u100 100),Z2249,Z2249⟩,⟨(R u124 Z3117 124),(R (R Z6751 u18 18) u82 82),(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4514 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1534,(R Z5204 u84 84),Z1534,Z1534⟩,⟨(R u49 Z2514 49),Z5843,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),(R Z6984 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4792,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1892 u38 38),(R Z5309 u84 84),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2733 113),(R (R Z6104 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3575,(R (R Z7173 u18 18) u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3854,(R (R Z7280 u18 18) u82 82),(R u1 Z200 1)⟩,⟨(R u24 Z1188 24),(R Z4963 u76 76),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2143,(R Z5531 u90 90),Z2143,Z2143⟩,⟨(R u113 Z2952 113),Z6568,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z465,(R Z4242 u84 84),Z7816,Z465⟩,⟨Z1406,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1406,Z1406⟩,⟨Z2338,Z5727,Z2338,Z2338⟩,⟨(R u127 Z3163 127),Z6818,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z692,(R (R Z4588 u36 36) u100 100),Z692,Z692⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5229 u84 84) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2538 113),(R (R Z5886 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3299 127),(R (R Z7041 u18 18) u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z964 u84 84),(R Z4825 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u110 110),(R Z5333 u90 90),(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R u102 (R Z1972 u70 70) 102) u110 110)⟩,⟨Z2781,Z6152,Z2781,Z2781⟩,⟨Z3637,(R (R Z7193 u18 18) u82 82),Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33540 ok33540)
