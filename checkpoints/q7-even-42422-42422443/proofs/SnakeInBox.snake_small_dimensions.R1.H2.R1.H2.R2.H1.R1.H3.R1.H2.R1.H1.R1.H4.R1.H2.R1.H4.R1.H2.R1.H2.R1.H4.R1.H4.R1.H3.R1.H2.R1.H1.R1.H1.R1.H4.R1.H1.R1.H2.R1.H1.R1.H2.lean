import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s25886 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1134992876326453276) (lf 57349) (lf 57349)) (node (lf 90068884532266470469812234) (lf 122606552842276) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327672045589) (lf 11140792358) (lf 64327672045589) (lf 64327672045589)) (lf 1056891)) (node (node (lf 1155085) (lf 119858310889516) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 1099000916571226162) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398294557) (lf 129755526299716) (lf 51133398294557) (lf 51133398294557)) (lf 3227941)) (node (node (lf 954848892909928580) (lf 138551351017536) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1153027620231119008) (lf 93467883945996) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136905372803241) (lf 107758045659196) (lf 136905372803241) (lf 136905372803241)) (lf 3260771)) (node (node (lf 1564833) (lf 954876376337989708) (lf 1564833) (lf 1564833)) (node (lf 59929625468997) (lf 1098959680723976212) (lf 59929625468997) (lf 59929625468997)) (lf 139104933028053) (lf 12214255632))) (node (node (node (lf 2483134469) (lf 95668786282536) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964941) (lf 1004418176765280294) (lf 59926403964941) (lf 59926403964941)) (node (lf 990909030104334484) (lf 11408998442) (lf 990909030104334484) (lf 990909030104334484)) (lf 2023615)) (node (node (lf 774704907278172292) (lf 9298059827641410191404) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 136901614297257) (lf 122610311200828) (lf 136901614297257) (lf 136901614297257)) (node (lf 138553297944732) (lf 15570960488) (lf 138553297944732) (lf 138553297944732)) (lf 3277113)) (node (node (lf 1319061) (lf 136353267253326) (lf 1319061) (lf 1319061)) (node (lf 56630687899719) (lf 8560117989505461846028) (lf 56630687899719) (lf 56630687899719)) (node (lf 13429734148749316948012) (lf 936859786321412164) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3539313)) (node (node (lf 270353) (lf 9150566961834990714964) (lf 270353) (lf 270353)) (node (lf 131405532684431) (lf 1098959680724205588) (lf 131405532684431) (lf 131405532684431)) (lf 66528306077753) (lf 1116998268757737488))) (node (node (node (lf 4764917767) (lf 7379562412976084877352) (lf 4764917767) (lf 4764917767)) (node (lf 11142328850567594852390) (lf 13154902084) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9076798001593970114710) (lf 120958225186866) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249050865)) (node (node (lf 1224996691971784716) (lf 11677564974) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1126004372998078618) (lf 1004423676470984774) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1908901) (lf 134155988795496) (lf 1908901) (lf 1908901)) (lf 3293509)) (node (node (lf 14698373275) (lf 900819986133090358) (lf 14698373275) (lf 14698373275)) (node (lf 57730333745221) (lf 1062963870664851468) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175194287) (lf 1062963874825601098) (lf 16175194287) (lf 16175194287)) (lf 3383707)) (node (node (lf 94569275629700) (lf 1004403881369075724) (lf 94569275629700) (lf 94569275629700)) (node (lf 63228026216531) (lf 120957285662756) (lf 63228026216531) (lf 63228026216531)) (lf 9445854497302812360888) (lf 7084324429206577840156))) (node (node (node (lf 1646761) (lf 9150539916047970631720) (lf 1646761) (lf 1646761)) (node (lf 12483739827) (lf 15839518828) (lf 12483739827) (lf 12483739827)) (node (lf 138003542139091) (lf 13288128572) (lf 138003542139091) (lf 138003542139091)) (lf 3457297)) (node (node (lf 14161240211) (lf 138550679928886) (lf 14161240211) (lf 14161240211)) (node (lf 516151) (lf 122610311200856) (lf 516151) (lf 516151)) (node (lf 57731273269289) (lf 8117477220718175928376) (lf 57731273269289) (lf 57731273269289)) (lf 3424597)) (node (node (lf 121506840682637) (lf 9298086860234290741312) (lf 121506840682637) (lf 121506840682637)) (node (lf 58829979639883) (lf 107762072190996) (lf 58829979639883) (lf 58829979639883)) (node (lf 1153054011731804368) (lf 1099008059235991640) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 900805692213133328)) (node (node (lf 57728185999399) (lf 860280997248581652) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933972369477) (lf 882795692824231972) (lf 48933972369477) (lf 48933972369477)) (lf 68727329366077) (lf 136349911810076)))) (node (node (node (node (lf 155659) (lf 8043744272225569259548) (lf 155659) (lf 155659)) (node (lf 102816082649227) (lf 122609506484260) (lf 102816082649227) (lf 102816082649227)) (node (lf 102762974726248130400632852) (lf 134151559610406) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 14093889000144529899582)) (node (node (lf 24740957921293) (lf 7822239236948668891180) (lf 24740957921293) (lf 24740957921293)) (node (lf 1515577) (lf 1004418177973239864) (lf 1515577) (lf 1515577)) (node (lf 6241820701) (lf 127556637229126) (lf 6241820701) (lf 6241820701)) (lf 3162407)) (node (node (lf 1237139) (lf 117661166649416) (lf 1237139) (lf 1237139)) (node (lf 680003) (lf 107761535320076) (lf 680003) (lf 680003)) (node (lf 7449976939) (lf 1098989367538040892) (lf 7449976939) (lf 7449976939)) (lf 3211625)) (node (node (lf 1564827) (lf 1080980466318344268) (lf 1564827) (lf 1564827)) (node (lf 12249124504285601153092) (lf 8117450179329202356244) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 2023543) (lf 622608))) (node (node (node (lf 4630814725) (lf 102265856147496) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723149) (lf 12819185706) (lf 59927477723149) (lf 59927477723149)) (node (lf 1098999269653250196) (lf 120957688315946) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2105473)) (node (node (lf 3154255887) (lf 1116987273641558060) (lf 3154255887) (lf 3154255887)) (node (lf 16711622825) (lf 1004413780731969604) (lf 16711622825) (lf 16711622825)) (node (lf 1827023) (lf 120960372670546) (lf 1827023) (lf 1827023)) (lf 3522875)) (node (node (lf 3959660571) (lf 136353669906516) (lf 3959660571) (lf 3959660571)) (node (lf 98531217785703672605851654) (lf 1098955282677465100) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177901) (lf 1062963874422947908) (lf 16175177901) (lf 16175177901)) (lf 3309941)) (node (node (lf 1581217) (lf 9150566962934502342742) (lf 1581217) (lf 1581217)) (node (lf 8781650092016033906830) (lf 8707610890496253411364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 113643749955258445950943320) (lf 116553870311440))) (node (node (node (lf 1368199) (lf 900812289551695912) (lf 1368199) (lf 1368199)) (node (lf 131403384971431) (lf 14966931530) (lf 131403384971431) (lf 131403384971431)) (node (lf 66526426882121) (lf 12348522552) (lf 66526426882121) (lf 66526426882121)) (lf 17248952513)) (node (node (lf 149535729000460) (lf 138550143057966) (lf 149535729000460) (lf 149535729000460)) (node (lf 35738222026781) (lf 122609103208522) (lf 35738222026781) (lf 35738222026781)) (node (lf 2007237) (lf 1062947375842787378) (lf 2007237) (lf 2007237)) (lf 3260743)) (node (node (lf 33537319477269) (lf 9298023806540972556346) (lf 33537319477269) (lf 33537319477269)) (node (lf 114912455614661) (lf 1062926485121859596) (lf 114912455614661) (lf 114912455614661)) (node (lf 1657395039200723052) (lf 127557308317784) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 11543085091)) (node (node (lf 88859811120682653817520134) (lf 1004411577950584844) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102158438002440724053245970) (lf 828752495416639524) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1153058410180968632) (lf 9297933718055750565916))) (node (node (node (lf 5033271307) (lf 7379481350381815316524) (lf 5033271307) (lf 5033271307)) (node (lf 1499191) (lf 105015306321970) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 720956) (lf 120410684874907) (lf 120410684874907)) (lf 3195157)) (node (node (lf 1243008891726479364) (lf 116560715481146) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1564855) (lf 1062972122370768988) (lf 1564855) (lf 1564855)) (node (lf 66527500509225) (lf 1044949475108126776) (lf 66527500509225) (lf 66527500509225)) (lf 3359067)) (node (node (lf 990879889489084564) (lf 963880277192048712) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 120410416439435) (lf 115458653700116) (lf 120410416439435) (lf 120410416439435)) (lf 7852679219) (lf 1134992876326060048)) (node (node (lf 101716168335525) (lf 1004410478975811604) (lf 101716168335525) (lf 101716168335525)) (node (lf 64327672045651) (lf 114360215863332) (lf 64327672045651) (lf 64327672045651)) (lf 114852675792889672658288700) (lf 7600923335263932383260)))) (node (node (node (node (lf 1138821) (lf 6420241649148895789096) (lf 1138821) (lf 1138821)) (node (lf 102266125508746) (lf 1062972118612672548) (lf 102266125508746) (lf 102266125508746)) (node (lf 134704470319301) (lf 8707691956389057855526) (lf 134704470319301) (lf 134704470319301)) (lf 2105567)) (node (node (lf 81000834017446539126980612) (lf 7379562415175108132908) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 66524816023593) (lf 1099000916973879352) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718491165) (lf 13556711498) (lf 68725718491165) (lf 68725718491165)) (lf 3309867)) (node (node (lf 12282159251) (lf 14227767372) (lf 12282159251) (lf 12282159251)) (node (lf 11953868503918762827842) (lf 120955675049996) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1941613) (lf 127550328864828) (lf 1941613) (lf 1941613)) (lf 3244397)) (node (node (lf 1826967) (lf 1117010363385823308) (lf 1826967) (lf 1826967)) (node (lf 1504262753983479822) (lf 909808494495481876) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 7986798679) (lf 16643981328))) (node (node (node (lf 1613957) (lf 116559507521576) (lf 1613957) (lf 1613957)) (node (lf 130303739076749) (lf 105014769680426) (lf 130303739076749) (lf 130303739076749)) (node (lf 47834326425623) (lf 882798991359115306) (lf 47834326425623) (lf 47834326425623)) (lf 8658067521)) (node (node (lf 5301723143) (lf 9298113870836938735660) (lf 5301723143) (lf 5301723143)) (node (lf 94905178124558541550665754) (lf 122608700555332) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 193522637144096) (lf 14764703832) (lf 193522637144096) (lf 193522637144096)) (lf 3473729)) (node (node (lf 10537361555) (lf 136353804124246) (lf 10537361555) (lf 10537361555)) (node (lf 963883583378350214) (lf 8117450174931155845132) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1957999) (lf 990899676335767620) (lf 1957999) (lf 1957999)) (lf 3449251)) (node (node (lf 417827) (lf 860268902083624972) (lf 417827) (lf 417827)) (node (lf 131955422773448) (lf 101166076067876) (lf 131955422773448) (lf 131955422773448)) (lf 136905775554793) (lf 1117009263874179088))) (node (node (node (lf 11208417415) (lf 9150485872852442087464) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260750) (lf 14966997074) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8120901705) (lf 13960151096) (lf 8120901705) (lf 8120901705)) (lf 3285391)) (node (node (lf 5570453523) (lf 7822320302841473335342) (lf 5570453523) (lf 5570453523)) (node (lf 68723570860061) (lf 14966980696) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449944167) (lf 1044936275599523896) (lf 7449944167) (lf 7449944167)) (lf 3293515)) (node (node (lf 51131384569869) (lf 7896107289032050409536) (lf 51131384569869) (lf 51131384569869)) (node (lf 15638012103) (lf 90169885884436) (lf 15638012103) (lf 15638012103)) (node (lf 132507192074449) (lf 990907372917162066) (lf 132507192074449) (lf 132507192074449)) (lf 16107044899)) (node (node (lf 819750800968704134) (lf 1004418175020449804) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 120410819158163) (lf 882795691481989156) (lf 120410819158163) (lf 120410819158163)) (lf 8255266907) (lf 102265050841116))) (node (node (node (lf 11476770955) (lf 100067101294636) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407757334) (lf 945860937054306354) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029609626) (lf 16375513148) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3391773)) (node (node (lf 10182981046450943836164) (lf 109964048269376) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11806492703664705601592) (lf 666609714691473420) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282196222757367775272) (lf 990893079266000952) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3408225)) (node (node (lf 270351) (lf 7896161336625625464904) (lf 270351) (lf 270351)) (node (lf 14631395466) (lf 129752305074196) (lf 14631395466) (lf 14631395466)) (lf 2007157) (lf 92364077334544)) (node (node (lf 15637749927) (lf 122605479329812) (lf 15637749927) (lf 15637749927)) (node (lf 51133264076869) (lf 1098968476817227812) (lf 51133264076869) (lf 51133264076869)) (lf 141304224653533) (lf 7822320292945868685340)))) (node (node (node (node (lf 1204363) (lf 774711499985092648) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 1004403883113906214) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510330671253) (lf 114360350081062) (lf 121510330671253) (lf 121510330671253)) (lf 2056415)) (node (node (lf 774704907278172292) (lf 9298023798844391161900) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1405189058732695592) (lf 122609103093820) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 139103053717661) (lf 134153975529546) (lf 139103053717661) (lf 139103053717661)) (lf 3162419)) (node (node (lf 14429905047) (lf 16643981388) (lf 14429905047) (lf 14429905047)) (node (lf 11953868503918561476612) (lf 7231952416195958210572) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 68727060930605) (lf 1062977062656868412) (lf 68727060930605) (lf 68727060930605)) (lf 3375473)) (node (node (lf 2214830097) (lf 9150539936938691559502) (lf 2214830097) (lf 2214830097)) (node (lf 114912858300559) (lf 8560235087493820203028) (lf 114912858300559) (lf 114912858300559)) (lf 16712130743) (lf 1116994970222805008))) (node (node (node (lf 11074183301) (lf 136350717116456) (lf 11074183301) (lf 11074183301)) (node (lf 129753983303820) (lf 12819300408) (lf 129753983303820) (lf 129753983303820)) (node (lf 1108007568553951430) (lf 11945869362) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1056881)) (node (node (lf 11745222791) (lf 100067235512366) (lf 11745222791) (lf 11745222791)) (node (lf 138001260109979) (lf 1004413780866187334) (lf 138001260109979) (lf 138001260109979)) (node (lf 13060808272824844697634) (lf 127558113624156) (lf 13060808272824844697634) (lf 13060808272824844697634)) (lf 3178821)) (node (node (lf 12550627475) (lf 138554572243056) (lf 12550627475) (lf 12550627475)) (node (lf 1646665) (lf 909804096448970764) (lf 1646665) (lf 1646665)) (node (lf 7584210991) (lf 8707854102468317904964) (lf 7584210991) (lf 7584210991)) (lf 3391869)) (node (node (lf 1315073083908046852) (lf 12818939916) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1728595) (lf 111061680865316) (lf 1728595) (lf 1728595)) (lf 141303956283577) (lf 7379454319987958022172))) (node (node (node (lf 1646727) (lf 1116985074618302504) (lf 1646727) (lf 1646727)) (node (lf 11289920813158002606098) (lf 14967079004) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 50033349713947) (lf 127555697705016) (lf 50033349713947) (lf 50033349713947)) (lf 3260685)) (node (node (lf 14161191059) (lf 12214435894) (lf 14161191059) (lf 14161191059)) (node (lf 68723570745373) (lf 122609640079442) (lf 68723570745373) (lf 68723570745373)) (node (lf 1908841) (lf 8117450199120411656248) (lf 1908841) (lf 1908841)) (lf 3440975)) (node (node (lf 121506572230805) (lf 963875879145537600) (lf 121506572230805) (lf 121506572230805)) (node (lf 1044949476249747652) (lf 93468420816916) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9445818464107210014928) (lf 1044956066809086040) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 756690501989793808)) (node (node (lf 100067236438150) (lf 1062954524816015372) (lf 100067236438150) (lf 100067236438150)) (node (lf 119860996235410) (lf 1044925280483246116) (lf 119860996235410) (lf 119860996235410)) (lf 16846119099) (lf 116558702215196))) (node (node (node (lf 11476885643) (lf 11543347244) (lf 11476885643) (lf 11476885643)) (node (lf 135802102669491) (lf 990896933328093234) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241869901) (lf 115461874925636) (lf 6241869901) (lf 6241869901)) (lf 3359007)) (node (node (lf 117108525670547) (lf 117660629778496) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115624272032) (lf 6789140486433576091660) (lf 106115624272032) (lf 106115624272032)) (node (lf 16175145129) (lf 8707908139066776682552) (lf 16175145129) (lf 16175145129)) (lf 3514795)) (node (node (lf 10551816850932691550222) (lf 9150548940839411433544) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 42336231399437) (lf 882786895388966932) (lf 42336231399437) (lf 42336231399437)) (lf 1675405039932162132) (lf 94563100622864)) (node (node (lf 1044936279962468516) (lf 1004393987374891044) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933972254741) (lf 11140562982) (lf 48933972254741) (lf 48933972254741)) (lf 1153060609606975708) (lf 954848888547278876))))) (node (node (node (node (node (lf 90117) (lf 9150512887853136592924) (lf 90117) (lf 90117)) (node (lf 102816082665643) (lf 1004410480049553444) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327135043605) (lf 120957419880486) (lf 64327135043605) (lf 64327135043605)) (lf 1056879)) (node (node (lf 42332338626571) (lf 131952938975276) (lf 42332338626571) (lf 42332338626571)) (node (lf 9076653869361651925142) (lf 1004411580903374904) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605853) (lf 134153572876356) (lf 68725718605853) (lf 68725718605853)) (lf 3260709)) (node (node (lf 1237015) (lf 13422395464) (lf 1237015) (lf 1237015)) (node (lf 565315) (lf 97865930522636) (lf 565315) (lf 565315)) (node (lf 132506789159081) (lf 1098986069003108412) (lf 132506789159081) (lf 132506789159081)) (lf 3309923)) (node (node (lf 1826977) (lf 1135020364117164108) (lf 1826977) (lf 1826977)) (node (lf 51132458639373) (lf 7305793440084505690132) (lf 51132458639373) (lf 51132458639373)) (lf 16712114389) (lf 12482723856))) (node (node (node (lf 4630618117) (lf 7379481348182792060968) (lf 4630618117) (lf 4630618117)) (node (lf 33538124849165) (lf 122606687289382) (lf 33538124849165) (lf 33538124849165)) (node (lf 1098999269653364884) (lf 107763548586026) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1958111)) (node (node (lf 94568470126724) (lf 927836086473424940) (lf 94568470126724) (lf 94568470126724)) (node (lf 16711622839) (lf 134153237332028) (lf 16711622839) (lf 16711622839)) (node (lf 138553297895580) (lf 15839395948) (lf 138553297895580) (lf 138553297895580)) (lf 3326265)) (node (node (lf 1515669) (lf 117661971955796) (lf 1515669) (lf 1515669)) (node (lf 47833655336967) (lf 8707691942095406694412) (lf 47833655336967) (lf 47833655336967)) (node (lf 13429788191944845393964) (lf 909834882774548548) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3178869)) (node (node (lf 532513) (lf 9150666041026793046100) (lf 532513) (lf 532513)) (node (lf 8781650092566125297862) (lf 8560280123490093989908) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 66528305946681) (lf 1135012667535654928))) (node (node (node (lf 4765048839) (lf 864783492532666408) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 14966882372) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5973401685) (lf 127555295051826) (lf 5973401685) (lf 5973401685)) (lf 17249050817)) (node (node (lf 149534722342924) (lf 116559910174766) (lf 149534722342924) (lf 149534722342924)) (node (lf 1126004372998013082) (lf 1099000917913403462) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2007277) (lf 134156257230956) (lf 2007277) (lf 2007277)) (lf 3342661)) (node (node (lf 8043618171440365453450) (lf 1116992771199696950) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12101532535098123534404) (lf 8560235083095773691916) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16040714415) (lf 1062960569982320714) (lf 16040714415) (lf 16040714415)) (lf 3506559)) (node (node (lf 1368103) (lf 105012756185100) (lf 1368103) (lf 1368103)) (node (lf 50033618214931) (lf 127554355527716) (lf 50033618214931) (lf 50033618214931)) (lf 1153058410315284664) (lf 7379472334386467536924))) (node (node (node (lf 109962438164612) (lf 9298113868637915480104) (lf 109962438164612) (lf 109962438164612)) (node (lf 12215279762) (lf 16376127604) (lf 12215279762) (lf 12215279762)) (node (lf 121510733439131) (lf 13556596796) (lf 121510733439131) (lf 121510733439131)) (lf 3490065)) (node (node (lf 14161436819) (lf 105565599039546) (lf 14161436819) (lf 14161436819)) (node (lf 516143) (lf 129757338239064) (lf 516143) (lf 516143)) (node (lf 66528037642313) (lf 8560199078488010473528) (lf 66528037642313) (lf 66528037642313)) (lf 3408215)) (node (node (lf 121506572181645) (lf 9150539929242110165056) (lf 121506572181645) (lf 121506572181645)) (node (lf 99740291179273090748661770) (lf 108861583835156) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1153054011597586640) (lf 8707908158857985982556) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 85767007469584)) (node (node (lf 57728185999397) (lf 12819005460) (lf 57728185999397) (lf 57728185999397)) (node (lf 64327403610195) (lf 8560172045895129923620) (lf 64327403610195) (lf 64327403610195)) (lf 68727329235005) (lf 138548935098396)))) (node (node (node (node (lf 286739) (lf 9150566931048665137180) (lf 286739) (lf 286739)) (node (lf 837765199746654346) (lf 1004418176631062564) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 121510330785989) (lf 828753594928267302) (lf 121510330785989) (lf 121510330785989)) (lf 2105595)) (node (node (lf 42333143965709) (lf 7084387488397454164012) (lf 42333143965709) (lf 42333143965709)) (node (lf 35737953558569) (lf 122607895248952) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389369933) (lf 129755660517446) (lf 8389369933) (lf 8389369933)) (lf 3424553)) (node (node (lf 1237127) (lf 131954818023496) (lf 1237127) (lf 1237127)) (node (lf 1613893) (lf 111060070252556) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 127557308317756) (lf 7315742795) (lf 7315742795)) (lf 3309929)) (node (node (lf 1826971) (lf 1117009263874179148) (lf 1826971) (lf 1826971)) (node (lf 12249052438445024641036) (lf 8560172037099036901396) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 8121147507) (lf 14227767312))) (node (node (node (lf 1155205) (lf 105564391079976) (lf 1155205) (lf 1155205)) (node (lf 95119232770189) (lf 14966669354) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761367) (lf 127554758180906) (lf 1761367) (lf 1761367)) (lf 8658067577)) (node (node (lf 5301739535) (lf 1135001672419475500) (lf 5301739535) (lf 5301739535)) (node (lf 1116998273120780456) (lf 114362363183167) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 193520221224992) (lf 127557442535506) (lf 193520221224992) (lf 193520221224992)) (lf 3350935)) (node (node (lf 6107144219) (lf 138552693194836) (lf 6107144219) (lf 6107144219)) (node (lf 98531217821732469624815622) (lf 7453367388276404027404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091565) (lf 945863679793578052) (lf 139104396091565) (lf 139104396091565)) (lf 3342709)) (node (node (lf 303139) (lf 9298276025712291807322) (lf 303139) (lf 303139)) (node (lf 132505178595529) (lf 93469494558756) (lf 132505178595529) (lf 132505178595529)) (lf 113643749955258445950943288) (lf 138546787221520))) (node (node (node (lf 1630343) (lf 7822320299542938452008) (lf 1630343) (lf 1630343)) (node (lf 131403384971407) (lf 1704127) (lf 131403384971407) (lf 131403384971407)) (node (lf 5973385289) (lf 107764488110136) (lf 5973385289) (lf 5973385289)) (lf 3162371)) (node (node (lf 1204243) (lf 7600896323561772761134) (lf 1204243) (lf 1204243)) (node (lf 68723839311931) (lf 1004423676739420234) (lf 68723839311931) (lf 68723839311931)) (node (lf 2007205) (lf 8560280139982768406578) (lf 2007205) (lf 2007205)) (lf 3424585)) (node (node (lf 33537050976269) (lf 9298239979323086733370) (lf 33537050976269) (lf 33537050976269)) (node (lf 13490512069) (lf 8560280119092047478796) (lf 13490512069) (lf 13490512069)) (node (lf 1657395039200723048) (lf 134154378182744) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 11543273516)) (node (node (lf 100617059377319) (lf 909832137485139980) (lf 100617059377319) (lf 100617059377319)) (node (lf 102158438020455122562727954) (lf 7231952429390097743908) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8389615723) (lf 95667980976156))) (node (node (node (lf 5033517067) (lf 783720898263105580) (lf 5033517067) (lf 5033517067)) (node (lf 31339772796967) (lf 122607492366386) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407790235) (lf 14764703804) (lf 138003407790235) (lf 138003407790235)) (lf 3277077)) (node (node (lf 10182981046450943836164) (lf 131953878499386) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564847) (lf 1099000919389798492) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860044872) (lf 1062963873617641528) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3391835)) (node (node (lf 990879889489084556) (lf 1080973869248512072) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14631420107) (lf 9932832788) (lf 14631420107) (lf 14631420107)) (lf 7986896979) (lf 774711497837576208)) (node (node (lf 11342766245) (lf 1004411578487455764) (lf 11342766245) (lf 11342766245)) (node (lf 64327135158341) (lf 945846087607533604) (lf 64327135158341) (lf 64327135158341)) (lf 114852675792889672121417788) (lf 7822284264148849655836)))) (node (node (node (node (lf 1204357) (lf 94569274638376) (lf 1204357) (lf 1204357)) (node (lf 102266259726474) (lf 1099000915631702052) (lf 102266259726474) (lf 102266259726474)) (node (lf 117112149942421) (lf 1044926379994873894) (lf 117112149942421) (lf 117112149942421)) (lf 2105535)) (node (node (lf 81000834017453136196747268) (lf 864785691555921964) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1405158271937331240) (lf 122608700391484) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 139103053766869) (lf 120959835799626) (lf 139103053766869) (lf 139103053766869)) (lf 3359023)) (node (node (lf 14429642899) (lf 14362001484) (lf 14429642899) (lf 14429642899)) (node (lf 97926090784102505085681668) (lf 127552744914956) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 68727060930667) (lf 134148203937852) (lf 68727060930667) (lf 68727060930667)) (lf 3260781)) (node (node (lf 1564815) (lf 1117012562409111628) (lf 1564815) (lf 1564815)) (node (lf 1504262753983447054) (lf 114359142121492) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 7986798647) (lf 16912449552))) (node (node (node (lf 10000375941) (lf 117659019165736) (lf 10000375941) (lf 10000375941)) (node (lf 95119165653132) (lf 1098983323848310826) (lf 95119165653132) (lf 95119165653132)) (node (lf 12618104419557713788950) (lf 8560235099588448108586) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 8658034801)) (node (node (lf 5301985295) (lf 9150548925446248644652) (lf 5301985295) (lf 5301985295)) (node (lf 94905178124558541550600218) (lf 1004423676336767044) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876647) (lf 15570108504) (lf 876647) (lf 876647)) (lf 3506497)) (node (node (lf 10537361547) (lf 136354072559706) (lf 10537361547) (lf 10537361547)) (node (lf 113263121064070) (lf 8560172032700990390284) (lf 113263121064070) (lf 113263121064070)) (node (lf 7584211051) (lf 1062957271447437380) (lf 7584211051) (lf 7584211051)) (lf 3539321)) (node (node (lf 1351717) (lf 1004392886252634124) (lf 1351717) (lf 1351717)) (node (lf 16107839694) (lf 11006345252) (lf 16107839694) (lf 16107839694)) (lf 136905775554745) (lf 1135023662652096528))) (node (node (node (lf 13355901063) (lf 9298059825442386935848) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664227982) (lf 1564760) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12691900403601495457864) (lf 115461069619256) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3318163)) (node (node (lf 10134659219) (lf 102266795671606) (lf 10134659219) (lf 10134659219)) (node (lf 35738221912093) (lf 129757339058284) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047274567) (lf 1098979471933276216) (lf 7047274567) (lf 7047274567)) (lf 3391821)) (node (node (lf 85837127663781805736280084) (lf 9150485886046581620800) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14027399365) (lf 6789140490831622602772) (lf 14027399365) (lf 14027399365)) (node (lf 132507057856721) (lf 1098993765584666706) (lf 132507057856721) (lf 132507057856721)) (lf 16107044931)) (node (node (lf 100067236446375) (lf 105012756414476) (lf 100067236446375) (lf 100067236446375)) (node (lf 119861130461395) (lf 909817289648865316) (lf 119861130461395) (lf 119861130461395)) (lf 8255135803) (lf 105563585773596))) (node (node (node (lf 13624254603) (lf 102266124582956) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730988573316399126) (lf 1004418177570586674) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956382669815962) (lf 108864805060676) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3473693)) (node (node (lf 1243039678521843716) (lf 12885524544) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 96718788228421268288241696) (lf 666609716570521612) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196226605859799080) (lf 8560280143281303289912) (lf 13282196226605859799080) (lf 13282196226605859799080)) (lf 3440993)) (node (node (lf 221207) (lf 8855392028460266979400) (lf 221207) (lf 221207)) (node (lf 119860593516682) (lf 134150351650836) (lf 119860593516682) (lf 119860593516682)) (lf 68727597867123) (lf 11543085072)) (node (node (lf 12416524453) (lf 1004423673115541524) (lf 12416524453) (lf 12416524453)) (node (lf 64327672078421) (lf 8707908128071660404772) (lf 64327672078421) (lf 64327672078421)) (lf 139104664527069) (lf 7896107269240841109532)))) (node (node (node (node (lf 80273610948740) (lf 7822194198753371848744) (lf 80273610948740) (lf 80273610948740)) (node (lf 59926403964965) (lf 122606687060006) (lf 59926403964965) (lf 59926403964965)) (node (lf 134705007206549) (lf 8707908129171172032550) (lf 134705007206549) (lf 134705007206549)) (lf 2056383)) (node (node (lf 85771370446980) (lf 900814488574951468) (lf 85771370446980) (lf 85771370446980)) (node (lf 106115288719529) (lf 122609640030268) (lf 106115288719529) (lf 106115288719529)) (node (lf 138553297944788) (lf 14094565458) (lf 138553297944788) (lf 138553297944788)) (lf 3227955)) (node (node (lf 1237141) (lf 16912449612) (lf 1237141) (lf 1237141)) (node (lf 116561655931012) (lf 7453313345080875483148) (lf 116561655931012) (lf 116561655931012)) (node (lf 62129722466349) (lf 1099005860212703292) (lf 62129722466349) (lf 62129722466349)) (lf 3457393)) (node (node (lf 4362346525) (lf 9298113889528636407886) (lf 4362346525) (lf 4362346525)) (node (lf 131405666967751) (lf 990873288056700948) (lf 131405666967751) (lf 131405666967751)) (lf 16577650871) (lf 1135009369000722448))) (node (node (node (lf 13221666949) (lf 138549740404776) (lf 13221666949) (lf 13221666949)) (node (lf 129753983254668) (lf 14966784056) (lf 129753983254668) (lf 129753983254668)) (node (lf 999917328870719638) (lf 107764085456946) (lf 999917328870719638) (lf 999917328870719638)) (lf 8657969217)) (node (node (lf 13892706439) (lf 102266258800686) (lf 13892706439) (lf 13892706439)) (node (lf 138001260044443) (lf 122609506762822) (lf 138001260044443) (lf 138001260044443)) (node (lf 1941737) (lf 129757136912476) (lf 1941737) (lf 1941737)) (lf 3195205)) (node (node (lf 14698111123) (lf 138555109113976) (lf 14698111123) (lf 14698111123)) (node (lf 48933166964805) (lf 8117477196528920117260) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927727) (lf 9003002007648207601732) (lf 7449927727) (lf 7449927727)) (lf 3416479)) (node (node (lf 1315075282931302404) (lf 14966423564) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 50033618231379) (lf 13959987236) (lf 50033618231379) (lf 50033618231379)) (lf 136905641238713) (lf 756690504405811228))) (node (node (node (lf 13490266247) (lf 1134999473396219944) (lf 13490266247) (lf 13490266247)) (node (lf 11289920815357025861650) (lf 15570821224) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12765696388745191374874) (lf 129754720993336) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3293453)) (node (node (lf 12013723795) (lf 116560447045686) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 1004423677276291154) (lf 1564735) (lf 1564735)) (node (lf 66528037642343) (lf 8560172056890246201400) (lf 66528037642343) (lf 66528037642343)) (lf 3162451)) (node (node (lf 121506572230797) (lf 981890277923455040) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663051) (lf 97866467393556) (lf 1663051) (lf 1663051)) (node (lf 1153054011731837160) (lf 1062970465587003480) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 10469212176)) (node (node (lf 1384489) (lf 1098983321835044876) (lf 1384489) (lf 1384489)) (node (lf 119861130453138) (lf 1062939679261163556) (lf 119861130453138) (lf 119861130453138)) (lf 138555311210682) (lf 117658213859356))) (node (node (node (lf 13624369291) (lf 113261241024556) (lf 13624369291) (lf 13624369291)) (node (lf 101717107859607) (lf 1004423675128807474) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369947) (lf 13154058308) (lf 8389369947) (lf 8389369947)) (lf 3522847)) (node (node (lf 10537312389) (lf 119859653066816) (lf 10537312389) (lf 10537312389)) (node (lf 140750441922744) (lf 738667308729532428) (lf 140750441922744) (lf 140750441922744)) (node (lf 16712016073) (lf 9003056044246666379320) (lf 16712016073) (lf 16712016073)) (lf 3539297)) (node (node (lf 1319067) (lf 9298122893429356281928) (lf 1319067) (lf 1319067)) (node (lf 59929625469003) (lf 909808493555843092) (lf 59929625469003) (lf 59929625469003)) (lf 1675407238955417684) (lf 927836086473162768)) (node (node (lf 1400875) (lf 12819136548) (lf 1400875) (lf 1400875)) (node (lf 64327403610133) (lf 107763280150566) (lf 64327403610133) (lf 64327403610133)) (lf 1153060609606910172) (lf 963856087936237596))))) (node (node (node (node (node (lf 155653) (lf 7896161312436369653788) (lf 155653) (lf 155653)) (node (lf 96218878664843) (lf 1004411579561197604) (lf 96218878664843) (lf 96218878664843)) (node (lf 102762974726248130400632900) (lf 127554489745446) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1007727)) (node (node (lf 15944059559941) (lf 136350985551916) (lf 15944059559941) (lf 15944059559941)) (node (lf 9076653869361651826838) (lf 1004413779926663224) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820749) (lf 13960265798) (lf 6241820749) (lf 6241820749)) (lf 3309861)) (node (node (lf 5838659591) (lf 113263120072776) (lf 5838659591) (lf 5838659591)) (node (lf 581699) (lf 101164465455116) (lf 581699) (lf 581699)) (node (lf 136904835670185) (lf 114362497417276) (lf 136904835670185) (lf 136904835670185)) (lf 3342691)) (node (node (lf 1269911) (lf 963886874261880908) (lf 1269911) (lf 1269911)) (node (lf 59928551661581) (lf 7748515297854340235284) (lf 59928551661581) (lf 59928551661581)) (lf 16980549845) (lf 12885426192))) (node (node (node (lf 2483200005) (lf 783718699239850024) (lf 2483200005) (lf 2483200005)) (node (lf 59927477723173) (lf 1004423674323501094) (lf 59927477723173) (lf 59927477723173)) (node (lf 1098995421161226388) (lf 13960036394) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1958079)) (node (node (lf 1171471) (lf 954857684640301100) (lf 1171471) (lf 1171471)) (node (lf 12953526441) (lf 134155384815676) (lf 12953526441) (lf 12953526441)) (node (lf 1827035) (lf 16376266868) (lf 1827035) (lf 1827035)) (lf 3359035)) (node (node (lf 1515681) (lf 119860995244116) (lf 1515681) (lf 1515681)) (node (lf 47834057990151) (lf 990868890009960460) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788193594314162220) (lf 8117477227315245695044) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 3195253)) (node (node (lf 1319069) (lf 9298239993616737894484) (lf 1319069) (lf 1319069)) (node (lf 8781650092566125297806) (lf 91270471270436) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 70926621024345) (lf 109956263641104))) (node (node (node (lf 1171591) (lf 7822284270745919422504) (lf 1171591) (lf 1171591)) (node (lf 11142328850567594819598) (lf 14966898758) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5973401673) (lf 129754318340146) (lf 5973401673) (lf 5973401673)) (lf 17249018097)) (node (node (lf 1224996691971784716) (lf 131953073193006) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9224227823600260169882) (lf 122609506795594) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1941701) (lf 882803389405626418) (lf 1941701) (lf 1941701)) (lf 3162439)) (node (node (lf 1286173) (lf 9298276005921082507318) (lf 1286173) (lf 1286173)) (node (lf 1477229061188665412) (lf 990868890010189836) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1974385) (lf 8707854105766852788298) (lf 1974385) (lf 1974385)) (lf 11274616867)) (node (node (lf 30239724216359) (lf 882810539720867852) (lf 30239724216359) (lf 30239724216359)) (node (lf 102158438020456222141603906) (lf 129753378816036) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 1121531563521933496) (lf 8043555121041219354652))) (node (node (node (lf 1138699) (lf 9150548923247225389096) (lf 1138699) (lf 1138699)) (node (lf 12483715218) (lf 16376389748) (lf 12483715218) (lf 12483715218)) (node (lf 138003542139083) (lf 1703996) (lf 138003542139083) (lf 138003542139083)) (lf 3522833)) (node (node (lf 7748434236364146507923) (lf 109963645616186) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581247) (lf 134155384815704) (lf 1581247) (lf 1581247)) (node (lf 66528037642281) (lf 8707773031077955321912) (lf 66528037642281) (lf 66528037642281)) (lf 3424599)) (node (node (lf 720662262378037388) (lf 9298113881832055013440) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 99740291233316286277107722) (lf 111060607123476) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8255348851) (lf 9003056064037875679324) (lf 8255348851) (lf 8255348851)) (lf 954848888546885648)) (node (node (lf 1333122668064743462) (lf 14966489108) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 48933972369429) (lf 891802892078989348) (lf 48933972369429) (lf 48933972369429)) (lf 68726792364093) (lf 7379562406379015110684)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9298140883638609985564) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102266259734699) (lf 122606553071652) (lf 102266259734699) (lf 102266259734699)) (node (lf 134705007206611) (lf 7231952430489609371686) (lf 134705007206611) (lf 134705007206611)) (lf 2105591)) (node (node (lf 42334217707533) (lf 837764093791649836) (lf 42334217707533) (lf 42334217707533)) (node (lf 66524816023607) (lf 1004423675531460664) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241755165) (lf 13960298570) (lf 6241755165) (lf 6241755165)) (lf 3162411)) (node (node (lf 1499287) (lf 138551887888456) (lf 1499287) (lf 1499287)) (node (lf 46734412161093) (lf 13959790604) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315742763) (lf 115454627168316) (lf 7315742763) (lf 7315742763)) (lf 3178861)) (node (node (lf 1237135) (lf 1135023662652096588) (lf 1237135) (lf 1237135)) (node (lf 12249124504285601103884) (lf 891794095985967124) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 8121147479) (lf 14362001424))) (node (node (node (lf 1220741) (lf 109962437656616) (lf 1220741) (lf 1220741)) (node (lf 130303739125925) (lf 1004410480452206634) (lf 130303739125925) (lf 130303739125925)) (node (lf 48934106587207) (lf 129753781469226) (lf 48934106587207) (lf 48934106587207)) (lf 8658067569)) (node (node (lf 3154239499) (lf 7896161321232462676012) (lf 3154239499) (lf 3154239499)) (node (lf 1531963) (lf 122609506746436) (lf 1531963) (lf 1531963)) (node (lf 1585337443753328672) (lf 129756465823826) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3375425)) (node (node (lf 6107127819) (lf 119861129461846) (lf 6107127819) (lf 6107127819)) (node (lf 118211393167559) (lf 936856484028383244) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980484269) (lf 8117513256112264724548) (lf 16980484269) (lf 16980484269)) (lf 3252619)) (node (node (lf 319523) (lf 1826879) (lf 319523) (lf 319523)) (node (lf 131955422773448) (lf 765702100633337892) (lf 131955422773448) (lf 131955422773448)) (lf 113643749955258445950812216) (lf 963886874261880848))) (node (node (node (lf 11208351879) (lf 7896107275837910876200) (lf 11208351879) (lf 11208351879)) (node (lf 855780147877691534) (lf 1827024) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8120901717) (lf 108863999754296) (lf 8120901717) (lf 8120901717)) (lf 3187075)) (node (node (lf 3422724115) (lf 9297996778346138517550) (lf 3422724115) (lf 3422724115)) (node (lf 33539064438813) (lf 1099000918181838922) (lf 33539064438813) (lf 33539064438813)) (node (lf 1613989) (lf 101160975827000) (lf 1613989) (lf 1613989)) (lf 3162443)) (node (node (lf 51129237020685) (lf 900825483691229248) (lf 51129237020685) (lf 51129237020685)) (node (lf 128107132035271) (lf 8707854071681992327180) (lf 128107132035271) (lf 128107132035271)) (node (lf 1657395039200706664) (lf 1044956073788506204) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 94563100622883)) (node (node (lf 96218610196615) (lf 122609506287628) (lf 96218610196615) (lf 96218610196615)) (node (lf 120410953392339) (lf 7453313358275015016484) (lf 120410953392339) (lf 120410953392339)) (lf 8389615707) (lf 7600842270470639566876))) (node (node (node (lf 9597722763) (lf 7822203208151649861676) (lf 9597722763) (lf 9597722763)) (node (lf 30239992635415) (lf 1004410480989077554) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675210) (lf 15570108476) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293461)) (node (node (lf 1243039678521843730) (lf 136351925076026) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 1581121) (lf 1099005865245966440) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860044840) (lf 1098992670636671032) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3318163)) (node (node (lf 990878240020267148) (lf 1117002666804346952) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 119860593516682) (lf 120956211920916) (lf 119860593516682) (lf 119860593516682)) (lf 8255332435) (lf 11274616848)) (node (node (lf 12416524455) (lf 1004413777510744084) (lf 12416524455) (lf 12416524455)) (node (lf 46734814781461) (lf 1044925280483475492) (lf 46734814781461) (lf 46734814781461)) (lf 139105067245789) (lf 9150449837458353291292)))) (node (node (node (node (lf 1138823) (lf 6862963506918730334248) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 12819152934) (lf 1417261) (lf 1417261)) (node (lf 134704470319253) (lf 7305793449980110340134) (lf 134704470319253) (lf 134704470319253)) (lf 2056439)) (node (node (lf 95118293049483) (lf 7822284272944942678060) (lf 95118293049483) (lf 95118293049483)) (node (lf 1405189058732695606) (lf 108864469516348) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 121510733455517) (lf 127556905664586) (lf 121510733455517) (lf 121510733455517)) (lf 3408175)) (node (node (lf 12282159239) (lf 14630469708) (lf 12282159239) (lf 12282159239)) (node (lf 11953832472922519257092) (lf 129751768203276) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 68726792478797) (lf 1044956066809086012) (lf 68726792478797) (lf 68726792478797)) (lf 3342701)) (node (node (lf 8191210140627507527822) (lf 1135026961187029068) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 114912858300615) (lf 945837291514511380) (lf 114912858300615) (lf 114912858300615)) (lf 7986667575) (lf 864793387331960848))) (node (node (node (lf 11074117765) (lf 119858042454056) (lf 11074117765) (lf 11074117765)) (node (lf 129753983303844) (lf 12819251250) (lf 129753983303844) (lf 129753983303844)) (node (lf 12618104419557713690646) (lf 8560280135584721895466) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 1056889)) (node (node (lf 11745222795) (lf 9298140892434703007788) (lf 11745222795) (lf 11745222795)) (node (lf 102816351084699) (lf 1062972120760156228) (lf 102816351084699) (lf 102816351084699)) (node (lf 942183) (lf 15838576728) (lf 942183) (lf 942183)) (lf 3522881)) (node (node (lf 12550643867) (lf 138553095848026) (lf 12550643867) (lf 12550643867)) (node (lf 117661167575174) (lf 8707745985290935238668) (lf 117661167575174) (lf 117661167575174)) (node (lf 7584211047) (lf 1098986069003272260) (lf 7584211047) (lf 7584211047)) (lf 3187075)) (node (node (lf 1315075283132653602) (lf 1004393985764278284) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 131955422773448) (lf 107763145932836) (lf 131955422773448) (lf 131955422773448)) (lf 136905775456441) (lf 92369446043676))) (node (node (node (lf 13356032135) (lf 927833887450169384) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 1826904) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1794139) (lf 12348751928) (lf 1794139) (lf 1794139)) (lf 3326211)) (node (node (lf 10403094675) (lf 105565330604086) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311917) (lf 134155385569396) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047274535) (lf 7453367412465659838520) (lf 7047274535) (lf 7047274535)) (lf 3359055)) (node (node (lf 85837127663781805736280076) (lf 9298059838636526469184) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15638012101) (lf 91269397528596) (lf 15638012101) (lf 15638012101)) (node (lf 141303419347153) (lf 9003002015344788996178) (lf 141303419347153) (lf 141303419347153)) (lf 116553870311459)) (node (node (lf 95668787273862) (lf 122604942458892) (lf 95668787273862) (lf 95668787273862)) (node (lf 981902380739747986) (lf 90165859549220) (lf 981902380739747986) (lf 981902380739747986)) (lf 16980599003) (lf 109961632350236))) (node (node (node (lf 11476787339) (lf 105564659515436) (lf 11476787339) (lf 11476787339)) (node (lf 101717107957927) (lf 105015306551346) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 111063828348996) (lf 1810525) (lf 1810525)) (lf 3490077)) (node (node (lf 10537312403) (lf 113262583201856) (lf 10537312403) (lf 10537312403)) (node (lf 11806492703664705601568) (lf 8559955859918876213260) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16712081641) (lf 8707854095871248138296) (lf 16712081641) (lf 16712081641)) (lf 3473761)) (node (node (lf 221199) (lf 9150539933640156676168) (lf 221199) (lf 221199)) (node (lf 51132458688581) (lf 828743701202665492) (lf 51132458688581) (lf 51132458688581)) (lf 68727597867093) (lf 864785690750451728)) (node (node (lf 15637749925) (lf 1098983322371915796) (lf 15637749925) (lf 15637749925)) (node (lf 51133264076821) (lf 93469628776486) (lf 51133264076821) (lf 51133264076821)) (lf 9445872513900345131228) (lf 9150485866255372320796)))) (node (node (node (node (lf 1089541) (lf 7895981175048344272936) (lf 1089541) (lf 1089541)) (node (lf 33538124898317) (lf 1004410480183771174) (lf 33538124898317) (lf 33538124898317)) (node (lf 134704470204565) (lf 9003056034351061729318) (lf 134704470204565) (lf 134704470204565)) (lf 2023663)) (node (node (lf 94567463469188) (lf 7896107278036934131756) (lf 94567463469188) (lf 94567463469188)) (node (lf 12953526455) (lf 14965997628) (lf 12953526455) (lf 12953526455)) (node (lf 121510666338460) (lf 1704024) (lf 121510666338460) (lf 121510666338460)) (lf 3424567)) (node (node (lf 12416376981) (lf 116562057658446) (lf 12416376981) (lf 12416376981)) (node (lf 1630279) (lf 936849886958518284) (lf 1630279) (lf 1630279)) (node (lf 68726792233005) (lf 1099008059235991612) (lf 68726792233005) (lf 68726792233005)) (lf 3482023)) (node (node (lf 270365) (lf 9150548944137946316878) (lf 270365) (lf 270365)) (node (lf 114912858267791) (lf 1044916484390453268) (lf 114912858267791) (lf 114912858267791)) (lf 2039929) (lf 105558217064464))) (node (node (node (lf 1105927) (lf 819747496258879528) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 1564732) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951382) (lf 13960101938) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1056833)) (node (node (lf 13892968591) (lf 105564793733166) (lf 13892968591) (lf 13892968591)) (node (lf 855786745484361882) (lf 1004418178912763974) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2007273) (lf 134155183489116) (lf 2007273) (lf 2007273)) (lf 3227973)) (node (node (lf 12550627467) (lf 864791189114060854) (lf 12550627467) (lf 12550627467)) (node (lf 57729259987013) (lf 8707773006888699510796) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449731119) (lf 8707908145663846449220) (lf 7449731119) (lf 7449731119)) (lf 3539325)) (node (node (lf 95119098552453) (lf 860285394758287372) (lf 95119098552453) (lf 95119098552453)) (node (lf 63227757764691) (lf 115459727441956) (lf 63227757764691) (lf 63227757764691)) (lf 141303956185273) (lf 7822176177757792567324))) (node (node (node (lf 1384581) (lf 7896161319033439420456) (lf 1384581) (lf 1384581)) (node (lf 102816619585683) (lf 15571083368) (lf 102816619585683) (lf 102816619585683)) (node (lf 12765696388745191309338) (lf 134152767569976) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3326221)) (node (node (lf 14161207443) (lf 131953610063926) (lf 14161207443) (lf 14161207443)) (node (lf 532543) (lf 1044950575089516626) (lf 532543) (lf 532543)) (node (lf 66527500755017) (lf 8707746009480191049784) (lf 66527500755017) (lf 66527500755017)) (lf 3195219)) (node (node (lf 88521223348365) (lf 1116998268757835840) (lf 88521223348365) (lf 88521223348365)) (node (lf 50033081294923) (lf 101165002326036) (lf 50033081294923) (lf 50033081294923)) (node (lf 1085498367919587536) (lf 1098999263142838360) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 837755296490422288)) (node (node (lf 31338833174565) (lf 1099000914021089292) (lf 31338833174565) (lf 31338833174565)) (node (lf 1744981) (lf 1098968476816998436) (lf 1744981) (lf 1744981)) (lf 2072701) (lf 119857237147676))) (node (node (node (lf 13624500363) (lf 116559775957036) (lf 13624500363) (lf 13624500363)) (node (lf 100617327796375) (lf 1044940128856637490) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869853) (lf 120959433146436) (lf 6241869853) (lf 6241869853)) (lf 3178789)) (node (node (lf 14295474325) (lf 131954281152576) (lf 14295474325) (lf 14295474325)) (node (lf 1153027620231119008) (lf 91268860657676) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16712016041) (lf 9003074058645175894072) (lf 16712016041) (lf 16712016041)) (lf 3162467)) (node (node (lf 1319063) (lf 9150566955237920948296) (lf 1319063) (lf 1319063)) (node (lf 51132458688525) (lf 81369766526996) (lf 51132458688525) (lf 51132458688525)) (lf 1675407239156768852) (lf 1116987273641295888)) (node (node (lf 32438747504683) (lf 14966620196) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327672045637) (lf 108862791794726) (lf 64327672045637) (lf 64327672045637)) (lf 1139548161054703836) (lf 981870486714155036))))) (node (node (node (node (node (lf 155655) (lf 9298113862040845713436) (lf 155655) (lf 155655)) (node (lf 102815948431499) (lf 1004413778584485924) (lf 102815948431499) (lf 102815948431499)) (node (lf 102762089264516544363790356) (lf 129753513033766) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 974959)) (node (node (lf 42332338626565) (lf 138550008840236) (lf 42332338626565) (lf 42332338626565)) (node (lf 9076653868811560468630) (lf 122609506648120) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369941) (lf 13288276038) (lf 8389369941) (lf 8389369941)) (lf 3326245)) (node (node (lf 5838921751) (lf 116561655005256) (lf 5838921751) (lf 5838921751)) (node (lf 614467) (lf 9395732492) (lf 614467) (lf 614467)) (node (lf 1117024664621220008) (lf 1044946171204288572) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3178857)) (node (node (lf 1269903) (lf 981901273039798348) (lf 1269903) (lf 1269903)) (node (lf 59929625468941) (lf 882786896731209748) (lf 59929625468941) (lf 59929625468941)) (lf 138555110105300) (lf 13422362640))) (node (node (node (lf 4630683653) (lf 100066832859176) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 1099000915765919782) (lf 59926403915789) (lf 59926403915789)) (node (lf 9003002017000365523092) (lf 11409227818) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9445859000902036996286)) (node (node (lf 1140973579) (lf 963864884029259820) (lf 1140973579) (lf 1140973579)) (node (lf 16711688377) (lf 1004411581708681284) (lf 16711688377) (lf 16711688377)) (node (lf 1827031) (lf 14093582418) (lf 1827031) (lf 1827031)) (lf 3391803)) (node (node (lf 101165808402580) (lf 131955623329876) (lf 101165808402580) (lf 101165808402580)) (node (lf 98531217821735768226848834) (lf 1044912086343712780) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16980517101) (lf 8707773037675025088580) (lf 16980517101) (lf 16980517101)) (lf 3277173)) (node (node (lf 12953329821) (lf 9298276022413756923988) (lf 12953329821) (lf 12953329821)) (node (lf 8781650092566125265038) (lf 747687702123823140) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 66527500640313) (lf 954873077803057168))) (node (node (node (lf 1237127) (lf 9298023796645367906344) (lf 1237127) (lf 1237127)) (node (lf 96218744414351) (lf 13557555274) (lf 96218744414351) (lf 96218744414351)) (node (lf 8120901719) (lf 134152364916786) (lf 8120901719) (lf 8120901719)) (lf 17249018049)) (node (node (lf 149535729000462) (lf 136351119769646) (lf 149535729000462) (lf 149535729000462)) (node (lf 35738222026797) (lf 1004418179181199434) (lf 35738222026797) (lf 35738222026797)) (node (lf 1941669) (lf 8560235103986494619698) (lf 1941669) (lf 1941669)) (lf 3211591)) (node (node (lf 33537051025429) (lf 7600923351756606799930) (lf 33537051025429) (lf 33537051025429)) (node (lf 1477237858288345156) (lf 1044912086343942156) (lf 1477237858288345156) (lf 1477237858288345156)) (node (lf 1657386792662171752) (lf 115462680281170) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 11274838056)) (node (node (lf 30239724199943) (lf 1004410478438940684) (lf 30239724199943) (lf 30239724199943)) (node (lf 102157552558725185994768402) (lf 134151425392676) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1153058410315186360) (lf 9150359765465805717532))) (node (node (node (lf 2885787659) (lf 95669054717996) (lf 2885787659) (lf 2885787659)) (node (lf 102266796662930) (lf 1004403883919212594) (lf 102266796662930) (lf 102266796662930)) (node (lf 121510733373595) (lf 14093533244) (lf 121510733373595) (lf 121510733373595)) (lf 3178773)) (node (node (lf 1220629) (lf 12482871354) (lf 1220629) (lf 1220629)) (node (lf 1564859) (lf 1044956072647655516) (lf 1564859) (lf 1564859)) (node (lf 62129453998121) (lf 114361558040632) (lf 62129453998121) (lf 62129453998121)) (lf 3277145)) (node (node (lf 8117288054694580748428) (lf 9298276011418640646208) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 99740291233317385788735498) (lf 13959856148) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679251) (lf 9003074085033454960744) (lf 7852679251) (lf 7852679251)) (lf 1116978477548142608)) (node (node (lf 1333122668064743460) (lf 860285395295158292) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 51132995625029) (lf 8560181053094384680996) (lf 51132995625029) (lf 51132995625029)) (lf 114852675792889672658419804) (lf 864776895462899740)))) (node (node (node (node (lf 1106053) (lf 9298275991627431346204) (lf 1106053) (lf 1106053)) (node (lf 95669055742090) (lf 1004423674189283364) (lf 95669055742090) (lf 95669055742090)) (node (lf 121510330785941) (lf 7453313359374526644262) (lf 121510330785941) (lf 121510330785941)) (lf 2105583)) (node (node (lf 42334217805837) (lf 9297996777246626889772) (lf 42334217805837) (lf 42334217805837)) (node (lf 66524279136297) (lf 1062972119954849848) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389369885) (lf 115462277578826) (lf 8389369885) (lf 8389369885)) (lf 3244331)) (node (node (lf 1761431) (lf 13825065036) (lf 1761431) (lf 1761431)) (node (lf 42336097181701) (lf 9395961868) (lf 42336097181701) (lf 42336097181701)) (node (lf 7181262891) (lf 1044950569250865212) (lf 7181262891) (lf 7181262891)) (lf 3195245)) (node (node (lf 1564823) (lf 981902372551442508) (lf 1564823) (lf 1564823)) (node (lf 1695823) (lf 8560181044298291658772) (lf 1695823) (lf 1695823)) (lf 8121147447) (lf 16107044880))) (node (node (node (lf 1351813) (lf 11274911784) (lf 1351813) (lf 1351813)) (node (lf 130303739125901) (lf 122609506533418) (lf 130303739125901) (lf 130303739125901)) (node (lf 65426781003847) (lf 134151828045866) (lf 65426781003847) (lf 65426781003847)) (lf 1056893)) (node (node (lf 5301723147) (lf 9150539918246993887276) (lf 5301723147) (lf 5301723147)) (node (lf 33539064487979) (lf 1004418178778546244) (lf 33539064487979) (lf 33539064487979)) (node (lf 193522637176864) (lf 134154512400466) (lf 193522637176864) (lf 193522637176864)) (lf 3440961)) (node (node (lf 6107389979) (lf 131955757547606) (lf 6107389979) (lf 6107389979)) (node (lf 117661570236615) (lf 882782498684698636) (lf 117661570236615) (lf 117661570236615)) (node (lf 138554573168812) (lf 9002956971651933814852) (lf 138554573168812) (lf 138554573168812)) (lf 3424633)) (node (node (lf 352291) (lf 122607492390962) (lf 352291) (lf 352291)) (node (lf 14027440328) (lf 97867541135396) (lf 14027440328) (lf 14027440328)) (lf 113643749955258445145505848) (lf 1080980466318344208))) (node (node (node (lf 13355835527) (lf 8855337967672552390696) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260774) (lf 14094426194) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 66526426865737) (lf 111063023042616) (lf 66526426865737) (lf 66526426865737)) (lf 3219847)) (node (node (lf 5570207763) (lf 9298023799943902789678) (lf 5570207763) (lf 5570207763)) (node (lf 68723570860077) (lf 122609641062482) (lf 68723570860077) (lf 68723570860077)) (node (lf 1099008067021340836) (lf 990893079265771576) (lf 1099008067021340836) (lf 1099008067021340836)) (lf 3260747)) (node (node (lf 51131384569877) (lf 7822320312737077985344) (lf 51131384569877) (lf 51131384569877)) (node (lf 14027399367) (lf 8707908114877520871436) (lf 14027399367) (lf 14027399367)) (node (lf 132507192107217) (lf 1099005866386817128) (lf 132507192107217) (lf 132507192107217)) (lf 94563100811308)) (node (node (lf 100617059360903) (lf 945860934504169484) (lf 100617059360903) (lf 100617059360903)) (node (lf 118211795902611) (lf 8707691955289546227748) (lf 118211795902611) (lf 118211795902611)) (lf 8389615675) (lf 100066027552796))) (node (node (node (lf 10403029131) (lf 9150368781461153497132) (lf 10403029131) (lf 10403029131)) (node (lf 65424633258023) (lf 122609506598962) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675162) (lf 15838576700) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326229)) (node (node (lf 1243039678052057092) (lf 138550948364346) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11806208975238779568160) (lf 81373255860236) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282160193960348811304) (lf 8560235107285029503032) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3375457)) (node (node (lf 990879889489035404) (lf 1135017065582264392) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13826089098) (lf 127553281785876) (lf 13826089098) (lf 13826089098)) (lf 7718199347) (lf 900812289282998288)) (node (node (lf 128105521160359) (lf 122609506353172) (lf 128105521160359) (lf 128105521160359)) (node (lf 64327135158293) (lf 1062939679261392932) (lf 64327135158293) (lf 64327135158293)) (lf 141304224719069) (lf 900805692481929244)))) (node (node (node (node (lf 1204359) (lf 7084324435803647606824) (lf 1204359) (lf 1204359)) (node (lf 33538124898341) (lf 14966636582) (lf 33538124898341) (lf 33538124898341)) (node (lf 134705007206597) (lf 7748524314949199642662) (lf 134705007206597) (lf 134705007206597)) (lf 2056431)) (node (node (lf 95118293049477) (lf 9150449846254446313516) (lf 95118293049477) (lf 95118293049477)) (node (lf 1405189058262908968) (lf 122608834625596) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 139103053766813) (lf 129755928952906) (lf 139103053766813) (lf 139103053766813)) (lf 3506479)) (node (node (lf 14429642887) (lf 16107044940) (lf 14429642887) (lf 14429642887)) (node (lf 11953868501719538221060) (lf 134149814779916) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 68727060930637) (lf 1062970465587003452) (lf 68727060930637) (lf 68727060930637)) (lf 3285391)) (node (node (lf 1318945) (lf 1135043453861691468) (lf 1318945) (lf 1318945)) (node (lf 131405666967755) (lf 8117513229723985657876) (lf 131405666967755) (lf 131405666967755)) (lf 16712130775) (lf 954865381221548048))) (node (node (node (lf 13221601413) (lf 131952670539816) (lf 13221601413) (lf 13221601413)) (node (lf 1062944631225090188) (lf 14966734898) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804116164807) (lf 101167015591986) (lf 135804116164807) (lf 135804116164807)) (lf 8658034753)) (node (node (lf 13892706443) (lf 9298276000423524368428) (lf 13892706443) (lf 13892706443)) (node (lf 138001260109995) (lf 1099000917779185732) (lf 138001260109995) (lf 138001260109995)) (node (lf 942187) (lf 16375513176) (lf 942187) (lf 942187)) (lf 3547567)) (node (node (lf 14698127515) (lf 136355548954736) (lf 14698127515) (lf 14698127515)) (node (lf 117661570228358) (lf 936859782563315724) (lf 117661570228358) (lf 117661570228358)) (node (lf 7584211023) (lf 8560280149878373056580) (lf 7584211023) (lf 7584211023)) (lf 3219847)) (node (node (lf 10773096719422698307588) (lf 860280996711710732) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 16107839688) (lf 108862657576996) (lf 16107839688) (lf 16107839688)) (lf 141303956283625) (lf 7084306414808068325404))) (node (node (node (lf 1384583) (lf 954855485617045544) (lf 1384583) (lf 1384583)) (node (lf 1466419) (lf 14765514844) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 120958627840056) (lf 51133398278219) (lf 51133398278219)) (lf 3350935)) (node (node (lf 12013707411) (lf 109963377180726) (lf 12013707411) (lf 12013707411)) (node (lf 68723839311901) (lf 115461539430482) (lf 68723839311901) (lf 68723839311901)) (node (lf 6912794663) (lf 936856486981173304) (lf 6912794663) (lf 6912794663)) (lf 3408207)) (node (node (lf 86322065875085) (lf 954868679756578880) (lf 86322065875085) (lf 86322065875085)) (node (lf 15638077641) (lf 8560036929110215540756) (lf 15638077641) (lf 15638077641)) (node (lf 141303419314385) (lf 9003056058540317540434) (lf 141303419314385) (lf 141303419314385)) (lf 963886874261880867)) (node (node (lf 100066833784966) (lf 990896930777956364) (lf 100066833784966) (lf 100066833784966)) (node (lf 117661972979858) (lf 990882084149493796) (lf 117661972979858) (lf 117661972979858)) (lf 16980598971) (lf 10469605404))) (node (node (node (lf 13624270987) (lf 109962706092076) (lf 13624270987) (lf 13624270987)) (node (lf 101717107957911) (lf 122607492595762) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241869909) (lf 13960249412) (lf 6241869909) (lf 6241869909)) (lf 3522845)) (node (node (lf 14295408787) (lf 116561118134336) (lf 14295408787) (lf 14295408787)) (node (lf 11806492703664705568800) (lf 90169349013516) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16175145161) (lf 9003002001051137835064) (lf 16175145161) (lf 16175145161)) (lf 3490145)) (node (node (lf 188431) (lf 9298113886230101524552) (lf 188431) (lf 188431)) (node (lf 59928551710789) (lf 8560117993903508357140) (lf 59928551710789) (lf 59928551710789)) (lf 13724936103172250681428) (lf 900814488306286608)) (node (node (lf 15637881001) (lf 1099000914557960212) (lf 15637881001) (lf 15637881001)) (node (lf 64327403610181) (lf 101166210285606) (lf 64327403610181) (lf 64327403610181)) (lf 1153060609606975724) (lf 9298059818845317169180)))) (node (node (node (node (lf 1409392645) (lf 8043555127638289121320) (lf 1409392645) (lf 1409392645)) (node (lf 59927477723179) (lf 1004413778718703654) (lf 59927477723179) (lf 59927477723179)) (node (lf 1098999269653364932) (lf 101166478721066) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2023647)) (node (node (lf 94568470126730) (lf 9150485875051465343020) (lf 94568470126730) (lf 94568470126730)) (node (lf 12416639145) (lf 120959097602108) (lf 12416639145) (lf 12416639145)) (node (lf 1135028616763703452) (lf 14765654108) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3211577)) (node (node (lf 1515671) (lf 117661569302606) (lf 1515671) (lf 1515671)) (node (lf 47834058006599) (lf 8117396131735627300876) (lf 47834058006599) (lf 47834058006599)) (node (lf 13429788193594314408012) (lf 8117459212916736180292) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3506545)) (node (node (lf 4362346513) (lf 9150548947436481200212) (lf 4362346513) (lf 4362346513)) (node (lf 131405666967695) (lf 1062930883168370708) (lf 131405666967695) (lf 131405666967695)) (lf 66528306077785) (lf 954868679756480528))) (node (node (node (lf 4764852231) (lf 7084387486198430908456) (lf 4764852231) (lf 4764852231)) (node (lf 11142112669538808283150) (lf 1826876) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1108007568553853078) (lf 11946098738) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17249050873)) (node (node (lf 927837190347636870) (lf 109962840309806) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1126004372998078634) (lf 122608834773062) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1908933) (lf 129757942218856) (lf 1908933) (lf 1908933)) (lf 3260741)) (node (node (lf 14698111115) (lf 9298023804341949300790) (lf 14698111115) (lf 14698111115)) (node (lf 57730333745223) (lf 1044949472155336716) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175194319) (lf 1044949476316086346) (lf 16175194319) (lf 16175194319)) (lf 3359103)) (node (node (lf 11611218085) (lf 1004400582834143244) (lf 11611218085) (lf 11611218085)) (node (lf 47834460741651) (lf 11006574628) (lf 47834460741651) (lf 47834460741651)) (lf 1153058410315284712) (lf 94568469331996))) (node (node (node (lf 1646725) (lf 8855392010868080934952) (lf 1646725) (lf 1646725)) (node (lf 102266796662930) (lf 15839256684) (lf 102266796662930) (lf 102266796662930)) (node (lf 121510733439179) (lf 13153894460) (lf 121510733439179) (lf 121510733439179)) (lf 3375377)) (node (node (lf 12013756563) (lf 136351656640566) (lf 12013756563) (lf 12013756563)) (node (lf 516155) (lf 1099000918718709842) (lf 516155) (lf 516155)) (node (lf 66527500754985) (lf 936859785516105784) (lf 66527500754985) (lf 66527500754985)) (lf 3277139)) (node (node (lf 121506840682645) (lf 1135012667535753280) (lf 121506840682645) (lf 121506840682645)) (node (lf 58829979623499) (lf 9932603412) (lf 58829979623499) (lf 58829979623499)) (node (lf 1153054011731837136) (lf 1062977062656868440) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 864776894657298448)) (node (node (lf 57727112241189) (lf 1004393986301149204) (lf 57727112241189) (lf 57727112241189)) (node (lf 51133264076883) (lf 7305793448880598712356) (lf 51133264076883) (lf 51133264076883)) (lf 68727329366109) (lf 131951865233436))) (node (node (node (lf 7453250302387237781643) (lf 117659287601196) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135801968418983) (lf 1098983324385181746) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398294605) (lf 127556503011396) (lf 51133398294605) (lf 51133398294605)) (lf 3195173)) (node (node (lf 14295408773) (lf 136352327729216) (lf 14295408773) (lf 14295408773)) (node (lf 140750441922720) (lf 6789149493632830849036) (lf 140750441922720) (lf 140750441922720)) (node (lf 136905372803273) (lf 114362363183164) (lf 136905372803273) (lf 136905372803273)) (lf 3195235)) (node (node (lf 1319055) (lf 9298276015816687157320) (lf 1319055) (lf 1319055)) (node (lf 59928551710733) (lf 1044916484390223892) (lf 59928551710733) (lf 59928551710733)) (lf 16980582645) (lf 11677319184)) (node (node (lf 90068884478223274941366282) (lf 1004400584444756004) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132995510293) (lf 13960003622) (lf 51132995510293) (lf 51132995510293)) (lf 1153060609204256988) (lf 1116978477548535836))))))
set_option maxRecDepth 524288 in
private def p25886 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bf639a86fc8c971cd432546db8e6a1b6a304c7430c111c0639f860889731c0425c46ff8dfe12e237ec6fd097119ee38284b88cf31c0c25c41798cf605e232ac67902f1003632a800c8c97192c0064dcd83563732158c2df05610ace16f82b286cb0c1c1b243cb86120f2a5cbc3f9172d393e0d18e4e9c870b9c7214d9f894a367a17ec2e505f9385e2538e169c470b9c7114e79834237f273bc63d1bb538562878e149b5f0c0c6d74dc5809637126e9c3051ba536861758da09b0f125c6c3424f85d6093a12ac2eb04a90ea625483a888db129423643a389520e8a1d3c4a9074d0a161748284850f0ba414342c585ce0b1215fc2e7057d0af617382bc8883129c220443f894e10fa21ec4a708790a06174828085070ba41414439894e10e221dc4a708750bee17282fa85f30b9417c4473894a11ca237c4a508dd11c625284709ca30a8c7284e75834e380a6d5c4a71b5536de1748db69ce7022c48c41038206043408788df126216541384e7181b20402737c027062d39b60788e6b9c1a0c5a336c6ed0cda03ba345c7310d151a76398869c9cd315042ad4e6784060af2732c13502c9398e2bc8e61862e1b043944e5f819a38e272ec1a705fd396e0d482fe9cb338443944e57809a394c0ea4e5580aa0cda729c0b9016a006a18bc303062d39461748599021a0a0a727c63d095939365b68c6b02962c425cacb9507c60fec1fb8b84972b2e541f783eb170d2e565ca84031a55392e2ea84970bf1392609481528cef1adc33b4e31834638c2723c12f0ba639161dd845a9c87175c15f4e4185d204341404e3f8de61cbe398872e9c7b067424484ac9c77183430a85f49c730c0c01380ef1c1a0c5a71bc133012a059271ac6410a5617da657cc8316e60fb46574e3381c60f5a718c63d095a377417a42c185ce0b02717c1a5030a05a2716c0d907b138ae02481d69c53129425383d29c4f080c15f425983620962712c22915ed388e2eb82c085fb190c17e4d95821a0a12349cd950d253886054824485870b9c1614e1f85ce175c1614e1d826a05aa5a6c07d0421094e1758252967b0b940d382f896772c04583821f16292cd6216845286270c0c1894b318f4a1fbc044889a96572cac59a8b3106ee2d3259acb2b16760dd459a4b3b86f62cae59e8b3b07022caa70dc6150c16171a70cc62d0bd1385e087843c9a730df41bc8d389c2b06bc03582008d831bb43604e13819e00941f785b703753846376866c9c1f00d40e04e0d8d8619be355866e9c1711342564e098c8617ea703c1a10152198637a871d0cc2031a702c53905c602a41214e038c860bfa700c5390a3215226ffc63105e537f631c84ae8bff02542ff804d003537ee2f085229bf31a3433e45bd8952129c19b45b58b6a16f43134df780d607fa6fac20506e11a6639a86989be7038c1ed4ddb85ba376a6f8c04f017a0cda6a0c2751b010db6039836c9a5304dc099836c9a431ab436ac7410d2519c639d86708147365436a409f813e00440514b4180e60dba59bcca306ee3232596cb371a522cb46904b37966e0de41bb8b40966f35041c28b3686030b941804def82ea03126f6c5d5092e17ea6f5c12b08b92cb61bf8377165937a629c854a9bcf14e40e28244874b12a405e83a49bcb01cc1b84de3892e17f26f0c1a31bb6377e2578ddd8d661bde37c86f69bb7068c17b4dd9894a0b9c2ec86269baf16042fc416f81c6098a0b6c16d02f605ba6eac403019a03c26e9c4d700860caa6e8c35700c5373e2a0855e9b9b08940dd4dcb8056026a2e4c3b9083d17162e4860d0b89372632085f49b8f1c443404dc5869e0cca6e1c1ab0042089c0dd4dc1834a049a6dfc09902ae05740ca4dbd862a148c396c6bd0e231cb43884dbb8bc215ea6dcc1630066026a328c6510e4e15ea6dbc59b02320a0a6dac545076136ce06780ee8d9b1b3439a867c9b63048408d81949b5f009c20183189b5b0fbc06780f09b57166c08c843c9b530c242b380cf0795369e0788da58d0619ae38b866a8b6f1a0c328866b01dd16c62d885b70c4d368e0bf817d04a618741424da18a82094a6cfc5d508dd09ee0f7827b0ac701440eb455d8aba183c2b14d9d8a160dec2914d9b80fa0dba06ac4b309dd034e06a80d303290e962a183a484a30bac1284d6d8952150c1d445ff82ae057404a819501a635b22fec5fd0c1617fa6b6c09b0036055c0ae8d6c9b3312a41d24d979b1206526cac7410e311b1639a86cc8c9b1934362468d8e6a1a32351c10f0329195e32b86a28da31c1c39186d08dbf194436f4d9389a60ca2384c4f10c9f193c38446d189e212d42bb46c78c9e1b1a34dc6cd0e6a1c32126c2eb0499194e32986d08d131cd4344468f8d361cb43474d9189aa13c26c7c0c91b1b1bd46c5c71d0cc1045e08981170035045608a811100353626085810900350bfe17282fe9b0f175409b846e9b0b02a40634d838abe12ec2b04d8180aa075a17ac2dd05e935fe5808227185935f657b8bc504422eaa3d6c7b1088e1eb26bdc0d704c535e60be818502d535de099813706e135d66ba8ce5070a33526bac37f06f233726b9c17f030e05aa0dbc1ab036d35c6309860b026a0b026b7c6130c2201346b6c051032935ae0198100972f0f841f88b969ad308a410f8b009ab7087c1128baa968b2d145a483831ab52d161c283811689) (q (ReplayFast.packedGroup 6 0x1e440d080a91dea016c16f88ff0c7a11d433084ae87230d7429e839085bf069c116c64905fd016e3c881a11dea24dc02d822d05be24641d98543017a09447848071013a00cc700847508f224cc09b8f0d834a05a2784c9371232068478284751c010b7e11687910342016c49b8ef51e1224ec48c83b3076e150c05e8ee904a223b416f8f05045e17f478584850b0a24a2785c1a11c013c165888f0502d93c2649b87910342016c77a8919076602f4774810311d908b63c8822d1e073754442493185aa3c0c713422d81021e440d0805b126e3bd448c83b3076e150c05e833904a23afc4768103127639d447f82df02da3c1404382150c7239e43a186f50e2e24c42a48547197614d41168bc103c606dc73ec4f11beb193c33f49318a220e142fe84c918f90b7e05e854308ea126424b8e79125224cc6fa86ef07521ba4196893082070b7c05e854304a60bac24585170b9e39e473e86f305961a7447f8b3d054a0a240d381c309520a740818d81032a3c1e6bb83a89dff1acc37b84b09dd304d477448398046024a02dc05b118d1c86390838306fa31d2390cc7d06f2324a02dc9370a721e440548ef50c7234e447f8719018a3bf4761865f1b16198c28886d50dea1ac438f8e050e7239e473b854b03f6087c2f281e1110a24ec41c8eff046a06f404a891907660edc23c84850952016c499892900360f446c347199a7223fc31c853901023bfc4428f070a921c6439086d50d56381410e8ea49e0f08a41108ea51a42381277fc6391dfe39e423a816d12323c1624280fd12513c0e0d28f009a7318e473a893b1a72020477e8517123134e673a893b034e18e47808e790dea3bfc38b8d3911093c0623a847b1c4338840b54eff8a721bbc37a86d50e2e38142a481fb0a2208e277ec0a90a72199277cc2031d7e061c70f4eb585ae3ad277ac9190fc212343c8808b03323bd477c8ef51df7192472d453b85a214ea77cc8ff0c7a12bc37a8d8b1dee231c2a081990c7a12bc37a8d8b1dee231c71380c505a60b2405288851d7e23b277bc0a901893bd648c87e1091a1e440458199126e0ecc73c86f51b163bcc47f8e27018a0b4c16480a50152221447688c70a863afa779cef31dda24ea779c48d1cf21bd438b8d8b0de219c431c808b0a2e06646f780c50a920b6416880a5015214c444288ed1d7e231a778c48f1ddf18bc2574eed8c86396a775c2030c16183c16181871d7d3ba61018ee79d7e3b9630b82c29dc7173c15946a3894e1a8a770c0fb01ea006a76fc6e508693b760d18e269d273a4c2a44edb879a385a73ec6391cfa39e276cc03706353b5e108824c9dab05d47604ed383723b4634386c29d9f36342584ecd8ba60d7422e4ecb822a0a12764c6490e793b1e2ec84728e7b06a439e4ec588e611c41e684a28b27165408384348a77173c09482df091e18bc0ce86ef0de21a94338870505660ac40a981550bd617a4033850d0ad2033404585210e1a1a3434c86fd03fe09642c9853b0e010a0e08682829d3b14dc74e4ec381523b0617a8ea701893afe10182508e7b0a9418046778bd619dc39e4ebd83ee158275dc25d05013ae602481d49263391c4984eb79cfa12ba6f7cdef02a93ad631882f49d6704dc2384eb18256120c2e6845c9d5f371c29146038a6e24822a6c1a501fa059a2a3c54d0c06151a756c19b1d5718ec17a4ea9818e3a9e33186b29d4b18f417a4ea3829a2dba750c4af0dee1a5a713c63d1c4d3a7e08681269d3b02ac1c84e9b8e2e152a74cc48d12313a5e2ea84709d2b1aac3904e939d1212c2748ce0b00c5391609585cd1c893a3e35b80c7118e0294055820304a2150c4904e8d8a6e152a745c4af1d131bdc38f4e878a8209426efc54304a10bce6ef82f29d0b03bc337867a9d0700c4657c04b00c52e565ca8cae8ce7362c3394e818dbe1afa73fc5cd08b539f62f58e7b8e0a1bc2733c6611cf1389e6ef82f49c4b03dc0934e21826e24ca709c1a1011a363e6c784ae9c17011402381949c03363c73c4665818a152433287209bff14fc2ac4df7865a10fa6f0c0ab018d375e01781c09bab023448c46a98d521bea6dfc0e304c917fe01985fe9b7b00cc6df4da3860636f26cac2e91b29364e31a8e0a9a7318b4700474385ba37823a0c2e71ccd1cfe1bf8d388e770894712473985c6388239bc2eb1c4d1cd616e8dfe8e6306ac70947278a1e37da38ec1811b451c6e1828d92837700940dd46f9804e3752376c02b1ba10bde31f8dd684870b7417b420185c6090a0d7c1af040107fe0d781fe86cf0c1c1b346b7833e3612193c305064d0cae182832a84e30b8413841c9835a0722122c2e3048908fe171823e86c70c1c1b1427385c209ca120c2e3048106e60d581b8836b06ac0da46b5835606ea12dc1b104b50bce16e82f285e30b7417842ef85ba0bba18ac30306290c46181831086330c0c18c43c986120f22194c30506510f1618483c4878f0c241e341798d6e05e2355c6b70d691aa635b86a88ccb1adc33246758df219d2331c6f90cc50036355800c8d0f1aac343465d8d56197232dc6ed0cb51c5e38e871a8dc31cc437046e58e621b92365c7310d951c1639d87388dd71cec37546d38e761b4a353c73b0d4d1c063a087008cab1d0432a46e98e821ba2352c7410d491c0e38b87268dcf1c5c37346a18e2e1a8234fc7370d3d) (ReplayFast.packedGroup 6 0x167c1fd85788d1f0b9c17480e304cd000e0018005035e1a3c12d4f5d85ce0bac7ae4f6b85ce0bac1064f6981de39642bc4f67859223ba7b2c06701253d8e039809a9ea33d440dc4d6b82c635aa7b0c7d30fa20b2c3f14f5f8b3e016a7aec07104153d6e01285b69eb3184c31085c69eaf15bc06883c89eab184c31085c28b6f16dc0dc4f538d6a3d462bc87030d053d267a482aa9e9f15a42bc4f4d90620a2c47b4f4b9b1a3cba7a4c6130c4216fa7a3c04903a1239647882cb11c93d1631d8ec1833e3b027a1ced1036d3d0632285010ab517ae2e785ea9b2f006c7298d969e7f163422485a889731b7c25c4f3d870a2e1a79dce171e73183430e855a9e6f06a417c4f35868213c22f4c62f0bd13a9e7538242856304a42e782b09e6718bc23d84ae9e6318f47974d6f8c1e35bc1294f2f834212c2138c595020e09c233bc49105a219da796cbc503c632fa795c117087d359e2c7827099fb2c4c1138bc2916b2c141138bb08f931f2467c85a31acd1f262cf85a719f91f163e288b508fa1f223e2c47b091e1f12746c4e51d193ca65df8cb5044e2c3a793c11908813c962e68df69e4716342d64d4582620592692cb2b0e7e34941c28d4481bb038406e81949e43350c5a483791a652036245848d08f2203278fc16b1c3a04cc1084b45968a34c278ec35311093c6e1ab85069e33122c2468485100d3c5e173813503293c5609a82c29e0b182c6c14f01843227ea690cbb3160e086461042019a420802752c1a31d49381609a8e229bdf067c702863b0daa1ab412142b38ba60aca33ac1990cc619d46f74ef381560664778cef101ff363406240f781ee03fc00d4edf8056026275bc3cd08793a8603987188d2b150c34a4e9981fa05a2747c19d1de139ce247848b0ffd389606b825e9c43046421f45e9895a39ec2f44df78c5e3ada6efce5304a51a5605e8252856707f47028695056537561d28b4d1265367e02b805d1b12389400d46d99dbe1b62339c0c70ce6054a49dc29b06021a9e306860f12751a5635386948cef04a42e7867702a9365e102825096fb043c6fb493b8396094c0c68284926f080c499c0bd1bbd24a632e86c29243193c35d4919826203d40b448ff805a382c00d48ed9a262df42018d00910b00c418d47e1966e31da3c8c2071e0909ce6c68ef684af1bac378410385ea055433a86b280b7016c12b8885020623fc3c88c6505a61f8416388ed026a0b5449d8e1f04e6231e038871980560272298ced1062d09ce02d88851baa2c3212bc1030f2209cc12b8919012a025c04081a100b6365c64f848b090a11e449d8929126604dc6cf85310a5a328a298cc9f0a220e042fe841118ed095e02d8b0d18ca23fc29888c704ae23b4165893b0cca24dc48c871908ea121423c8e21070605b4494893302f631dc2098d9e8e33016c64f8e79092e1bbc49986e90ba604bc766845d12420d6c1d2453191fe18f402d8b0d034202a438c89371ce61904295855f047214c430b81fb0bf6080423a8ea09ce7016c0d088ff0c7a319449d82cb11da246424584af0dea362c7474d39834a0592332c6410a56373a139c7e1042a040c47f87910342016c63282d7059224ec4768e73010209cc4638203184a387c0c38141027a094449985310a82150c49b8373124218ec64680ab06c238541ae86650d1a1c3429142738f221f8408188ff1ce602040d08ef71b161bd431e8e99095d040e3c8805b1de639d416f893b126e040c44285190a5e328a081c1a705fe183c31482df126e39d449d81a100b634e44638ee711da040c04089190a2e328c139822f04a1040e49d8f011cf21bd438b89190a2e152429b810312413bce7798efb126d3bce77987909dcf3bac10182ff02f605fc7734f138c2e3afa787c17f05fd3bce3f08ef3123139ce02d87e11ce62c32782c25d00353c0e1018e1e9dc704a47714ef5826204cc00d4e2188ea11e47104ee9821e10fa771c2d11dc51b5e37586d69c0304d470f493181fa049a46fc60d0c2a17ea330c65d0e29095e774817f04ad180e5888b0906ea2c2a139c0a5017a180c3324257826a1d041018ee902ca035c11980391ca5016e77a805b05be23fc3308e01110a246412b82731276190446f84791266149c6f648df8c820b7c47f8c6b058e23b42eb85270bf51626038820e84e7122c16a8c6a84af1e44442825705be23fc31e81a108ea056c2578e270dea0b1c16a8d8b11da24ec0628ef705ce175c71186411c3e029405588c700e236844908541013a12a4313801304fe098a12bc2df11fe18f40d089bb13722c1c49882c7127623b432081350bae388c12b89191e0a11d425786f30dea1a746c580c51dee02940bb88c71b4215040e186270b1209fc13988de9c03198477a805b05be23fc31e8791034224646c7848b08f224ec49986410a5637b26cbc8ff0c7a11d40ad8161095e1bd46c580c51dee029405588c712420bac2548d968cc31e4478180811dea016c16f88ff0f22068448c8661118e15047008d731d7e23b4787848b059631aa700c54101020b7c47f84751c4e380449d86410a5608ec260855a9e230de46404e0185be23fc2ee82cb11da04d41018ee9058605fc2ec816501fa126a330c08100b619847008f0f927614ac2fe8f09899608ea700c0811dea198448c805b05be23fc2458c6b059623b40d28e1c8cc3))) (q (q (ReplayFast.packedGroup 6 0xc942de4a9b9c522b6c1f08ae088db2a7430c8aa108da2a6c71483f115b12a6e1be8081153511b61f3846c95430df471480810c32060c0c584a5155e115c236848902d61ff254ece2901022b1c5658aa907060f9c54dc183031612944c3847d02d61fe254cc42d06622b02549c0210d690f161e289e4927f115c49f4a7d8c9e13aa2dec5bd158128061578e14883b035c13243c5882a02040c1818b094a0f142658a0f1416281c22b816b153228021e2ca5d07ba107420a83c50102060c0c584a502d629f45578aa915662a4c22b8a9982a21f7253ec0211fa60c5c7e4834115c10f1601084a70952088c5498aa1153a2a6c54c84571f921ae434486c50db629e449f84b3096e29ac1e583c51af6001c2168269152e395453e8a1a9fc71294254836c8653010c26b83289b5b159c72c8dac9fc338fc2d74fdf83d636d2198c4a709520cc2328c6510d7d3f763eb847d12290cc6025834b06613f6e2f984a50836126a7ecc37906313f5e20989c89fab0c647e9ced104d93efe7df86c286e7106424e40b1894a12a403e8372815f02bc058864a9fa31c0c2bb4fcf894e12946f94fcd894e12a41974fcb80523d0c18c4fc987060c627e2c0ef1cb339642bd4ddb9d1212ba100c63d1bb602cc29e82009d373a6c1214e899d12152a74dce9b0d613ef61ee83e1139227427d8c0d907b5272625384a501b20f524dac9c91caa26d27d1c4a509520daa76ac04b0661040e248808b033218b416b8ed502053e762ec814105851c862858fb08c071c843014f8183520a9c1804f2780aa0cd26c9c4870aea364c71f85ac9beb19142e34db5853e0a126d9c92109dd2a8e1a08a7f8b4e07842784a7d83be072253cc06906fa3e8a53ac22703751966335865894e318742ac4a69800e0caa236c3b908ea11b422b837d130d28ce22b898693eb15dc28b84ea93cf167c27549e19bea06da4edc50b06fe270c6da852093b301a41bf8090938701a428589c293af142c1b149cf9f5a052c3948e111b59272e13a81d693870dfc1b149bd84ea098a4d8c10f0875233e1c283149177166c79342db872a0ccc00a836e84df012c19b426d80521ad20e3c0d104b6272c35a41498066040400c80a0815b27ec7bf826f07ba290401480ad029226f44d889c31f8a033435a867d0d0a1a0434c8e110e2203c40a788cf13ae096c206856f139d052651e814900520f744f086851c22278c0d6c0cd01dd052601489e714d227843428e1107ba27640a78a79081a36cc53840ad80520f74173818103120ba417289db015a29a453f81c713c229f434286831c221b04381831702923ef446988d502d2126416588e08293052453483dd035a0b442be845114e906b64ec89e68293285417382eb11760714414818f0302051e0fb8126815b00a418183dd142a0b9c16d82eb05ca3e044fa8aa3019a278433e86851c2203c40a2814f0292051c7de826d1466238c45d81ad015a05e437d863d095d28ce0a28fbd055e3f2c5194f8193c628f4066856900523e044f049db805226f44d889c31f8a276c06686b50ad23e0633e86850d061a64708870304b61be4168857a93b30f7407949d3803202724e5c6990cf927161fc8a52936f066c08141c7805228540ef81b90d0a1b0418b834114e906b60148303035a07140e38f80927f03442b783ca84df28f44fd8f7f0302062413789c5137a26c40b280291f8a1ad44e9867c919f0abc4e589b7019a0c0c17482eb05ca053c16882c913ae3f1c4ec85f3127e3e744674fc786ee142c2914f9d942a06b417382eb1f91274e06683031f7a3f1c4e98f9d055e3f2c4db4f9d860628540d682e705d622ec0e3864b00ca3e727e5ca15035a0b9c17582e5059222f47e4c1c70c96019410949d38fb20fe44e94fc785ce0b94439887505921efa7e2c215042e3dac4db426f93f63dfc1378a409463002412d49e18d6a085410b8f5d145109be173826f1462279c47482af13c128c601482e705ca23a447b82c705921ad43428e1101e509be13789e707f229d2137c26f13c20fe45184fa7859621d2518cfa7146127867d389e084df00a410b86b50d0a38444f182af05ce0ba44698a1504de09ac0668a3907f2100c17382e911a6285417588bb038a20a417288e3055203a402d81490c6e16b412187338d561cca7e1c6370485223e16b888e9f830e0418c4fbf8cde03ba7dec2e705d20b9446988d505921f3a7ddc23501393ee62638a5e9f6f08ac7ae4fb58a1a14827d9c01501393ec618c872d0a413a0618b8e8107912b5e1fc83ed15ad3ebe0658e389f5b0fbc2b38dba9c4b0b9c1748e249f5716842bc4fa98026006404d4fa785ce0bac7c54fa5844e06da7d1c45706c9371e6e385209f4301a41b14003855e000a4e5c9b71f0a272a7cfc4d309dd3e7617382eb1f37084c1194f998d7e15a438185789f2f100c72f4f958b42016a7c9c2e905ca3d227c8c5150df93e3e29881b89f1b084c11a4f8b80e2084a7c4c64f09dd3e1e0ed81b89f0b0b9c1758f8380fa084a50aca1505d20bac02481d89f03192c33e81b89eff0b9c17482608dbf0cac1e486df0d9139f673e81b88b6f03342db4db5871e36d27b6c5691ed91c6e326871a9efb15bc37e4f7b80aa07627bcc4ff0b7d3dde00a809a9eeb01a47b9c6850cb6024a7b8c45f1bc93dbe02583348a1f01ac28783649edb) (ReplayFast.packedGroup 6 0x67432a86ef095d12e625c83c88b9306ac0dd8df90e4d1386308818303da09d426fc2ff055511b626f846d07ba38a455783f915b1137e23683ed07ca2ac2236c3dd1c5200c418d835315a20f94567441181ae04021b9ca450952129c72a8a1686c300ac038809a864b134c26a83250b910cc625a83311cc60c5c26f8ed2866312d426e84e11ea10c9626a84d3064a27641b0432588da134c26a84a7094a0dcc4f689811c521044198832507b60d047d7437389920dca4cec02501dd0dce192834108da0dcc4e18985819e38e236fc163093911b626984d507ba11b41b08e29099227b41f0832488db134c26a83e307e60fec4f6846d134e27921b9c4d309aa17244c289ed06e60f841f1832509920d821b9c4d509a626144f689df09b227cc279899d03c6279400089b50b9212d425289c9064a3f8c36f84c906c227ac391872b0db61a1c0dc80050796115c236816306e5272601483411f1d261626c89f309e626744f284d509a6277c2e485a7096a26047eb89c906c20c941ee8029130927ce0c8818301ce049a4f6c4a70952288472a8abc93d712d47d549d98ae2134c26a86110c3e13644ec49df894e12a45418e55143127662df8f5f0b9126d625384a91369270e09189e4937700a47c7499d894e12a44ce49ab8c9a29a24d0c3e706ea28ca4c0c41513911c3613a826089e7279426384f30e1a058c30c8611094a1274250841b0bed0eb631186110952156c1d64715867e0cf4558470d800226ea279c6190c22131c2fd84c709e6298451f85e514b113ce4f284c7000213cc10a84a5095226ec5308a59045628fc515870d06da2922386c50d06f63674035870d0d1a1b1470a8365055e115c51b8fcf14a113ce3088a5d0c3e129426584f30b8229645328a3b0b4226ac23c899689e700e40f981c089d71034714449f8a2613aa22ccfcd154d00067d1800113ca1164279802114ba06ac5248a61044e1c541bf850b00d2269c24f83dd0832106c4ef47159f4a078c38a44f38042131452184f30d861a1c51f880384462a4a279c4c5134e3f6c52e89a1158e2b341f584f28e2b048c51d44f3862e0d04401445988b213cc0118a4289e713344fe445988b2298426389fc88b3116453284cb13f91166000845909e62924285837f1302197438a8dfb147d26061bf8069094a024c0a2849c89e708a451f44598ae2297400089e5134e0f7420c89c308b208545218a4914aa29444fe89810b3e0d042b380390d7e1aec0e087030c9e076c2bb851909e5270e2858a488ce729f435d4459949200044f2841914ba269c23a8a4306fe01a42b889810d721b0c35e86c50cba1c4452889c306ca27640498dfb08b202ac0cc867293bf0c1c33e86850d823f645578ab7064a159c37e449f894a1a14340865b0e22024c29181450bba127a4d4c4a90765269e20789c89343260452e499d89aa134c4fc8e55140926161a08e629303200c1bc8341062924a60d1863d04863774727480395622b245728ad907d63f623aac92906290f161a9830389520eba000c0810306062c1e2800113e627b40b383028663129c25484d509a6277c72a89ea86070df44fb8a5d0c22187c4f885bf0b3e1ffc4c04001878a000418183310eaa0df47eb86110c3e12942df8803130a267422b83df1341267656f83f3131526164c080fd0fff11f43ff4981894a264a401c37d094a2b6422b89928eab0f1452e81230eaa16842cf8a8a8eab2b942d38a908663297456687550662167c56447558c22187c2df4331959a3f5c56383e914ba2b247eb8ac7158a1d54401833f06622ae2401c4a512fa25d423e80fd0fe91d5625384a506922ae421689a908f2264236fc4a7095213542698a1f1caa2ae22dec1a107873b3c0634325894e12a426a84d3143a3954553430380020f1452e86110c3e16fc1818aa9156e2ac42cf83f30786115c1928aae878712944d08325083d0c0e30f83c50c2216fc0008a5d0b7a0c0c2d0859f02462a2a181c3c30605172625384a91446395455f45bd94ba16f426a84d306c116f652e8ae50c3e18442df83030b4e048c54843c38046129425a84d509a60d841e183fd083e3f244d086bf08f63f421e1c023094e12a44e483dd1f921afc38185770bc6286c72a8a9686c3129c2548a271caa2b0a181c38300460c0c25384a507862b3457283f11f921ae436285bd0b9237cc4e48a8103621bf44c984a906c211f407e88028b93129420f8adf08ae26822dec4a7094a12dc53c8fb115bd0f0e30c8611094a0ff4192841f134211ec2fc89a6864b129c2528fb080030f1452e84a7094a2b2c575832507ba00041e18ab30b7a2b6c6f98a7b15c215a41a0859f1cc516f656583c5064a17241e1ca5d15d6184430f8fd715b616fc570859f1532129c25284a9135226741ae899080030f742368001000a008c5598fd706622b6c5708ac10ace10b419f86de864b0c94011802115661334507432595d6272456d8acb00d21d542de84c515660fac1bc84a7094a12a44c2898713020c641e18361064a1ae23aac9c915b62ba41bf8aeb14ba184430f85bf15c20f8c2cf898a8b7b06ac2638a0e88db129c25484d509a6289472a8ac0878b0f142648a9d08da16f455943258d8a0c1c19283628b7b0de40118e2915b601a418384a7094a12a454d8985130e26043aa831907861ae4192c64b007a)) (q (ReplayFast.packedGroup 6 0x122c257475d9f1e1d743d14d25872e0daa595c4930be91e562ba844d090e17a239fcb2b1a4a1cfc1c383831a4d1d763ae875f05a21e52676c5170bd51d7616582d70eb933a6674859f19d9339e6738e451a953f4e0d184b09fa30b2c3c14fc98c2e183c11885f68bcf1c142f34fbd83f2015c0ec4fb1865a27f27d5c0e307b122e614688b881ff03fc25547818f0a016c14687809f4b013c2204f8f8f260b5c3ad4f878c2e183c2fb4f77801e3dda66dc20700fd2c8667c8b21070a336a7c0c8c91efb145c4604f579eae11ca7a6cf4d11f93d5e23883d109453d4631587ce9e9b1f7c16488ea9e7b01bc0368194809f013c1994f35888a219255fca89157d3c9603c81949e4709941434f058b42357228dc48b08f6245228cc5190a36246a137c26f06b13bde43d835d11013b5e3df82c910e53b4e09e820e9d9f12641ea493b891a21e214dc29b1276072c38e4ecd851a2a5a761c5d3025e116a75ac451088a22ca759cb9f1e7a2bca740c2a91be928ce05f81948daf121424388aa88730e1c5974113887e044c21c439180ea083a18fca330dae0e42083c0b3020e0c7a72ac57510610e4e26185be863f0c7c2ca83929c8b16846a4438d861a0e32713c4971d65388607f84ae9bf318d42584de781161f0a6dac019002e02fa6d9c119050d1b66083843287271b641c942f1891e0b5c178411382260f625c6cb87171a0cf45ce42f38c7a0bca6d6c639096135d6014831891631894311861d050e0ad40ca48a59162122c4524b1b9aea2c8c58c837716350a1608c82849b4f00a40dc4da38c2e183c2fd47358052368a0cdc19b05ae1cd26d1cf43142d36760388ede8d9b1b341b24d93804a06da6c3c08b103135be201880499fb103c6b54aeb866602e41264ae9823e0652571c07301392a6631a8a9895c30f3c00d4adb80aa0752315c58f0c552b36307861d0b8d2b2e13d819495930124023828695830a945604ac78e5a0c62560c2a70a0d2afe08f843e9567068c5594ab9910e145c43c42f19c9e37741784ab38c7a3bfc1784aa38a860eca550c5a11ac12a760f98dd69537183c30e85be953311447f084b09447072c5114a978b1e16ba549c35115112a4671f84b08293058c0a44a8f80e20272050c2c31e2a04f40504a8d872e2d02545c5691cc52a2602583329507037c1314a7d9b660c5253dc50b1b4500e601c81c094f304c40724a7587de36b20e3c56f038d27e630b8f048b4b11dc2d2433180520cc2315c62b13f11c861bb872094e711ec79245b7804a16da534ccfd197d299e0cf8ec294c3037c132480983422022270c47d09c129560108fa494a300940dc4a45835629d251fc4d5154528ee0118fc8946f02e46b7439181660e42519c12f1d9928ae0cf8ef6944f0684713448189023912171c2e31bcd07fe11081fe944b1924180465587ba1952511c10d1b690ac616882b09443066c75a41bb835606ea178c63d05e1287e1178588943710547164a19894a361a50bc02906290c9e1f7832683ff019c28681fe9423117c1b84a0f9dae082a503c0d3020127f62cd8e2093f311346c949f380e201b412849eb86ee0c424efc18502fa059a4d9c04f032926be06689d8935b20b44c7c44b1061261626584c11f2512e622384b8930301f424b8370927f02ac7544809815203fc73c47438c7a1d0a233c07b08ce0dc2402c0291fa91fee03882108eaf18fc2df47278c8e3e0232ac3e507f238a455744e1825613822d2c4431c8e095c2554153833a054a270c19d02a912e631a8f2288db1bec3558e76864f00946d641b1867a39ba068c0d1094e1294246847d131d034625384a50ff611e4404403f899200fa020c22f013900fe1b98305064a129425484d90e2a290c01f800109e627942618981008203444ea8a0d15c62b6453b81ab005215bc0d886fd0d720c541bb836d159106c62858fe31591034602084d9007e27944c084f30002290c1b98715036226fc4e889b31f7a15bc068842d00523a020d8c04109b200fc4f2898106e61c5426184f314860c141928fe3036206ac01483270d721b0c35d86db0d0e193c0918f8708da078c5448a8514ce2a3c2858f7c88db26041928f35089a27cc2d3841b15122a14533893f151906c618289ff1416284450381b1085a15bc06883e10a1612e21e3c6db07910eb62168f56864f129418b83dd0dbe0f841f88ada815f248479a404186e60c7426c803f13ca130c4c08a171af609d402083590c46184425484d90ab60eca020c61f09b218442e3871500822b4426c83ac808313641d684a7150e169c4bc842d159d00fe01f846d14860dcc38a80411cbe29da020ca4308da0dcc38a8fcf130a2b6201fca4308da0dcc38a8027062e1afc37386c30cde1ae436d864d064a02bc23a84eb064e0cac2298007008200fc2d280eb033a12bc3778a51078e04ac4d68654864f02bc2758373085a2942057ca4308da0dcc38a80e70322060c09380af1f5e277a057ca1708da290c01383730e2a0c5c361866f13d61afc37386b90db619340738305064a129c2108a51085a033c59a832706560f1c1e488050eae02bc2ce80410ade11f427089af0e4d27ce19284a71e6a27b6223885c93d7051407580cb019e03344ef89bd14e5277e25384a507b527660128da70371270e0f58062936b3d3446d4727867e03ac59a85a50256) (ReplayFast.packedGroup 6 0x5bc61e509d994a32741fb8c76a04f067423e84ae9bf315fc3ab4de7845e1fea6d9c28f11a935a60d08df894ff1904734473b8a2e23ca37fc10d0ac507262b481c88dbb39ac07646c99ad22cea363c73b178a088c58a449f8b3636ca232c35300c50cae26a8a7e860b379c3bb400b88ca0dc2003c42d09a60c142cf83e30ace1b74005800706561b2432686c70e061c1c37f849f0aed27d620c90268dbb159c269842d0b3e0f2436e86db0c9e1c8c4fa509b9c2203b284cc1cb04a541362cc904ca12f12243a14ead854a3cda0aac2c91d5904a609482d102a94256030876ca127117c50d506b81023efe7db80ac9ed3009c7df4f45885228442124c378ace033c7b44171983e30dc1578c48819300b483540c3818605c406449b787ea0fcc5b9412b8c6204ac24189b69e4b02ac7a2445d88f20d74257825708b90bee32482fa99db18b4676420b841601d47925091852239da744c6391d1237a272ace551075044e442834b0225423e77a81649b8f0e545494bf79b8e2952530c4d509dd281e0168a0702b236c229ec10d05d2189c14382b914c1041e29e8106838b0a2c0e28bf6907f14342914689907e2bbc0a78b0684b31fe4247898c8393135413581e109e21c1c34486990392001c12c508d86ae0eba845c03701353776324855a8dd737a46ee8fda8dc71bac3715089805a040209dc13f027541ce0159072a10f01dc1b745d9826e06940b341418282176416047338e6616aa09dc13b00353b1e0a08ec69b3314fc6cc5085842a06ea841c07b06e1420601b8f62a0ff1914825507d806a026a83dc1e3037141e60b19074a0ef100c076440f881e38b283ac02b1ec541ce039801aa0e301c400d506f80da01cc6cc506d80620d540fb8062a0d7036400d50698b2e385a833c64305f5419623183d8a0c7123c16b8a2685e7068c17949c3805e01244e1506185d21664313505f80fa0dc282ec0550665274e00989d2a0b741643b9808f0eb54166045808d0f7d379e0468de6a0af243482a890695972b2c6d050558aea016a829cd9b20a60dba649ccbb19260dfc5885053816a0942027c333009e01546d0505193e61c62827c19905b202240aa4ea7833e3a9a826c2a31b29412e2cb85bea09313fc6fa4ea79d4e031a823c2a903f14116293855aa08716043ab4de98c723cba1b4c36907511a4e31f85f485c7139431980a91bd21a4c17150418c663cbc37986f50e5e1c5c2d486070a9540fe2cb843e9cb31be42b48e58a07b32dc65e83f11905406e80d8c05980a078c0f08ba490bf217c425503b81f603d41758e53032a04cc77050398036394c0248252a06f138c41b503587b61082819c19f05e9152629c85490d260912818cea70189405601281b901d336940744ff991ee21f416388e89fef40547fc8ff6a05f21dc816c8f105aa24321ffc3ff18fa32f42018b6ca057018c022804b074d406e62c901b17613e9e4398fa7110d217e43084e310bd32ae6558c7f07da2dba814cc7d19520fb45b6502780760c6a812c4990bf9408e30b860b0ab5408627c855a9fc318cc7f0501f8c1618542df4eff8c6e068c73b84511dfd376e30b860b0abd25860868286807f00fc52e49478c8a1582079c03100c503b6079800501d9211e31c819d1bb520fe0a6815116bd1fa63f4894705a225823dbc7b7108e0b4441f501784923ae27f2c4030a61139e27385469c4f31fc58983791929273e00f89ce92f3175471342858b360a124b8c0cf0cd9250e62c8c4b067a313249ec971202e110c4bc483d907a250c49e895c92870a2c1488942927b0a3c49e4f359fca36b2602cc0503ba2f0a428cf3510a140761cd8332a037077c5fb500798b6312c1c28b04963b33ac58e838519ad264e39683108fff1ffc4c94d7f9da6168c2d38cc09afb35f48038d7f04322c5280cc1df180d405e226897192ea111c4b850159fee0fdc1fc8b7283cb0794345c68b0d5d404e10c8530a023167c7304c1997d230640ef8d4898032efc65981df18012f4e5e98afa9cc3009c2018e610af92bf658981df15f9403e8058c6c87ff0ffc5b983fd16c10ffe20083ff190540365dd8ca103be2ffa805cbb303be2fe2745c6391d16152274ace951fb540263a1889090b31d0c420483d90b2210c146883ca00f35f410d8d7e9d573a547554fd789d2139c4d14a8b8b3e2a2a74ace951fad2f4e5e8837917a514c613680290a61401606783ed1c71400e1368ed1142d400626a8fff83be39f27fec5690af53fee613821b19693fe665b840316d53fde6418c7b07f62d827fac5670af53fce651821b18493fc66158c6d042e2f0a7f7c6391bb52146428844710993cd62288f349fcf009c2018e629d5f089c7574c879776089c5864c73990e31cc644833b18fd31ce19f834118e5321e6438c7b067a32ca616cc2d1fcd3fb65e18c2b043632fa7f5cc2304362ed26adcc77190a0cf46504c2d9ab630b410b8bc49fd330841108c6e9ad308746b48c2c9fcf3084637821b17653f9631c8e889fc336b42718e8882a704ac23e81529fb718ec1214fd9961e31ec6488bbf06f21cd27ebc63b0a913b4e62a8cb30b4232da749c6391d2512c60d1863d096237747524e439c863b4c7114fd581c61092771c2031e29116e2e6812b0906116a354ce8f0d523b8a7abceb70941391609d8f5695070b0c54182be9a4f)))) (q (q (ReplayFast.packedGroup 6 0x3f3c5364ad395a60dec5624e3d889a38f236cc48b0e8516562ca86d895d301e40928ae8a273122c1794adb95b627f2518c5690bc214342bd87230d1a1a645185137816e02ec07b4ef181123bc289ac387190144ce2458edca263165c2e1512f8c763a9a062c1a1018944b631c854a8d370dc41d443c7891a0f1a287c83f0d36143a895c3cd087544a624791278152399a754c1a101523aa2827c671209d26ce4848443120d03e61e880f90841014e02989b28ceb022c33a4ec181123b02892cef502cd448e03e820ea24304d40b4511f8176006a2b7c4950add447604b8095022d01060388040a23700dc04e51198baa17da083c8bd11e223d446a810711f1445e87e855aa22b173423d87010dde10ca87ec61d0c1e1702745c48b1d151b8e37190fca22700942b48f52a05b19148164f2183123c82727c6311c9d391e3188e468a6f0a4429b4d2d87e634b2875c53921d52ce61768b3888cb00c4232412b85ae04aa595c5d516551bae0d186eaa22300a40db4fd38c7a3f4a84cc54121313f6e0cf8fdaa21f07ac75c510d86920b6a6bfc2891afd3a062808e809d9b18dc7664ff39fe62eea159c12f05652c06580821715ed3bf631c8efc9bd711f46f54a218d562882885c0a9090115be09b81a51d31071e0118f64800715bc00181c6834f069c59e8137024605a2787c60f1e1d4426087903ea18b30f41578c24a15702ac7535045891e3b7267ccc1119f2077c5e7493f833e24fa74dc29109ca3a6a755c19f1d55391e16590328dc71b8c723502d89fe37fa804c48d1db93cc615385869cdb18dc7534e4d8b2e3ba408781a9054e049c0168cae8a6f139429b44ad895a3cc2697c1f11c5514de0d185371d3527b622689ec92bf3c9c4add0c91b290f965df83e51779256626a81df09e1180e0138e6c8ab32dac4db8b6c872705fc0c38168818f031c05d910907560aa40bf81870246018c015816485df323464f837518ed031e0c680c7207e0e7488442578c7a3a9a063c53f01760aa41c9855907560e6427a80c704ae128403180310056180a12bc6452089031e06384f50ab20eac1c980bb030e191415382a905460a24031801304c60b0471186150fae16fc2c182570e86425c12c40c789ea15641d583930a7e191405d8193014a12a44ac8627024616cc15382a90512018c009803100560f6c212849d05de149c34480c692b313d430a8df90726176a12bc95b12be1f9c4ab825712b134b61fb83e31a590f7e1f983f107be34ba344c6891c9915661c9853f017602dc2ac84ff066a0dc41d145598a7e251a1c9c5590c2a13d41c945b591c60b4448043938a7e19141c9855a8ab3442c2ac853f0c8a02f415180bb055207441538289016e064c0c384a908e211cc2da862708ea05bc85584a300360f7407b840b00be431401782ef0a5231cc804902d176630e45af900f0b6d0bbe322855a818f3d843ad81a1018e362c35882ef0fa5156629f8645055202ec0c981870952175423884730b6a189c24985970a4e0f5c2ac80130756018a7f0c19d091a3f82885c399221314fc3228d82992f24ac16b87d88f7b1ef442282f110c52c2e5858c75070a325a74dc63b1d3524fe49f8fda9dfb068477e51078c8a39a2882c4850e853de63228f7888db18f423650fd8b2a43f2881c69f0cfd440630b85f8895b363435b44338c5e12b20b9c43302e639fa87fc5d71c69431e2c7828d0b5939ee30a85f89c9f431c73d8e4e8f2b173c0d1879484e706846b4808d04e543f61dd86d888db11b47e950fb81fa05b287cc53f0ab5109e24c8426a1ef307c5d8821b18b543d660f8bb104322c12724c2d11c91179e2f386f097132e5c5c483e51a593aae29b8eaa970b0f7c5c250f397621cd462550f1834a0594877c185024d43b623a8edca1d718ec2a550d386f234227fdc2230a610f1e0458808800b1c8c00283c69ecf3fec5df4f218316189a170c5c500b50a4e17082dd052503fe0d080fe9673434c7b34b2f9e422ce4691837f165d2ce61bb8385167143a628583770a41439e63d83771921439630a860b0b85388630a85f6890306847104257891e067431784430902095c25650e38dee39e2870c0ab1ccf068473342fd834e0bf229dc53b1d1d437e10182389fc3022c7104f0b88a23f822f5c2d10bd535760458f0a87d7354469883eb1ab943760d085a49adb02f46b64d719ae2397286dc2a31d3d3a2e28b8e8aa1b3043c1448126a1af069478b50d5805632ba869c2d71ec13d9e7b38f60a1a306a4324829d06011e561658794a19f114422589629dab3c9c34a8ed4a19b41a46df8e50a19700bc6574f579eae128a864c59b1edd336e09e8cdaa18f0b2c2f54df7891e06746fb50c58b2e3dba861ca5306822902860c30d068942fe29f8a8894673cf451950bd85a61da285dc44d1061171e31f85c6a1733bb415550b7893e42d60718daa99bf0ddc66f4f8987f226ea7a1c02b0475357e0148d5e896719fc2598f889abf3d0c18b4aa19542357a5c0c1a52076049a5bcc17f024d23b647690b516f20fdc5c050b587f20fec68150b38d2a366a432c44d08862192858c215013941c6025802b20e142be25184a1215b117c21250ab9c8a1282854c44712b1429e4f9809ca14b08ec0388234a147183430e856092e30f944b84a31855e28c40d750a18422083403a8252a13f) (q (ReplayFast.packedGroup 6 0x601f8043035a2b441ab81ef15b240140688a5913e2000427989d5141a058c17b41ef807e034452c89a713e2010c0688a5909d63f3c5728f9714ed06b601f80b186062b4201fc03f061207bc058842d159e07bc021833b01a2296427589a71f9e2b545378f9713dd00fe0f780430676034452c86230c2200fc0d689a713ca0eb41928373135214ac2ad43ad81a229640d689a713ca010c0f7833b14d50dce0688a59094e1294192809f13a63b3a0d6c03f035a010c0f780b1085a0cec18580d114b2282c01482f7028a058c4f286550db90bde02180d114b2129424e809f07ba0854298403f83de02c421680d114b200fc4f28001134e274201fc04303de0cec058842d035a0bdc01f8a5d03621afc3818373075a3f3c1e28a130b3e24c21e2c04303de0cec7fd8a65008607bc0d886bf0e06167c30c43ad808629740f781b10d861a1c013833b016210b40d6803f15be282c2cf8fe71cc2200c2b28dc31bee1b7201fca5d01a22964275803f075a282a0d6ca5d03de02c42168043061613cc32a81b10d8619bc2658043061613cc32a802714ba184430f85bf1ebe2b7c7e781ad15010dce0688a5913a213ac7e789dd1eda26fa192c0430616195401380d114b2129425081450db907be021832514ba0d041b983c5157607bc1d68a05135213cc2a28027062e1aec327871509962b0a1e2c32514ba0dcc02183411f9a0d3c1e283ad141229ac27943ad8086077c4dd432589522a4c55d8309895242320f7c0430616034452c89f707c229b2058c1ef00860cec20d83ad061202c4192835714d627ba192c0430676129c48440b180860cec20d83ad094e016c484812306ae2a1c56285a301623f8c56a84cb08b10c2652e830913ca000409183250b4e016a192ca851fc62702184c043064a0cec1858655036238e44d586b883df010c19d841b01a2129c30f89090f1a07bc49783092091153602481f103a9116602183c5141227348098a2e8837129c254891e85ef010c18580d114b227dc1f0865509d60bda1e2c0430616034452c89f707c213ac56743ad875a129c48943ad894e12941ae892c83230cfc2cf842d000e2642021c191097e1844021861f0b7e29741d683c51ebe2b521d6c191078a2b420c8cab10086034430884a70c3e0644222845100b6170c184c2a705121d0c47c41918612129c0c8825b888e24220c8c0430c22187c0c885c300b506460218309032227dc55b913d0512048c21289e9077244ec02d82a711e215e406680d10e461ca434c8e1104b603b416482f28613010c308861f061229242df43099492010c55b8f5f14b907be06890e08323010c4fb8ab7227a034430884a70c3e12a40c88a5d0b7e167c22c857913321c9432787ad21c21c520c8c04313ee129c5568357120e11144914183888a267a021c0d114b206440c184a50992010c4e381ef024e106c36f41ef81a2296427584c9155e132c0918a03156227a40678655004a26743358683097a07ba021c0d114b213ac2648aaf0a9a106c4f480cf003e0f744c383090322060c09380ef0996199c3358a030db61a0c0d5864b008607be52e803f03be06e2021c03d13ce0f740688a5909d6132455784a915262a9c1d6804303dd15362a6800109922ac40688a5909d62abc2548a93154e10b42538a491246112c4d9454d89922ac432a84a701a229642758aaf095215345498aa7085a248a2a6c4c91562129c52e803f08b22a9449e8061099615340ef8a02954b13245588a5d08b20c9401f859d0316132c501498780d2019c4c3493192623f9a536c4eb157929ae0688a59200a2b3c2758fcf15aa3e5c5374a4d8cfe193c7cf4a43888e248a4fbc0d114b219545218ab713ee0f844d38ade948719540688a5907ee0f8c4f489a7155d28b6223805a943b08ac70741ef94da07bc50e445986720d0422c49e781a2296420b8ab083df07bc4e5454d894e21942a64715864a279a001c2af0005116638a84588627009c36e40f1804e03c4706831293ff10b46e949a180423d4a4c6c88108f6221a4c3caa9016228b24bdc451088e25ea498c5670ad224c4505457b8af612dc6fd49319f9e27fa30ccaa51e9e29aa2fdcf691b5d15866d38ed11ae9153625389ed10c10bde00089d0831700947ff40d188ea186430884a5095215342b085fb06d614ac0688e29098a0ecc5628aad13422b3a068c4750ac218640c1818b05ee3a644988a43094a034422387fe926315342b086190c2211d42fd852b09520ecc5684561948611d40c1818b094a1ff474c89868a9b290c252898d156a24c4526854d00c2188c30884a9075e3af4543454d956a11d40c5854d0ac23ece0158fb300c5158623a818b0a9a03f42528a4d0c46184425389d3206a12fc1a98560932b0054031493194861294498898d922a11dc4884931851206440c18930930f290c2528987090e11dc4ca4987931a11ec4c347fd9f46200423d87fc949b26a45264fa388fa123c4ca4ad38a36246a55aca43094a3f72524c3571559290e7d18a4314920dd455a89a915592ad62628fa3148626a45694a43948612a4252836b1491290e1bd8375148645042a984bf1569450631186110abe13145564a4394860dd431186110ab612a426283af1559290e8a0837506a6290a8a0c3750c46184455683550ac144fe0078fb2a27b159c2b4913b955e) (ReplayFast.packedGroup 6 0x3a0e1a58e829e2f0d447b74f0188be102c1b8801907b130de1f78c369d1b18cc7464bf7844e2fda772c0e120c9062e26a818a9a0331dc6468379161933ae3e3889699bf2ed46408227161133165a88b71044e2bba645ccdf19d530fe0d28e37135530c66808c311a6a34cc5188cc4984f31a465a8c3f196e28c461349ff980e322c4ff8cac92bb42a44ae407980ea01e41e24ed198f62dac5df8fe5196d3b3e2128429092a0f6a75ecc8318762ed48898b609d6b00ac04d89958022265274cc6350c5e259a748cee11a7139ae41788b711e539865868c77070a328a714c01503a9383625184a108c61092705c8d9134e23ca670c37719c12f9e5f381949bf7037c0ca4df7942a07744fd485394be0e144dc47b98f72214c16b88409ba72fe40f08c6c9b8717f488c849c9b83130411d4a9586762a526ded0cf12a611344a745018a022b1264bcc9711ed045e08b843c958b1904562855a9b6701e410942599e32096249ec3411f2d060e49e844b08a2060a6d8c7d511e20b5c48647b796721eda230c4a308c210926a1c0dd07b1096612c848709122002690c62f0bce12ba3f3c5010a4e15fc3f34b5396a60a12685c4c703f13416087912a9327221c4c98874911315040e9486d93fa0aaa0e2c889112a07144364cd180a20752609cb5103be2d52605cbb3100a317a450c13711412f2625f8428974f13fc851904891170b4444548b78522016a3e3c7c705ae22da447c2c9111d264e16b87be9167175c56a48af8baa07ba450cf21026a176a3e1c8a105ae1f0a456c8ad17922e9c0f08bd8915b302c0f181dd1825110e4568cd1088622ca456c8ad115d0bc643a888705e21efa290c9930a41334e516887e99a31134456c44711592b6e2368874914b2b6c24f46d78dae2292666c853091e1ee2605cc0b03be3342643c7d305aa1f8a166c2cd0fa5307e7198b948fa30b1c16987d097db0ba408a801b032a037c1434be78276420a3f8c48f0fe125a64b4844712d92f962a08eb895fb2bf457b4be3977631dc64e8b6714e23e225f0cc8518ee0cec64e4a7197762ffc0ee8c5090ab0b9c0ca48438afe17da412c60d14e1034e6c4801b01a6049a100c84310aa08044124bdf98922ec41128c5a970301e400d484d909a110c4254b79838200441b742bb85d204642cd8195057607ba5a9d05d13f9014e029805b052236ca59dc48d0e852c064b787ef091e3b744a64ae9960a316c1148c488d931b247f48b3a929325247b04ae59fd6320210dca2914be086c4fd4adf80f2084410781390a8240e24a4c2d305b20b344a44ad9893210a256ac6410bed28465088b9495a328a410b89fa959f2eec10b8c24959734845808223043a2eaa561c2151ed62b0a363c6c717662c1c1138c6e958b15fc54d4ac394523c044dc4abd983e316c1108b049577016c2288906956f06345bc44a785d6017c0928e53094d09ee0c6827b04a52ad601580628bf7100c2fd4ab18c6616ba557c07307512ab61ba8d429553187430785c2954f42d46db418f8c42063c21f4aa589961712550c6410ab52a1e322911693db000419a41ad93da06b24eec01513b92a1634a83b2950302ac7f049dd801e277253ec48f0fad29de53b8bdf067e2f8a53bc34106762f9a537c7c9154129b601a8a8e94d703741eb4a65827611c252ec583153529661a08f288b7316cc2dc81ee94932fb45f0833d17c928ce850824e945f01e41084a1380ea02fa502ca051426346c2d18d10942716842d38d12941b184c312855a941733fc685833d1a091d86047808d0ec128260308dd6940f2b347a04a0599a633442cf8ccc839316840e447e7a1fa3d023d1c0890fcd1d7e3d1875e940736240ca49f78c7e17da4f8c1d71dea04540ca49dd802e40e23f2c9f113ba1f924f8c2d505a61fda4f7c16102b606523d1c2d521791d7e3af82d90f4527a62698a7c93cf0ea41d949e5806e2a3a4eec2d912a92756092811f09492746092811f0329273610785ff80ea17fa4e3c9f905852706252809c937f130c2e249b39dea06522f2c5df0bca31c24d5cd891b8126a64388875134f0a3402d499f990e328a4c3c07b032924c67748864925f2eec586822318c924b6306861d0abd248e7b981b6923f31a45878cb7196a273c65349098586098245ac8b518b523fe12d805a8d9b142c366489d80f601dc1e241e583ca090a32cc65901d9096e228825a8c8f0a9c32385c290cb3ad444f84471139218609e880d8272006a401c44511f11a66019811b0242129434c809b02ae0c923feca891ab51eb616384b08e2b0ba408681948df30a8c2cc84fb0b8d1b7e05b83b48dbb082409e8ee504a11a6625280331dc2026a32ac10f024d0956729825480a3014402681948c4f038c4de462380560854547461f880639ac37c46198bae17e2308c0790329014e413805b051a20aa000c00100a517fe0008ae88b63000451945658002435a29ec0011701082e000820a89e7000429e44eb8002281a254c0012075129e0008aca894b000479e445980023a4220dc00120c10f160008db0875b000478b40dd800203721b9c00111fd0c960008e0a861300046de4303800217fa17bc0010b61034e00080d283df00043134195800206520d6c86510c10346148844d125102c600080530665010e40687fc807f008400f8b52800300fc00083390161))) (q (q (ReplayFast.packedGroup 6 0x440402d859f190614c45e3510198fe2dbc6608f971885354e7fb8d52a1f331fc6418bb521ae2d82873c97309ca25d2870ca4114a60d0452d508d993a423463b50d383e607b4823505d8246428a814c34f076d40065a8880516c12bae499905d15d5232e16488ca9e1f0934787824e88af318c635845718cd3f96729824c85a313941684bfb974a14c45fd4df18c6a16b26f7cdf104a5329e62f8c71219e0fdc634484f82d638746d948239266417c6b643e7921a40a465383e718f51dbe420884f0ede37bc4114f8f812a025c00d4f6182da1a241ff8c9714ed2a2e7e78c7118da31a462f8a8b18713bc60c3817f02c93aae261816f084906160c288568573394c128427784ee09e415c8f210329242e17282e70b692416482878711e23aac48545b5967216d47b04d49a06e23fc6a44e7b816e447a72ac60f220134ae3068e7a92c3258415547a388ce1e8a5e9c8bf12161e1c69588f095e339545788fe517a539568698b288f3f057c0ac81948f2f1e7c3b282c90f2d35562cf90009aa71e2c47b88c3124e34ae0cf8d2a9a07113402d42b9832a0ae44064115822a0a1a5eecbdd0e6a340a23fc47f0dc50fae00b89ca87bf0f7c1f5447b925611ec49243e9924a11e448843df87be354c1fe83e89aa70f7c6a98d349a7711dc2438934922b121423b891497cf06945f34d2da0d236ac15543eb87d634b469d83e11aa934ae29c8e948a8f13942a34be782da387420e4b7b8116030a578caf106f22dea580c8370eda20841e387b491b7139449347ef85d60ecc3f78d6c87d30fa469547ef87322f9a171c8c31062249c46d82e30f150b463ef893905a223aa3ccc7ef16011d9e3cc82c90ecd3326664881299eb05744e04ce582c2056c2d84ce190521ed4164882a96632cc42ae4cdd9caa016a598d0f9075d2c7e6ca80528bcf179c3a188928bcf1d0c2f34a9183423bc22d4c635152218d42d445fb80b623dc14688da816303342fd40018002065405880b700352b1e0298a388a4b2b1c2924a67891224a2308c0750c21235e02d88d7051a23c23f2c30516611f0e582838318ad1d863f287c2860b1d8418247bb8c6e299a3d1c39903291e7658f88128bcf1e8c3ce44338c5e179c21945db856e176a3b8c14109351d663ac87bb01121dc266ccc7118de177c6354aaf80da2aba66acf8f0f092c8e2458d2080ef01dc0ca4b1f99b220ea42ec85d163e0e0c1c28cf4963f2c8c1c08b1e8f831f04045877486eb0dd466a838119c10dd666e8cf506ea339266cc2d51055335666c837b19a92c66252809a90bb337466c83871631213642e884c9e67439c65a4d618a82377a66bcd611059290e02d844d148529d62f08a749917322c66b429985321fe688181b8811f1fe4047808d0ec91fe63fc80890f513a4e0b1809e865f4174197485d888a112c42e4309806601c47ae8d89061128b651688329cff11d43a14d61916e23c2664c8b710e9290e521805a817702ec0ea432f850a0cba3acc08f011a1d625cbc479095d2e2623d8f331cce1bbc0ba86e91cfd158e7938dab1b02158c21d4b858a723a4a406c0db04c90afe15f82c1041220324a6c4690845187e6648d610c3e2e7a486cb9717120fd45c247ef92de253416b87ee91cb23944864dff9bfe0dba66dccdb003522563a18894a1af167c0c548a191e61f5c16b891a90c7176c2dc4845914205920c2c863226621120bec18502f93216650833f1909118e2148463084911ce09d84729bf73b4c02d40db81b637ea53bcb5f18be31c430f8c38949329dc52445c18c42184c2e0485588da20aa06fc26301be036c42a8260a06f016c788882d09ca242a788c4e9206d118e23183da96232c44584913518f92c46588838107062c52588ccbb070a2c42585cf111615433e5d98d5f18bd431e31f85c0954b130455250bd98aa312c85ac3f916b922be32188aea15b42b42144ffb842a3fea854c92911ed3f3e7e7802700462bba4f0c9e112b1428e63b8bbb194a3f945b34c0983be302280bc049202e428620d81d6a11b0d04650506585b20b4c4804fd581ae3f521eac3d5172922465868c8d06fe328a1becb0d191a0df464f47f7891a1fda3e1c7c3112140f631f85f89e2340f47888b14a07b0ddc81e506187ae2e5281ec37f161140ee63d8b0f070a32d215ac2b504cd2d364998b4d1ad940d624484870fed3e6609a8db29d7b3af44028319178e3e645d75019a0322f12809cd2f1b020d627ffd05f02823e0a7fdd1231af9354e1f38d5298a7312c5ae83ed18a53fae81e8feb18f60ff46584feb87ee0fcc63e43e587ca2d424dbc9b70ab20fec65e4fe983020592601cc031972077c5e04f699ed231fa769cd7f1da631642cf8c5c9fc7183417f4fcf9612007c5b0422396262f0c1118c6c9f9b139462c4fa39766400c62f4f9f84222b2a7b9cc77187a329430f8b669ed32fec0ef8bb49ea7187c5d7498b9316215c2728988977f2efc587822318d114862858520983f0f7460f46738ce60c5a791cc4f160a0de46254ed78f7e221c168887282fb05f40b24ec185a63b0255cc10d1e45001e19f80068953069425445198a322ae23e8c7d11dad187e013861e9e7b12347d14ebb8c6e431a07cc49501f139367648e4c9cb3100c72c4df79bee28e2536c22b14d91b7605a86dc8223044475d4e3d8c6a38f278cc029062d) (ReplayFast.packedGroup 6 0x31dc64e8ca120222d9a10bce4f0986085a15fc2bf14651dee0918908842f149c69d8efb024a0aac1748e5d08c2048c02f80591a763bec15582e90a221ef413a8217003609942ff877a842f42dc7ea825d183e085a3decefb098e0a244e38acb0bfe2b7c3de8210938f21d443c86d9110d1dee09e89c6816702a4059877a8f7b27e416044618986057429384c30246154c72182891a760ce423084291da2131c092805900be0d3c75589fd224a3d8413a8c1f1ce606b43de44619da20ba469d8553098e153c2aa8339024a016402f8eab211e128c2508e0d084a0f4423087151ca607bc4e6827915964172768ce4305553aae0928081015a3972739c42904b2300a727cd3b0a5d390e77d8d3b1dda14ba716c9bb1ea62d426f9c3f916cd2fa6495913911ed1e363c6805a95a732845dd81e318a11eae7398df3132d1da6247848d0f551d8e3b1848b0ed12a7e1ab81f893b32e4c4ec8be8926b010c54f451b95a6146c23c89349a77130c69d4e23833e40c26f9ce73091a203a3c6c4470f19282e505805a81ff02a407f4d3b8a5234ea521c0f50605085e52182169a7734ec0ae407980f203da10bcd81042d34ee69d8dd38a5209326c0cd811222121c48d4d81890a122c4954d5d848e284a69dc4bb0b89305e414883b059620aa60ac4d509a630541f08c1688f734ec23d4217925623a472788f68007085c0014cff83c233fa518c34f05b5087e10f8a3083a301340e848af85ca22ba230c5d508c127367b589cc9a930fe471c4bbf9ba63122567c63f108529be1448a6e843b3194586821d1849248e010892293cf3bd40b54915910e123c3df42f185e22454643497982d204c409b83da922b419417848db9c860832249cacf18c9057625d815d024637ea0aec9e70a5e3bb44f380610976016c769828909260574263809f122a2efc11184c521763fdc46d491590fa21d484b87be8927131424947ef813e2b2c43a887916761efa249c9e70a5e016c03084bb1da6124c85c45e7869e1fba249c9e70a5e10a42498475084a12ec263805b02ba027c19c8ed305120a7448a8fb107660dac68085e7161924561ed8df3003203847118f9f20b90b363e888e3059a21d2044c08910f122c6046875a8dc742cc891447f916220321f4c24b072101de841807706e105764f3852f1a9235740b180331a562b8c02089791c0203f47168e171cea055c0ae8033013a01b438a80fd07d2290c371847e87d324541f44d5d93ce35244e9852f0672131456c8d811cea357272ec11f0f593576702814514ee35747fc4d818102131c0d284c5015a274c131810d0f5b017c4e046e394863604371846d00b60a343d688d29b0317ec8544d5d87fe2e5424b83d89a9306946a480fb1aba05ac02c8ef49abb279c2978eed00c235246a78e0501ea03ec26381591aba3dac1068e53078935765658cc90246354e0b888729a9f03d407d841d1a9e380472983909a9f10746bd810d0ac935264f3852f02da3bc40be8d3908ea12642b2813304223bb403084c71596016c409887d01a221d223fc87310fe21e443e888108fe21c267fc5a11b2133de02c908e99e343146324303838628541814ce99a8a339e02f8cb780b2006a5fdc49921f52f760d0878497a72c044174a0b99ce282c6744a85891a3572505c5a30b4e353a4f3c24d00b612ec769480b891a11e440549b799ee33c42cf8cf28fbb1f747ee46758cea1aca489c44712251f7623c848d0fb90c9e1938c9a8ab301240794401936e156465b840119611e863d083b683a736046b681d292133274482cb67194a2eec65090d717fd0936262824c8dc7238c47d88d50dc623e20e8c24703a123960e68d968f430d244f347679b2e07621d8c7670f410b8e636859f18e1093625d824d20520ec409282ff0c1a3ba415382e3076e35221d8c4c307611dbe1748f48876309341718995098e049409190290a5a085414488e5076231cc6a9876f04660204015809b015a018c22c8017026a09923b7c1fb045e084c3b78e651b62403a1d8c2150761239609180491c56272c1518c7320b90ec634a83b11ab6428a298cff71da22fec87c85311211093626182a5205231cc1448511049a0b8c5e9424d83da1a5417190290a5a1444482822f1e1e093c12686170762061c16188e4920b07b40f982e3205214b410a8233040633fc5058a850c1e39744824a8582463aaa482c1ed0d2a1444472cd5b11ca2412505c1ed03e6411c09181ed0d2a07cc0ed82a50b6a282c5ee8d9b15092f765ee905707ba433a67fc1ed0d2a0b8c1d84ca7803617fc7f2490986262d42171c12305c60ce410a8ca70986407c67f84c7024a016402f82a3211e3bd40eb822f1212354a755c24f04a608bc7784ca782460b8c29683392052085467f84c700b2442415382a303ae130c6a9816f183e109464b900f194d354e7fb8ed117f643e42988b51175e3e5c5e34cffa1a60b8a578ce7b074d2a165788cfe85c7131c02f806100b2049408f812320520d6419c821509862a1414e87ef00b63fdc76882e31d56440a542c4c300be018402c812320520d6419c82150a220a2415589fd20ba272c5428d53084a36fc6f987911f3941767fb905ca22731fc6af8bc287db444c5b38c9b07da31da889cc771f962eea82ed1031da14076025834f203940a626184c720520854846905ca207)) (q (ReplayFast.packedGroup 6 0x2c0a459c4bd0a5617f40b18dc089e7153416f852b0c8222cc27a81f70556280c17481a5021a048c71b80bf032a13cc30a8b0e940722cc16f86250a82368c7c3853f0afe0aac086823b012a02fc4f748b3916618942a08da30a7e08ec0b0815b012e025405f8a029167190481088b2961f12f471a48b3961e126455086411bda0b7c27a84f7097a22cc56a8615173a0a0c5d0c97d04c92e76029897d07b2315470b8182961f2a84581c4bd0bf92bde04a89aa842f0ffc10b48e980561162159c927056623a20e3c661038d2a2e0108f75172121163248e688ef713d480f45b7853a06a406f45558d121efa198c02d024d07f60fe88e684ef09dc26283310a9f06141db443780c20eda198c4c30976171413b815d076d09de25d808f098602c62e28dfa811f048c09284c3098a149c144822d011e3fdc43e88f71256244416a8be8811f08b404784c5030a149c2aa854f098e130c1ee8425085202c404089d3013e1c6403680ad1d9e056c35140b1898a130c25d80b1205e179c6398845086e3dba058cc5f18da31a41a08a8a811f12ec26184c7098a153c2aa8527030a02c413b8d7b04c605bc3bd8b951d9204944e98d450bce21f40478b0684ef12ec26184c7098a153c2aa8527030a0a7c058cfb30246049413b80b107d625f413190d104f213cc0b285e7201d02c60918fb30a8a3f3c7fb833101622bdc43b40b198e616dc16d8c7f1982310c5b78e2701612bde481808d0f0d16de63984e91ede41fc02d433196262c245878341066109de09281231f6609dc7fb88130eda20bc0468b0315de16dc57b4277905a31cc8708dc5073a09dc06f43eb87d626f25bacb7517422e7465ec5c51f2932ae01781f5195d013e34a804e992f32ac8894c91901a36d41324a89951226c2227c30d089e0d1a643c5e718912d261a68332835f14340d7475580461d5441c4b4598963f2c5d84439968a2d2421c8d3298633634061419b83361acc37b8e8e985700540088dd096930e0c1c08b48972300840db4af39b1208441078e530ac925f6009801700c502fe02280be86f32bcc5c88379170d0cc658b8af716262c24587859f066219ca40fc81f18d90f361e6804292cf31dc6468ca516ce328c3f0850b0a451fb63038a988f8f0dec69142d98f8e259c16c87ec82571fd44a9897d025625fa1d6c17d041605f41d645e58bc6179466148999976178465e419198ce31a46378c6118da064463845db8bb607ba445c88b1131307e770812686db305c1b64b9f9b023b74479436d9b020db23b8ce050ee12d3e23b888090373abc52a476f85ca132c3b741c5838a206a56fcc6118be0cec6344a2f945e2b2a56cce3f1561217e6288ca103c22ffa1cbc575107501ee1cb807a88d70ea403dc07b08d63c8240fcc2b1982310c63f8cbf16de100c10f481d90be3f5c8734815902e206c40e8815103e068c2d24aada0aa221a53ec05500352736718882a88d711ac1b845238a461cb46d749a7934e122c4e649a794fa246a46ec9a711b9264e1c08aac8bcf179c4c942819d720a02568cf2d18b528365068b33169e0e045a54a0d941a34f41c18d62941b0e1c1c28d36901f169c78247c78f8e0b54169880e93f315940b481891019273624687e2933b1d0c47e40038a1a000a401c743100623c22bbc59f0aed25766698460856b036c15a480b8f460ea23ffc7291c2226723c6c80b0ffd17de64089bb178916c66418c231876087c64043db831a039473d40dd824603721b6cedd1055037606e818509ee157206ec0dd030a0d5c178c641204617da06ec4251df603740c289cd05e216c44e9836d07b516c621482f10a4212821b6c061069e21b2178c42908ea109477d80dd215a0f3424a8185139a0a2404f895d05e231a2078cdd904f2050206ec0dd030a0d5c8118e3481bb0d5c0c289cd1df610a423a8425042a0eac1ee833920463ce450689f9010216c40a28495012a025c0ad816106da2b442a08e691dc628dc6cb86291b7e032c1e780dd014a018407884810f1903c62a289611aba03c2568c4291b12016467245b193f23bec21485b10a8227cc6e545b19c1a01847bb8185141a27341d582ab021a04942d849f993f2148602f852093f306144e68efb084a10a423a83dd0512128485783cd13f22576585874312b927e60c282150a8a3f3c6488cb50e4231ea4e6c4ff1399244e489805a939b3ce47bc461f824a047c0158b1881e303c4618861f06ee180c5c84521834a33da078cc3101e22e7c2908b90938f31dc6f98c9c822f00641e78116830b01840c249af91b62b2a44ac09f02c227023f7cad114791ef60e586948f3b1d0c47b477b9faa098a2f3d065190d0c7e43d887910ce220418f8872857f027c0198cf4842f085c5da8b61135e30ea10bc9bb1c5a2f1a0c2c4bb0986085c19c82a3098e38ac3bd8289042e0a9c15181850a4e048c092811f057e407c10b82a71a76048c7fb805f00b2047c09284c7051240f423a88951d56179c3de42bf80be016469d84c7084a2b640b785e711b61fba0c2c2bf042e017c02c8125024634ec15384c7054638ac75589c70f3a06124e3cff7098e423c64b900e857f085c02f8059024634ec15384c71536407c1518eab1c5610940b784c705120afc4e387bd939a2b2a0c2cff7030911864948874842f130c25d821708c217740918339194a) (ReplayFast.packedGroup 6 0x1762082c339105e263c0d2876d001a03f40d089ad09561bcc3728083018218bc39786550512041414e8854820b0a2402d882705562a5c16f90368183436c4138595106619541538b888107051400683dd068603b470887290cce20bc3b6898f034226b425586f30dca03f40d283b90182020c02d906921b620cc41383c10b260c84096883b0af20412096c5810932108a082c7470e8a17347c884328107263c417876d135a00341a180c1019e05141ee80ed0cce1b6c0d084ab0de61cbc07e81a50c6a020c1e485670619020e4c7882f0eda26b400683430e8e1d14041812c818315bc41a4083820a05dc067814507ba03b433381a109561bd46c58179061e192c04180c082f310c425586f30d960d12096c58d0c6a00341a180cf077205141ee80ed0cd61afc334869f0cce20bc3b6898f034226b425586f30e5e1b9437d80fd0e8e1d1421a832302f2286441a812d063a109c0898e13102505e6417876d131e06844d684ab0de61b942c684350c6a051400683dd068603b433386db0e5e05e46d48f3f067a0b720bcc83b105e1db44c781a1135a12ac37986e50b1a10d419083230c6a00341a180cf028a0f74076866b0d7e19a434f86670de21b4c39786fb0e8e1d141e0812d0dfa0d7c28a8388825b0c3c0d8864b0b5e029c096829302f10d0e417898f135a03f45cd83470992102c1a1434781fa263c19c882f17260d1c5c68a53034a26b425d8b9b1d66056c4744347995e28c401583788687003407e898f034a0ce45298b93084a108c1db83af0a7e0d0c4be8e830062047c73d880a868712fc5ba431d801a03f4417898f135a0c745cd8417170d0c762b883b9001a03f41ee882f0eda263c0d089ad09561bc436986f30e5e1bbc0d281450e8e1d1407680cf0cce19a436d869f05ba160450c805b106a18d418683c91e7e12e42c684dd05261bf42e8835f0e0214241c4430d8ad60f042d690d910650b760a2800d07ba03b433380cf01fa20bc4c7876d135a06840d2833910760b742b684330bd2145c28e8837102608b460b82e7026a399404b845885bb18bc36d84ab0de61b2c3a3874507920f2c2e684330a2a145c41b86fd045a1644190882b06860b742689114801b20bc3b6898f034226b425586f30d9620c418e805b061a0ee4834883307760ef441a8a19001a4302186c31d00b620bc418830d0eda263c0d089ad09561bcc37086e5034a1014203857101ce0d1c1b688330b2e043c0938647051221521b6c42b0b2a38cc7288826868f20bc418830d0eda263c0d089ad09561bcc370840701ce0c7402d86e5034a41a4419859521b6209a043c2a30b890036418831d00b60ee48348833077620d41df8339110a20ec317882f061a1db44c781a1135a12ac37886d30de61b2c37b87470e8a0c8c190842f06da020c043864b001a0d1c383867b09da172c2a28533076e2aac304436d907620bc418830d071a0e2c28b835b106e3b1c16f836c863b20bc418876d131e06844d684ab0de61b2c2278831105e1db44c781a1135a12ac37886d30dde1ba4788831d0ae20e5c32088bb15aa20a47618e4b10692b5687f85d710262b540468511071922ee18e882f10620c344c789ad067222145e48d30863b16744178831061a1db44c781a1135a12ac37986e1067210141dc8885063a20d450c85871a690c76417876d131e06844d684ab0de61b84418830d080a0ee4788872f0d960eec41990c1063a0b7c45d882b1d76209a5e4c82f10620c344c7876d135a068425586f30dc21bbc3748bc91b4a3c4431a86cb0ae20e5c24b8835077620cc08790c1063a110470986151c6a204a6d2c82f10621db44c781a1135a12ac37986cb089d2f2641883b9080a0e5c24b88351f563b0c7028828935b11e424288350ade20c24c7c98f08a2016a4c7c82f06722f2441d89ad131e111441981a501fa393432a8b8990560a2436c49ad979220ec19c8837135a11144198597021e41a43b68eb7077206845c4883497930ce431f89ad088a160424c883301fa2f248254a99854e016c14e88270b1e0a243b681a115323bec788435d8eda20dc404882081470d7474e80a31d191cde78987369253053c4944d4b810208ea6a3c8f30fae0b2447343c38c6a11441e14d3d9c362b348504d23831a33de01589c099eb0b941748ac699cb154c5254c1980320044104825497d3100c7374b9d84d20a5a581c351195d29e61a989f4949b07c40248ab4940729346c9445f88be417a4ecc3f904da369407646618f6a0b5c41543ef80d23f1c33088388227131426484cd0476409478e85fd02c6409426684f31db2378c04b80951b122c3c0a287571356044c030805907a6006c53c80cb13960fbc80681ac87df30646a38b931a960fbc4ec44f38a5a12f42fe8a0302c2058c04a809709e636240a34a7981ea29e253dcd8913dd280e2968dc089e714b425e84f292cf31dc3f08ca316ce32340138a7a89e713cc50180970bfa056c0b181611606378c6f284bf042a177478d8966961f18347104b0393ee13ec30d8458940712ec6e048b39a7608ea2d2c8e317ba23ec2d288f88ccb06247f444f389ee13ca1f6c7e107d913ce45983af0cca130427949ed9bb62b52459c4c10a5608ec58788b3140612fc04080ad02c2056c04a853f0a56175c0058b03032a0ea488e89ec960702f47c64a038a56))))) (q (q (q (ReplayFast.packedGroup 6 0x76c34190851f6503ce1dd8c9506fe0dec5a583771a6e353428e81bb0d0a3844076814503761a0c3508ae703660d4c1b08dcb1eee03cc61a806f00da076c2e489d1047a33cc7de83cb8b462e721dec0cd0ad23f121ddc3bb07790efe24c84971f550ef664a837718fd0eee2668bc285ab0d4c20589b1151240741ce82d50f410e861f18ff4820300dc20c816302010e7e342802512e10b1e1638b3e857f12ec4df408f8a52023a08bc12f057d004e0098116872f0eac8164369816e0da2026c04d1ab90e361a88caa871715fc34943798a560de21c4c08109010de6279836d8c822cc21afc53f075d0d660d289e686ab0aa42e24347841a084413d8610807700ec2098e70868b25f413143438eb21efc6c3876a867b2eec2b08c768667198441d423f8daa08fa191c33308750c866248c6d03c62eca18ec6350c7a254a18ac02b0552018a187cf4b01890c361ee906081d7007c18a86c30cde1d5400480ea85bb0dfc0348a550d9a142c1bf82271516120c40d42d588163cea167c073005629ec83a42c786fe34fa162c48b0fed0a4e54d894681cb03946ef427d95ae278a12fc16d0f7d087e66c85e51131086e0b185fc82033ea408041f5887a34b43068e5a831f04bc34c418b81b233f2097c12f14c6062c0c7821b1481062e7bf818b13f63edc0fa8a35147a28a410f8fb883eb04bc531418b825e298c7bf8a350316058c0c78a41005206cc17382e5032628f40dc86830e063ff42ee85b48317063c7bf8a41025e07d40c589fb0052298c51a8a5707fa06e434187031ffa178c51e421b87ee294a0c5c081031e3dfc520818b025e3edc309861b0bf20b9c1758a63146a295c5148a3d07fa178c157821f0f36252c77e88cc83eb076c7bf812f142a186c30982e90c42064c26389850bea294c2e18a63146a295c52f8a3904d6177c2d18944831f063c2668193824637da0c7c193025e0b940c7861b05ce184c0b185f9182e28f20c9c18b0c4a064c84087a11495063e03084c5025e00cc18d861b0c26062420984190bea11bc07e890b1269062e31286130316156c0c78123142a070c685418f831604bc7c9861305d2188417285bf158d062e09186250c26062c25d855f14a604bc0198f5516060d5c0c78851098237da0c5c1f503163d740ed803319ca086c25f8a4113f64444340809d0e2201cc12f418b83b607d46728215097e29044fd91110d021c440c5825f8a8a291c8748a5e83173e1411a412f899604bc0918a38825f062c09782e905ca0a247ac80528317062c2dd8033025e2c0c0c784bf1482294c6fb8a4b05ce0b941ab884d01fa16043db8a951059062e0978cf505d235ec50a81c30c420b944b0412f824628540e184bd03f104b60d28ce8821701440858289054e16cc0e8812d0ae211d40c5825f08ea125c3ce899d0e86238c5ee88f311f6169431c812f0ba62df422e88f484bf074423a810b054e0a2412f890112721e4c7ed90e30d65097e0858289054e074423a80510e8611d42b888e311fa2f742e7873b1a41062e0289043133a1d0c47188f317ba24042e785171645051e0a3818a83a306940b4816d00de04c40158cb68317240444382c711dd051e2ee8fa7059e0b54471410b828e0d3c03081a5024e042c232805f1b120424087812d0b8a2b3486d83390b3a1c9c0c582151a7602546cb84cb1e8e08dc7e7901b00fa3f64585858321e60f5c4da8c9707ca305473e418b828e0d3c03081a521b601440c58f47169a0eca0c5c12d0b8a01842658727028e0d3c0d2812700be3624084810f0216063456680512036377c0c583690752130c8398ffb0b0620520c5c3b3028f018409685c50996069486d83390b3a32845dd8b67031638ac5ff412d825a069486d8d2f06ae0d540a384c10525051e02f80591dea069408f8a4b032904b60d2818703260c9402f814500a20ce486d8ab720da0d5c2dd812d0036032c19c81451fee2d9c3018c76825b006412f8f7280a30694028812d03a2051c27d81a5026a0b9c22c802b1a710746028827d023e43940e8429386722f8a0e8c11f03a243c44638f1484fb12f4096c1a500a20504093812d03a306947328e37012e3622096c1a500a2436c0a08e1b024e063409688c721e104b609a812c8283014409a8d390282069408f856505ce348a0a0c1d1034a014408f856504fa04d47328e370e82025c0b482c1028202fc80f849b081a0f6a0e8c1a500a2436c131811f0aca0aa409a82e702ca0a4c80f8f1503a228740d2816512fa0ce40098325028a24242328531042a2702149c1a500a204d40b290db04c6274c0d280510992132c15490db04c625f40c28019023e159411a82e7056e080c2dc80bf07420e7c1ac427d826a18fc2eb8e0102ca00ac020884282e700344164051824603d409a82e7034a01441b983c500da35ca028c05102e506c603a80be82f304d46bd82bc80a303ec07a813505ce0694826871500a2394c73d8a130a9a386c78a417381fa03d41318770825b037c162410581b6041466d880c820b036c13e8987003503064308e1e81072e542128974801b20bc0d2898f135a003407e8083018220ec24c8d51020a19541448a9910a9041624c80fd034a25e2060c339105e263c0d2876d001a03f40d089ad09561bcc37280830182016c37786e914a60414419858d02e620d409b849511d2) (q (ReplayFast.packedGroup 6 0x494017845912fa32bc26684cb05120f5c23189fd22120aaa1ebc9730f4e23444a780a9225d020e6398ff71df63ce477484630f4e0f5c468894f01523a9c73686290b7e020a200c093194d0f2e04989c08777024c3d64383828a180a1bdc72700b50d7e0d2908e85d73bec15540eb8706053407541e983d20faa174c09310c6161a173cbe708210b4e43b88f105a61f52172c52b05e10b1e25d90fc857b1ecc3d785170f5109f63d889a30796258a135c203057a061c39b41bd812600dc58c413984061b741618233027206f400d81cd1fc907268528dcb047506de5538a7c832702a406241819bae35f20b2c541154504be1af83b6815b0e7c52840938126059451c84c10159024e049818114c5024e52981b713f6024c4f18025142a077c0dc8683073e1c0c5278f6d0d1e28d2049c18114c627ec0978ac30326296c4dc80211c4a28d40498a150ad2294c2cf8d5513420ce41f989f514ad05960b281b794b6064e25f809282cb05940c0c4c90125059626c828914c617047ca4093942a0b9c17481931472024c7bf89b9146a05941358a29147a0abc4694093836e060404984cb14c5024e5208023032628e40498a15039233fc51a870b0d1e3894360827d062d06de52080230102024c50a8193147207844fd8ac3036e19fc32784028327064c091809309b202b41638ac313f6290450a81df1f960eec4f141939482024c26c80ad058e2b0c52581930a8a153c42942c7810210020c9ca150126290426c80ad13f6077c888867f0c9e438453041898b1e37c20c0d0c3012502b60f9876e8127024c25d8a5a8127024c040812f080a02b2049c09310a629020b2c081025e3efa049c16505ce0bac52d8a29041a0bac1738f83148e290410a8181025e26e4011806903120514049865b0d0a13045208193080d062651e82e705ca351a0c0ca3d05ce0b946a3906b0cc90596202837b03f606040c480ad0fde02040b28233058d0dee0fd8a4105ca04bc20281930fde27ec4dc911100ce1a1432d8839028a0dea163c7bf058e278a110c05700ba006a0e3c221038e3ed2203d11113f510162608a5a880728fc5294401825e02b2183c02708060c1a06ec3af01ba0eca1f2c5e120210f6e0b68689043e100440343cb927e26621e4c5e10af50eee4e28a40875b16c462f437b85ce351c51e41e793121ea44ab885713163f6c34581e6869331b46388c3918be24f463443078ca20c5a163c14b14790a1e50883fe84cf012c1a5806283af3bc41d641afa1920a1a080c18f217900f64ee8062800f2dac01e8b6106820fdc08084c716e206bc39486c1062e0c444f58fcf07022d945b68b671ee228c45b4800716c506be01e8b6116d60fdc080859f098e2dc45af85e10af906ae4ea823882032dac2cf803d16c20fdc1a08b511e321afc35d87030c9e25645aa81ab1e9e2d6a01ec03d06a62d9a01ec4c516e213245b984cd16a2075c0808b6d0bbe10045b5859f035e0e1c1bd8aef16ce2d9401b8ed900e637945a082db08460f441c78b6300360cfc01e871b0da1075e0ed81df0ab22d520d7cb67035e15141db41af96ce13145b884c916e604045b685df035e0b6c5b18b6b0b3e0cfc4b7884912da14044b541af898a2dc42648b7302022db42ef84cd16a22d9428582dd0a3e2bbc389870f1db21c0c32783dd16d6167c2bb84b509d904064428b6709922dcc2058b690ace0f745b5859f0af213245b98b6b0b3e13345a884c516e2136439587250d0e193c52a8aef035e2d8c8868100835f134c19f84f0835706bc5a88029061615c47fb8b6b06823c64361868720f62d740f68d4103562d8a0d7c1eb009206bc0eb82670546016a133c1af09b215c417041ab96ce134c18581af09b215c45a880291e3219cc36185450d0e41ec5ae83b7030a2dc40d5821504d906be2cf8b6a83572dbc02481ab16c211945b341ab96a22dcc288830b00523c6436186bf0d0e1b9c83d8b5d16d6167c0d78aef198a0e1475e8d410c4e06ac5b141af9e3200a4361868720f62d74092811f13c633da0d5cb3516d1011e1cf8a44801314441dd81b3001229a464a837706fe002459982c7008e0eec0d58a7915e906ae5a381bb073e03cc5a14009992a0ddc63f80059942011c1dd800509922bb401b8f1d06a6063c1ee840b16e6355c067800919f6049408f8b1902b623a40ed8f5a80133d6c0ed81dd0ab23072002ccb3008e0eec0028f1d06a6102c00481ab069210ac7b7400987f62b74183867d0d0a1a0c3468e110d420f6c0768009019603340a28cc706c2372c04f8c3300de01b44ca8215035e27440ed82ad19de0f2c13343a18136429404f4349877606ac2168c88860f00946e68d0e83570fec0678567073e0f240dd86db0a3a1c8c1d040058a22011c002810186923b6416a8f6e800b0eec0238cb3020206ac64a850b060e2e3c78e835307ba102c5cc8567085a001433e86830dfa1c0c26b8b570ab207b45bb85a30af100162b38b7f1b9a00146dd40f388163c72023cc9506f6356464a837b06fe2d2c0c78c9506ee0dec69b8d4d1e3a32541bd83771a6e011c2648d64808f0f7464a837b174603cc1dd8571004a0ddc69b837f169600dc6a68ae7077a332c02381b90d0a1a0c708870301da15f40a285a3136e047c0928b18808f076c2328047008a3ddc0d289f887b700940778f5b0cd6) (ReplayFast.packedGroup 6 0x13542698f6f17f901061a0801f062e1af438886c30cba1ae4346804100ce35f480c80eb070a07fc7da91270121039607780a30106036c57e801f000a01040728c03029a13146be9019070e19647b240e58126020c0ed901b0062099c09280e506a6119422c804508ce0ebc09783a881df028c04180ef1801036e05180831802036c077c3fb07f2053c2648f6881b7024c041901b13aa00ac8588093000a00ac0ed80ef12fa3f94657808301b6406c6008f690682028c01383170d861a1c35c864d0d1a403c020812504da2e945db8329071e2d045dc8e15055a0abc6488bae81df024c041901b1802036c7b483410146275401580591f5e006a06dc4c5012600ac041901b13aa00147dd404197ea077c5d5400581060014805809301b6053c041901b180200142cf810b0056028c1fd811f024a010480c85e10afa1ca470880f901d90016085802b0106403c0028041197d00160518083178600940858c0101b6053c1fd82251b9a1a1434186811c221b04381871101da03bc1e48145210200120a7c083178e3024660410b8126020c57e901b0bfe028c0928123201e052c085823b0d8e1efc7788e65141d042e262808315fa028c807814b01b6406c60081231ed23fdc18980ed068219ac5e182230d0606ea07cc1451631036e05180db004a03e206dc09301b6020c80d85ff041e024c041901b1786076c2ff8c01021608ec015814f06720cfc6578bb6829f00ac041900f014630040a780590036032c0f38d491ed1079e04183532019053e049802b0106076c80d812508b2053c2648bb4829f028c0418c0107f20c4c802814f177a300c2068ee48217020c06d8bc3201e028c6008a1f15fa052c2628f6907f20d0418940f98126036c041901b0bfe03e4041900f0d6a1a1470886c1099203be051808318023da41fc89d91e3203bc0a58c73019641c457e40f9842a083a06dc0930106403c80d8c01024a048c602869501b616cc82682a701f2150452e824b0afe274415a81e7026e042c55f847b100503e606d82530b0603e20f3c5b504d6179a07cc08320360a9c0518c01180a03e423a84c91ed20fe43ce40f9814a020c80d82a7201e028c6008123180a300c1c9814f07ea1fac12b876481cb020c80640db8106403c05181db2036300406d84c91ed20fe426180f900b603941558961093e185430e8f391bde094c63981871c720c4c16080cd028a3d342728c4281cb020c34a901b023e048c77d8e5b1dda3cc4307840d201a094c1da818700be039207cc08303b6406c60080a301b613247b483f9201e047c09280f9053a098c13080cb12fa080c19c83bb0c06052c57e40f98992047c09282ab04f2079c12980f90bde161c20681f51bde31cc127820304ba40bc02f8e52849f09942da80cb070503e604981ef056e17b413285b50b0e03e42ed41e78126092c23f40db8992036c04181db1802028c60183f5201e053c7b481e7019625f419c860283cf41c4639831281b7020c60080a318060fd4807814f15fa13247b48a3b0d8619bc07640a38106406c0918c1316dd020e0ed802f01061a5406d83b10672016420080a3049e287409184cb000e032c26684c7023e050c07181f5066e079a051c4cb1536028a003c00716dd079e7e78ff7123e03bc333866b0c9a1afc4ff83171612320c63c89cf18bd028e3078e5b0106150434a80db0512076c01783b100b2100426684cb0c3a25847ea81231fee0aac85b826f04fa049400c8bed049609746df86171bae131c0d98239151a11cc0f3891d0f16249c05189248763375c2658125005e25f401e8fe50c3a183c54d82031572137a06dc0830d2a00bc0ed83b112fa358406d43b180b2020c34a83b10a820ecc42f43b183b6375c26584c70106093c1298a1d040608140528187177e3cdc74885b505ca17f45878f4d08ea36543ab8e6700a63f341d843d785223bfa041c0830693132c05842d1831e30fa0d5c0ab01521f3446587e881b70ed442f4083812600bc0ed81250996131c6eb808300b2036c77d90231e7215747bc83ab05562584648879110c20b0a06dc1db0106016419c80db0287048c26584cd2202001c7fb8dd7098e00bc0a181ab0036032c71c8c83190216c461d85e1143a3f3c1de40e19622024c58587a31cc1036e04981db010601646eb84c7024a00bc0d5801b01c2036a0d5c0930bfe06aa070c0a501c2020c02c8123099a132c7fb84c7051200bc00d8fd505a2087c2fe89a512ca44bc3d942d181c2020c0b7c02f00b2006c26684cb1faa048c7fb828908ea1e720a0c25d02820aaa070c1db0106016426384cb024a048c017829d1dda03840b7826104c6218400c82ff0c160b0c50e812d09460f6a0b7c1db0246132c0418339099a44040038dd71dda1c9c02c8ff7098e0494017814302de0d2443082d082df00bc1eb40e183b60a7404180590672048c26684cb1fee375c2638125005e10940b7910101c2001c0a1834907af38dc6b8801b0426032c71c85b086933bb4393812505fe050c30582c105a30b4402d4007800e2dca0a1c4cd0996048c1a48b5e81c3024c0ed84cb024613342128dd701060164263802f0276218477a80e11b6606ac0a140838126076c09184cd09963fdc2638125051200bc4ca8caf12fa018c22c8c73008a020c1eb87270b6e440440e84631fc63caa1ebc09303b6))) (q (q (ReplayFast.packedGroup 6 0xdaa03fc4970016069402e824702c6056407a826d01ca394c102854306d601fa123c00b022a017461f421b801601841db8527043507164ef81a502ce061c2024115822a048c778817d080a002a08ac1150bfa056c1fa81150bfa058423a9025051239d43ce83bb0246044c7fb4115848e0714091800b03b6093408a8e2f034a05a41538137223637941774115822a091c12681c5024617740a284970932274c0ae83d9076e0c9a177c18507fe0edc177833c872330f46528b671cb231da123c5270016086e27c82f0838b07cc00541158552002a03bc0fb01d5002e0058123048e07140c6817f0722086c08a8e751ae6125c262828b10f201dc7914247848e071600581230722045473a828b1cea045462e83910016069407a80fb01fa315420382ad002a012472a8d2b18ae3b2c81c83f303890e4608a800b00720f541d8818d022e00e45658075072202e477043d582ae04d451743b184de002a10dc00b0436045401c8e750d8e4094159c28b10ea21e4882887c848f04540d283ba83af091c159400b822a39d40eb800b051721d44098cc90516021c438400b83ae045400585111cea21d440981a30c7a39dc35986b10dee1c5c1d888831bfa139c23a81d110ed0ec63208e4b10f22e5c44041d7885e0a2408a800b098e39d40d281d70762274c24b84990be213141b98053136a44c41ea4373821a00ac1b9442f822a002c26381a5085e075e0be81d7159510be08a800b1cea274c1d88475092e1264262879d07b22e521d8c11502df44fc1c98e2f005603aa005c1a51f0e002c0b78ef104a205f408a81d79cca0f14108416f80163e1c08a9050801717f423a81151cea002c0408e0f085e21d43b988670c7a442a005c1151cea2c3c0b786c903ae0a2466490c710f212fc6eb854d0015075e0be85fd08ea409408a8e7506be22147fb879c82df06940eb4115822a13cc0a1c1230161045622e8289022613cc2968b0f204a17f40d28e37042a39d43ab82ab0762025c209833900b2006c08a8143055609d482e4143800a42dc0d68854822b06942098e75143a38040a1816f0229050e02c83390e1a050a1d8c1a51c6e399469c823b025a270c1d8445d8a5a3e1c0d28e37085605f47328d45047608e4017903904b90c9e5dd8b67064e329222cc10d01d5087610e8d0119e22232229d0350fe225da149c4c30a520a4c2a9913f08a60c542e24453898a0a4c2a981850b890a4e25d8292889f0d3c0158d891b96100c1d7443d86820c5a167c2cf07320eba21dc3171cc61aec25a87088867154c21a442d8046233a133c9930f8e34ca005c289085a0a2421d8b3d08661b1c5888e6104462c2c61585510dc6002c78a8cc904ce27dc0a3443b885a10cc730843586ae0eda219cfb31d420d5c3f044318d8e10be4638c2c885b08ec215c18f012e30fa20dc05f00b23b844d544178a32220c48b851d127110065e58385179d03a601280e90d690816729820508010d7e0d2805900be0f2c1af43b1898e13041d88db30471104e015815b052d10465c1833f1715101e07d811b01d502de0d2818d008a02dc60f440580ba015c0754403873a012c07544019b120652198c10f034a0cc4075404189b201021a3c62d0ced078e3c5892711ee3c9448e41dd868e07740f18c1a868f2fcc0f08ba88127024c1a343f581262742167c093059d0416049810487b7024c4ea43c9812622721e2c0930c210eee0498d2283af024c0eb43838126176a1b9c093112901e6049807880ef024c03b433781261e7a194c0930f450c9604989ee8003024c00043218126334217bc09310c50b1e049880c8583024c53542b58126350a069c09301a50ace04989f0855f024c2ff420b8126082a156c09309d50a9e04984a4852f024c22c427d81261a8a137c093078909b6049837284d7024c192426781260bda0f7c09303dd0656049819484c3230c159878a84bf06347d2425d812618441094087810e0a8c2cc85c7209a021c37c8e5104c2175c25d8ace810f097c25e825f1ca2021c2658727028e10745af82a304d216746248bb30642097212fc2a304be1712130c1f11741097e2608727010e051c7288dbf219a16746348c711766319c1f185670af21ca436084bf1e2e317c56f8f18810f1c9c82680510bce097c13080870982153425f86dd18d231c462f8edf07ee1b1c1118c0a84c31c9c02885e71ca20a8c26484cb0b0612f46368c5f17660c84634825316be00b4208425f8546097c26182c684bf0a8c25d8e1b08361914297425d852e00943fc425386823e22127c9490f7e223c445422398de2c1c1c28c5e83cf024c30f414f9e16138c3f6410b8022006407240f98a820242077d12b104503ae04981a5136503964728dde81b7043429e40918a56190481040838d8e1a2412f406790fa122423b87bf14322202002c09303b6020c80d8123024a01040488cbf000a002480680a31ed20e1457e89d500cd028e049803106a63c744ca845909920dc4233894c800b028c0028041010602447f688788147020c0488005046902460208091098a31fa048c0832036076c1858185132a019e0418c01014601045e18005201e3fc44ec81450296372c57e4041800a028c041901b1802036c57e801f01de03947b48341062e1afc3738041030a4034033859f0986053a033c34108a610ac1db85450ce6) (ReplayFast.packedGroup 6 0x5a414984f9140e0aa40b4c29309ea19142ad8acd03ce05a404b80950526191427a855b0a7e441c0c680bf00b2047c075418d8c8a13d41498b3082d344fc376818d02d106d683f8ece831b154456683db0e3102ee1d48d6d017505c631b8e2282d718d418741698c8a0a4c2ad41638b2e0cd20afc045075105764b4844508a226420a4c003013d04760c6900082271da43b140c98bce3c540a3406788820e7412f4033860a2fda00bc05b088e1f6a005cd8d1bd1000e0648e75000603f40058581034a1264890803311be05b41c98e2f005603ac163812715920aaa001c067002e044c0018e0113a60992001c0670006069400b87fb026a05a44e9837304c5044e03380171c0a1fec0898e05006605240648017001639d40ae8641185a37b4439828b02c604740b8415d8226381401981490192005c0058e75185a0a2c439877310ea220c0b886eb023b06d468141139c0a019c0198149002e044c616887c8227005c3fd40678066052406480171cea1b1c15940038066052400580f501f6046c0018497066e35ac26486c71cf6005c019836b02b9000e00b80fb034a00cc0a4800b02be0b9c0b5813714363c7c3638067000500ce00b800b1cea17cc0d28113038a07340eb8033023a0f2a0ebc4c5034a38bc1c981690aca04dc09883d91bca0f9c7fc8457124907360e28113034a002c2f980c9002e03f471782a7223606147d941c5834a002c2f981c51c5e049a0e2c113002e046c08b4113834a002c2f981490192005c73a816d1af205ac70e80fd026e04cc1ea841d04220a2c6a98a1b0be607d40898443036b16cc2dd8df8831b2d445b8822516bd000e5e08ca9197630a4635800318810526265800a8193052400580c90be6059e6bc8d730809052600580c90be606940a080f502ae05220b1c461169e21f2089c0671961032608980c902bf055c07a81a5029309b408d82a6819303240a0c3931c5e1012089c0c90226071208ac1a5078a2bca089c0fb0192015c1ac40c9834a002c2ee8145093217bc2f680c9022603d42648159022a05040f784bd1e720184156826d07921b7c1774141802e18740a08d4f0505050600b81590016132407a8499034a35ec7028061055a09b409783e90792087208ac1230227032407cc17d1de21012064c0c9097a002a064c017034a032402e811f07950326015800b0996005c04e8073151e3a4c1b9800b099217746168fbd00c229fc49983b70ffa259a046c04901d501fe08f81230726101200bc52d00163c24296800b002e132c11a405596c22d941bb8b70802f08ac0d280551c6e025c6c4801703b601fc7cc825d02d238144c083bf00c201542968113042a0de41db83ec80ff069402a8e371b1214b42798113042a177407c805701d602f41259053076642344b3401789e608ac0d280551c6e025c6c4852d00fe29fc046801701720c946d19038811b36240d2814501d6006c0eb80bd019600141d98b67202a2eea03fc01109e6044c0d280551c6e362473a8f9904ba05a41908e05000a0efc03f801b0f22032c0a0805317622d746298f5a80ff069413540558a5a063c784800a802315fc005c0110a5a002c008811509e60b9408985dd028a17f402a8239130210dc177405580ba0b42008c011093211d473a8055122221f43c588f70c7a384a02ac11500aa131c0644055802201540b1849700fe02346a7814882bb2c2c43c41499c0a26bc440877310e6437443f408d811a004402a815f02c6126424b847500fe0524702802d055a06341058acb063e03d473d41499b5635ea046c01100aa125c20740558022126424b847500fe04540058055029202340ae83bf07a60f6470288db1b6e006400b89d3098a131c1b881d9043a2a7c1db415d898a2e52046c9271186244443e878b011a20220a4c1150162002c03f8011093201540a484d909fa016c21888670ee621f444181a1089a14e479a4149822a032658784c1218e37ea02ac11500161f9c008849900fe015405bc4bf0161015602d80b11fee140c461891110fa1e2c55d827280230454005801109f202c2008c5fd098a004403f8e750bfa02dc1ff80551b7e2864213887d124a3fe413040558022015400581db0bba051410b8339076e0e4205bce01143e05b202ac4c70bf900462fe80b7022a002c69581491caa01fc0ae81150016059c25d80c900aa004400a906f06b103261d383a31ae600cc5714055898e07e47bd8f2700aa03246d54167816e0eda0aec07f016e002c0ed814502ce175c700903d098e287c107912300ca05741da837d177624bc4918b0c82cf01fc10680b70016076c2ee83b3194a059c1ee84c7083a2eec61e8ffd0e561a1c24981b482cf02dc1d9807f1cea327c1068c25194a131463b83fd098e3fe45dd81e3043221f205bce550c82002c6c1811500c2046c1d780b7080901fe0b381a500fe002c02e8e55123203920b3c07f039a059c2fe41cd834a01fc09a8e01041218640b48a371dc1059e10d816700fe39520b3c1a500fe002c5198251039a061c0c684a902ce01741e5421b834a01fc6f38f1e8293057428290c680ff086c12383a500fe126424b85dd028a0524266824d098e0bbe5968c8d18ca31dc6518b0d04520fba126c03513a6131c5368e531f0e09420a4cc8d049a24bc0a489d307b20c9a126cef710f1091e24b89811266)) (q (ReplayFast.packedGroup 6 0x12fc26480470246062a023c4cd008e01fc262808280ff011c26484bf04d206e40c7818b0846049408f82a7037a094c1c9856f0d35011e03f84c9097e13340dc84190062062c5af803b01e6011c13484c5024a047c19480af00c6076c1aa86c7015a2ecc6c9867d0d021b143888f5f1a3a2ca44ed8d08815b2f5468987311a1901fe26484bf037210640c5803b01e609a426282cf043202bc16a83150321011e25f84c91a36131468c84cd04d200ec0dc807f002a0124057805706e215bc83a8b27008e17f468a85df070e216c40088ad02463a8a023c4bf099a13140dc841901e6011c5af407f897e13242668bd9037200c403181db00fe10640798b5f1a2202b4687407f897e06ec0c5807f006d06ee25f8d1503b6131468c81b900622c9c1ac827f070e1f5c0dd8ea284ff34645938d071a2a0b745ec4269825e00ea023cd111a322c9c5ec80471a1d094e018804b15c23dba0ddc05704fd06e6442835318c9062e50282e0830b0aa44be415f811e11443b040af8096057a034d0f1005626aa032d137156d00ee0328ca50992019465284bd00ca3294265908d0076271c63b8b6700d2397c61e40698076094c5dd8c77138e32745b38027194210f4361868700d200140dc406983da09d44de901312f90196057818b00d231dc01d8b6700ca42340028f97200a30f43138c9a80cb062c0348c7700ca00ec5b38c9d07f615c40dd90a3062608540a2809f161a0adc0c287e4837702bc0ed806918ee01945dd803b16ce0ce45f090d5016e35bc25d899e815f062c0348c7700762d9c0328bbb193a0fec2b8833d137602bc19c8be103ee435405b418b80d231dc0328bbb00762d9c0128c9d07f631442d1818b067a294414c86850d06384438190770afa0b5c804418b80762d9c6288065177632741fd85a300d231dc1298a711a5e09a40c586c30cae1a1c14a81bb042a021c45b418b9e3235d419c8a4d016f12ec730406980ca2eec01d8b67004a32741fd8571016e12fc650859f00d23a0c6428c37120a326c3138c3d019a1ffc7b6406980762d9c0328bbb00b632741fd81db05422944341839f0e06326c7a7909e80cb133401d8b67193a0fec63b802709823284846859f087a083435d8c3d0c9e0acc0f48bff000a364201dc03b0996048c6288c9d00ca3284652859f05120b82032c4c1007701a401d8123055900ee264803b177631dc034908d1376048c569403b80d22eec64e803b18ee427484683f107c2327c64d80650076130c84e403b993a00ec64f83f3031500ee15d8c9b00d2048c569803a857732741f1818b8992329201dcf01191a13145dd818b00762c344cf8891028a2a2a034cc9d00d2326c15f83e105750afe0348c9b177632740918c51097a32942b385a30af21ca4395802d097e1b043438c771e32369c19c8be103b632ba034cbbb193a01a464f84bb1946048c62884bd194a0fcc2d185df0afa1ca436082bb00523f02034c4bb024601a415dc4bf18ed01a625e8ca51776036464e830b07ee01a459b90791cc101a62b0880503b629c410a899f1fe600b472b830880cb424c6468ca30a162cdc50d8455142e1ae4362836500ca01a46dc8b0c856f2eec63b8e61133e400a057cc7719422d9c65280af1ab626ea129cad304a62d9a159cc510ae2136465e40af89b231dc05781ed1a8242347cb8c3c815f13640028bff18ee13548468c9d17d2167c0574253977631dc650825319390ab62e28a0a85070d041958921087909fe1e480f684f71f5c45887be84e7000c81742619c0e37a212fc6151e2a0992126cc6318be0ddc63741ef8c7e2caa041c23b010502660ea8004812700246b1408f85b233aa027cd4718d500de01b809f013613148524019849a13e477d854113ba02ec25d808f0982013c049892d03de017c12f8019094e2e0415c40198246017c1448019013211d44ae409983a20264041425f89f2023c25d854113ba13040278093125a07bc02f90a709821b1a0f7c4bf1e2e2ad473081ef02ba3ca20f7c9311939024e05d8357009e023c77d828900b6024c43b887f08922b6a049c4f90a82277437684c109761b1a027c0bb09f2023c77d81ef10da0d5c2ab84f9024a15044ee8b491b8e2bac02780bd03a60aec04941ef817613e42608efb097e048c2a0827b0976373c4968641087e2c0c549802b1baa02f47308565097a179c36388ed181502ee05d855718a2150427c824d13ba130405d86490c1a12ec0f786ff0a7a097c3638d9d1859097e27c824d01761924145424d897613047a1824c84a32f1c4028c82849b150427c84f7007907be0478b1e817712ec6e784f90a8202ec1ab802d007902ee0f784bb1b9e12fc25e84f9011e150461582fb06ae25f455b8da11a5e36dc76a830d0176060c62a88f7116e20c205dcf4501760eba0f7c1ef0976373c27c8357068907be2a084bb1b9e13e41ab803d021a25f4016812702fe1c74743827f03de0adc132408f89ea19142a0808f1cd1092e634834118bd023e4a3808f057d091e16b9044844b089c545421d816e132462e40b78ae202da10dc1490a5d086678e835314623dbc16a8422842f149c5624211830e11aa106c5691fcd045e08b8aca83eb18f474c41e789f215720f1c63d215507662238de883af2284819417b82f643ba0e6c34d0a0d07161ee82c1172906366188d6882d3) (ReplayFast.packedGroup 6 0x484440b986ae056205ac16f1d7e02e455b80b501ed05be2c18aa882d7123c0ba4015801e00540e78eca81e3351c7d1401989ee13e4175816b09f20bac26084bb016e429411a827902de006401d82130aae1544078838282d7130405b84bb047613e400c805b02d6229412d416b8032016c040816b097e130405b803b0aa608d47ff8f3282d7240c3c488c108a202a40b5416f898202dc295811d8006072205bc16f013e130425d8157016e12fc25e82bb09ee047458582db2076060c09190ae830713d45878930823b05bc26084bb02ae13dc3df8019113621ac3bc819901520f0c27a88a8816f05bc04f84c10976055c05b84bf097a0aec4f684a2816f12fc25d82b707ba05bc04f84c102ae12f405b88ab024604720bcc87500b63bfc43b416f823e130400084bb02ae0b7c144816f054621d402d8eff06be21da0b7c4f905be13d41554157842a10c20a5c2811e8d046e08d812d836600ea08dc02f0672046c0c78b73099a016479b83db0036032c6418ff71c71046e19c8cc309821c9c2668dfb02462c5c6418ff7085a1b0c3378c7116e6052c076411784aa0b8207ac0f5105d0456040818c811309ec82d808882030664045810081fb0a442728e9b0486181c39940f5935a03d207dc0011e1903d624687b481cf1dac3df834301ce18f431a837b102d039e0ce84751b1d02fe6c48059017e03aa034c1a51c6e01a205ec0010a410236000816f02d901fe05283891de101de14981690ab900f659e803d0002069471b822d03a204b40ad811f032a01dc05e82a680ef00ec01e83570002069471b8b3d03a204b4152829d1e8e020423a822d000a0d7201ecb3d034a08b4152829d158205cc7158004800301dc0008d3b00790006000803d80ee01fc5218114800303ec03f800101ce0234124803c811b01fc03b8a43011a08ca073c07700fe290c073808d034a03f4119407f82360a8408b811b01f603d40fe808d00fe01dc00080fb034a0a5c4ca81571f35046e08b808d00ee34ec11a4117811a01dc07a80fb034a045c10281570235056610c8506823722cc6b08695044d045e03f8f8b034a01dc07380fd022b023411d40fd845e213a073c077000203ec0d2815901ce34ec14b40e7811a01dc07a80fd1ad608ea046c07f00ee000407a80fd01f60694260818f098e132c0918b3d011a039c08686ff021e171400281ad00a63152046c1170002130404680050229045e03f8001083a048c0468e41167a132c263818f0982133442e85c500a5023607d800101ea1bfc72b808c822b132c26680fd1fd6215a073c3370472394c12e407f824604d403b80f5034a039c263807f00ee03d411981790606060a073c07701ce063c11c40e780ee04d407a81a500ff081c1364077800203d407e80fb0072046c03b8123000601fc02885651ca639ec79b80e7036230b2073c58701e60a2c62e407f8002046c0d280f501f601fc0ca8e530416000c091807700723cdc0a38c49185a0a2a03fc1231e6e05640018123000203f40a3807f05161b5c667407f826e055c0ac800300ee000401c80fd08f601fa03bc077023603d407d811480ef048c0d282f900ee000414580fd000631240a38051098603cc62e40778002046c01c81168003048c79b80e7057e0d5456682c11e8203d407d81a500c2015c08d84c9031e3bd4770807700020f2436f8be1165a240a160c2bf01ce130c1aa425f91fa0b2c475418381ea390412f8d94820f39ec1d740e780c203f415f800300ae101c08d84a901ea03ec73d80e7065e27f40c18c550b0e35fc02d40e7814a046c2c380e7020e0c8c1dc82c120ae235c62e42c1858231546de844b03ea114475387b085831e042fd8251089607d42568f2f0de61b844809055090e1022083c18318aa1e0412884ad020d0afe030803b09f20eda12ac7c914de31520fec54104a9028604f803515c6133415f84c10006131c8118ddd13a62a3c15c80a1028e09340fe8c20857f130415f84c70ab90afe26586170a82162404f8f1500060b7c2608169028e31b46388f95153a312215dc5fd043e2c44455421986ae0862112c37f0449071e1c281c683df0d2c7b741058b0207ba06fc10501bd07760ee8cf882ff05fc1dd4281821a0a02006c82b0eda20b4006883b105e067c31883330f6a0bd42488674811302243c441fd918207f443c417595223a3c0ba904f0de10ade2c289ec856718bc69342ad875e00ea153c3b300750a861db803a853312fc134c4c9016106ce77d83b682c7058c2df41018a2e0d1a036d07504d2076c0d98299013e0854150806d03ee0a9c0808b44854f07dc6258c4f06ee00ec2198c5a80db0a640368dca8543372c25f806d80de01b41fa8c5885330a8414c8dcb00da01bc1fa8c550682312a150c29904d2076c04f8dcb042a01b4037818f07ea312c14a8d5e8533372c036806f07ea087214ad0b518a909fe20683d884d3027c6e589951a7606cc0e4425391ba23f2128c8bd1172016a113c3b5007502b65888e61015a2c2a10cc4f5076d00fe3228b30804b2d7401f802515f106f62f3804683770d4c1db41b98a8214fc714836e836f0a140db8f2a83232af426390f4823b094408e8c0b0bc22f146b78c8081e72ab443e40ad8652366a03fcd1717ae089c592404780fe00ec02383ae810713242e24047808e01fe1a9803a808f)))) (q (q (ReplayFast.packedGroup 6 0x1b1a03ac277043501764208ccd0f723b72027c05b051a234a010c27709f2079c0098ec9004a04bc048804f00420a646398798809f09dc27c81e7025e024415690230026017402b8025094612841b4801b01ee391402790ad099a0722027c4cb0391004e7648277217e0b3c156804f00ea004c79381e70d2a23fc0f782cf0176382c62a40bb855a0e541678277165e315413380810f0203fc128407589f201c613b8aa080270ab413b8013072a079a009c05d00ae009400984a3094204ec76d86151d89004e02782cf217e01740328071043a0c6c2668ec909f209dc79c8fbd002603944d44071859e017402b8ec9004a01c43eb84f900ea09dc8118c5714ca3cf203ac4f904ee019c8118a65008631f46588341197101c602784f9059e42fc02e80571d92009413b83750e7e027c7d4818f0ece09a426581f8809f09dc85f84f912b62a8401282ad036e0e544af81eb073a2a9c11080651d924324852810d013e01c409f813d0f8a1284127804f008e1cfa038c09f04de3d5c2aa4025804a0184167802500c23b2403881c100ca26a402e8001187d01c60128057000201740388061059e087477a81a504ee2adc80382d880e30094000805d15ee009403082cf00ca015c62a817f10c9009603a821d00e200944ca8075000209dc05d800f135502ee55a9006804b00940d280010dfe049a012c07500e209dc20d8025058e02ea012c07518aa00940af8357000a28b2012c059067201d4038800104ee167432284ff072e412469e8825154a0d4c0b48025000a2c6c116820f1642366c0c889e080eb09dc03a82cf09fe3ce48244075834a000474f807480e301c40e0807501a606940008ba7024e05a40be41c1834a000474f40d380e20b3c04ecefb1cd501c603880bd034a0004167817b156e0b62038c42b04ee375c069802b1f660274038815f18aa43dc4538447007605a445440d3834a000451280d31032070402c805f211d070616782b681a7375c069415f80020164140408f8d2a0ab203acefb00a50196166827700ca00bc3634065859a09dc36382dd05f60b6c03a80650002132c2e28067011e0792032c2cd042a019407c81c080cb0194265808f85f60b6c03a821504ee2a1c178815f011e1d7a032c4cb05ba0b3403282db00ea09dc2a2800518be31b45fc82231f9e23b463884d5063216840fe408f842a023c0c6822914dd0b7626682dd059b085405082770c4630b2134c42907fe17ea03bc4510319019616d8075042a0124134802b156a3b2403b806700ca2a3c4e182771fda2b941a08f6680cb0b6c0248269156a06dc01589c3042a279476c82ad013e274c09782b900ca11647de426985b609a44e1827705c235f410a80870c8a270c16d827720460b3480b42e180ea0b6c4e182771df629a466f8a5900cd0b6e16d84c105bb09dc36342db89f208547d9427b928609ea16cc27d02ba315203ac21500e9034e13b88b480eb09dc5ef80a115d10086156853f04ee079c02b8021031e034c1d4873f00ca2212010c27709f23ce4774805d055a14fc55b83a905b201d418d802080eb0ab429f8ab70752017416c907504ee13e479c8ee90042133411b84c900ea417c21183d104410b660b38aaf1355008613b82ad0a7e2a846ee82cf20ea089c506843900ce0cfc1a080211a3d0b56015853f04ee079c81542cf89ea0b3a168c421121a2442167c277007d0b3613b809309f23ef2163c4bf036d0b0644b877d095a21ba15dcdf512610ade44d889307ae22a211fc277047106de13b855c823309dc0f3410783860902033c8d7051209dc66b8067117e13e43538e6880cf1e1c18e88d7021a019c66b80a9020e085408c819f1d8201746c28d8b0dea04ac0d283cb01f104ae3fa87f3088e3f4a08cc31d0231041e3c380a9063a019c083811992a6254422385bc820f1e1c05488d7021a335c27c8277051221dc79c8d9503863f7c35b82350cbe07ec11f409389f239a2033c28911ae335c033805d020e020413b8cd709f2408c01d88d70232166c14489fd1b562d4c0db839b072a01bc5508ec51eae09243cc812b1962169c04941078076019c08c859b09f209dc4fe8dab16a60e6c1ca8aa11eae0924649879880cf04642cd8db700ba101401d806701c6041a149c27709f229fa13dcb051896008c13d427784ee00ea0c5c5e703150a0655b833082ff027c0bf833084ef14a413b427b989a31644f48c4a8107020c13d81bb0c8a073c25f855a8147049405141bb837600ea13dc4bf09922a6a041c4bf010509e64aa897f12f62aca136c475132e3a5c3c6425d9a4a0bda12dc49d115e128a12ac5170fad09261e6825884670b347fc9025028d08be3ef80f9106d08b657f8c11070a3032113c7c31895034e090802d02460f241cc80d2843f128c10f40b7839e08ec05b420f88022be205dcc8b00e62c72010c7ab02ba114416240198076006419c800309f23ad200cc339097e006426080bb097a154c27c85450bba265411d8efb041e35f41458c5518b62c148038c4b1762317401083f70a49006610c801884271234240420b82d614ea102c6010c0a152a0fec92109d907961258c6c839f374c0d9c277007506c667089cc81f3000407c41ad9266230a0c1c339054101060e1804080fb070c0f2407580ea01f41d44175830e3c1a034c00100d105be21a803a82b3) (q (ReplayFast.packedGroup 6 0x14942ee8c86835f057c11d406d82de009403641ab843a312a0cfcc0f179a077c6714199a1361ca20cac3f718a9061645587790e9a14ec446416b88ce0ca484381948273016c09c8781051a022c3e7414f8afe1712084c3df02032c4448840bd808e009204bc4f90532004c639407f80fe1f4c3c288f30116025c08488fd015618e4109409791ea04e408488fd17ba025c45e853911e63a2c0bb8900812f025c0bb810911fa1e14480816b10ea23cc08080bc827304e44788109030504e609c88f5029e23e47d8806100a5053e02d878500fe1f4c08488fd03b21bd46c58b7b11e504e647a814f00b601fc3e9813912661a540e1819f11ee06ac379869d01de23e42238271030a0662077c32d021e03ba0d5c07f0fa6042447e86330f0a076481388f911f606961968d04833f070c03f87d317ba057c71e844d0de61a7439781990396235431582710312240447c8571065a2df44d88d6d08be38ea0cccbdd021223f43c2882b032313940c84139821223f43c28139117906467448dad0c0e2b620a7c8f100b6042447e878500fe1f4c0cc814e821301fc3e98109120223cc74786f51b162dec3c241098c8204244788019006d0426084863500b613fc10b410980fe1f4c3c2814311e62a0447a40bd926e238a04bc7d300ff0644478813d000602f423a808117ba1e144808c311ddd000623a80011f1e025c084807f01d502f60c880bd11e106460258025030506163de88d482ff036411d4139878e23ca037c5d71e06080c09c806f20fa08d2082c105122105f627f81b682ef15fc0af89f7203e1dec27d82a082eb067c31d81739c0e12ba05fc05f017d004e030801282db12fc6fa416780c2059a09ec00103a104de13b8a7e8267000469c413182be3822086c2771cd103ee13b855a81db09dc81140e983561d72046c15f1b85020e1ab803a80970ce415080478002011c01d81691a7213d409b8ef1034a351402882a9011a020c00184751df60a2402580e9055a06d42d9825d081a385c7b783a881d30a2415a82e9172a1e72025d0bf17ca31cc0028858808f011c02582ad023e00ac20182d48097011c046847500023bec0af81a51a723514732817d026e04cc06c82211d060bac074823b01f6012c07640fb90ee0c743c38e13120503b60af800100b605cc7fb84e9046631b2074c27f04ca158c0d74047855a14fc000813101d21334156853f011a00040d28145155e446c2648ed9042a0f7420584130442011c4d881db0196057c47f813d16d603b47ad8e1117de2fac3948fac81d30ab429f80011df6051407d82ab09f2028407c8aaf03e6088438c810d1492032c10a80e881f70ab429f800101f604c60ba8d3881f70a7c04681a50825023607d800102da023415681310a7e3e3c0578d7701f505060008140826b04d43ba40c580c20362005c00b0189057e0af81b282cf03640fc415f84ee34ec150415984ee21120a4c27700322a820a1c3ab027f13dc0db413d96e603a45f8413b80c20a8209ac11305e504ae04f81cf039104763ca8782823719146ff410d971a104419d8341171d036606c84c1069103664e184c1000a036401781cf03e6132c2668125021a432c4be8297023a0bfc701811b0c1a33747748462823b001408e82aa821b270c00280d9005e07cc26584cd024a047c0c290cb052e40fc086411d93fa0436186846318e6212a072c033002631ca06cc4c10996050a025c04b043200ea025c351009607dc55a838d016e141a06ac41501b20562050c0330541024e00180931eee13e4376803a8127024c13b811d0291024e13b8aa109963e1a01bc277166100ce27c803304ee408c072810d05da019c3a18475006e132c6e44037821a0394176806709f239dc35986f70e8609dc79c80370086114c76d8db10256066c13c403781ca043401982ed00ce1d0c23a81bf0142059a019c10d05da00cc14980931b6200da049c2770066024c306829301ca0434176806701aa25fc236874312f6113423a8ee91c2e25dc0b38aeb079e41c206ac0e5021a0bb403380d50db225b206ac2770066024c31480e5021a0bb40338787033e090c357869d01aa02940bb8da12132070c6b386d91281035608682770066024c31480e505da019c75340378f320b1476e403381ca0434176806703b609dc0198215047608d406a8c49176604d401b8c5f0e6a093414f8fa904c63ffa09ac27701aa13e463680331766079c852823b042a076c2a2800116be280c2278c6081ab09dc019823b046a039408682ed00ce3e2c06a8db1026a39fc07d40d584ee0474019c10d01aa09dc09d8c2d0b1200ca09dc033010203940868777113e1eec43440d585da40bc00182d280670434176803304e600cc0a2810d04ee04f46be8777033e03941768067113e3f0c35686d510d202a427c81db0a8a31b406a8b07172219fc32784ef14c2134412240d584ee15145d68bdb008e2bec0e38bd0806709dc09e8d7d021a0bb41698bb309f2043417682d318da076c2a28b07172219fc09d864f01aa00ca09ec10d05da13e40ed8545027a0b4c6368bb3160e04ec52a84b300671514019413d828a04341768003205e2ecc08682ed205e448c0ed8b0702760894631413b84ee31ba086cec911e103fe64085e1190503de13b84f906d9039674084f901a709dc79c40bb9f2a330a048c215153a) (ReplayFast.packedGroup 6 0x3204011812318b60074007c283001d00762668c8107ee132c6614019996a00040b78b71002632041fc801d00320ce42fb801d0032018419c801319022dc4265802707f232fc21e86bb0c9e330c08b859f1f2e364462283eb180d007600c805900c2004c5b8801d001a00146408cb507f20ce472f89cb18890076000816f18b632fc56884cb0b8a02ea00cccb50002006406c801d004305bc568401d800200640098c8116e205bc1fc81db12fa32fc00283411cbe26f4622401981b22f140098c8116e232d41fc800d139232fa009c0010375003e0b78cbe801b05bc000c00d0106003400e81430246003c0db83530026132c06e803f000209dc5854013804206dc0068353001e000413b823703f62c2c00681430026016477d801d0512006408680990401006677d807f001a004c02c805f003a04940a1812305120004322864100321d0c23a9124804306dc006801d06a6050c77d8289001e000413b8b0b012200da00ec03b001e000413b800d06a62c2c009800d00760d5c069904900b23bec0a1834f06a60094000854500fe006409b80991cd609ea00cc7d7048e006442d8291132d00663eb87430336044c0f18982801f003c006801d1b36000413b8237027e00c401083530032000413b8033200e00de03f877903c6228a019c019006200cc09f802106a600dc041800502b2004c75c40218032004c0108efb051500de00080131032039c1134031806200ce6948001026500c61b5801d000202dc00982771b3600740008237003200c4322808701f62224002881280633bec00982771b3600740008237051200640188541037200143b688110686205c02d80b302e100c607687bf0002151403880c9026a2c1c7ce90590065007600e80219b36000411f401d80262de200cc019042a00040098277030100666cd800f828600360008277017a0064018800d001e401c77d800f001a0b3c03280bd01b2019c00e8021112e1dd43e080768043000413b823a803b004c05e800d00ca0b3c03380d900b60a44228802104ee0722007c2cf0026003c0968e6a801f003c05e87d7001a0b3c00c802d16ba007477d807e803b057449484b0801f02f43eb800d003200b4000810f001e2d740938b05035205343a1807e801f003c16789fd002600da007c00d055a02f400c8031005a0364009899504ee2adc0078043003a24447a284cf00da3662021c2cf0026027201bcefb1079003e00682cf002602f400c802d156e05ec7b7827d035201fc007884900b639ac77f400f802602f400c802d001a2adc0bd8f6f04fa06a416784bd036e28c40078e6b003b0a540d5400f802602f400c802d001a2adc0bd827d035201fc0cb82cf00ca007406c89110b0a1e6473581ab18aa0d0405c863d00f9003605e8019006200b40098995055a00dc006800f008500fe7fb8910801f049413b8645018e13d408d83f5146201ec88485b3038a3d14488400d855a004c77d80bd0032003c01f80430c8a13d4151816303a615fc002800c80873bec03f82890e8611d477d803700fe02f43eb8289003200c4016846d212e0574168891104921614214403f9df600dc03f80bd0fae0ab429f8289075202940c380c70e86095c123826d1dfe1e9201bc2ad023e049405e80190062000413b80e080671d3c0c2402180b60d0c0c6876a8033004c0318049195e09dc77d8019036e001401082ad006e04bc01f80af0c82016c02e8c731da6048c05140218032004c0318049195e13240028efb002600dc3208c7300b9006625e803b0aae154400980190246018c02283f5097e32bc4ca8277055a02bc10884671c76008200cc00109ea12fc009806312fa3bec02289951b1232bc06c8277055a14fc0578af106e201b4033801900420484137816b08d2107c0844021800209dc8578f45050e0402000c013005600044ca809b017a0006000816902f900060418efb000200940a18093010200840c78ab702f641d41b080ed1d0e0b0c2388043006631aa010c001004a024c6e58fa906c212847ce802080671d7407481f50901008677d80250126004c2da8265004239040298c488043004c5f289f3029500060a183390056024c009827707b613dc09f83531b96063c38c814505be362402c813d017e03ac08686291dd60bac0108005009a09d40cf84cb14ee00043c98fd10f09008600980010ed9004e00980330049004e0ca833900660084009404786720362019c1f300c200cc00940218042027a019c0470255004e0308013006607b40474033806613e40724033823200cc009835309f204dc0ac8025004213240c54033823209dc1a9817f01ed004e0508013029201840198ec9009613e40238c73217e01c42f3824a829313e4009806101c9004e05084f901a603dc0b6801281ef0184764804701ee06f2009c06101423b2427c80d30026019415d82c109923b4a050c277018a08ea025c0610095025e0bb85e68097028404b84f904ee06dc069812f007e0524025419f846a1c62025ccb3023e012c47f89a71eae32e204bc097032b0184019406d857e01b205cc2770a8a02e45e78721179902e613b85451f960774390819e80db06ac185815f00da02e48038911097a06ac0ca8c5c817305bc1ab8995004a372a036c0b900da2ec205ccbb101723bec012854502be22d41ee81ab061600a40d7900718b6))) (q (q (ReplayFast.packedGroup 6 0x68c3a18fef1bfa1bbc36a8047224e01140218240808b01fc0d180330a720784022805b1e1642543c3404580fe068c019853902ee01143c94047806600c489387728073000401880390ee600f43ad40459d161e2201cd12700650006244800100b600e4393819d006637f40a2807f1dba05dc7038cd48073067401984891bfa1bec3558039008a39dc03f404580020dea01cc00100b61c9c144800100b601fc01c803311821dfc0818177119100e603f800100b612240a2815f0072000402d80450f2600340a7404580fe067401984891bfa288437d404383f6009a01cca27012e006e00d80378406009a01ac4db0a6a211a000c44d007201fc533803900fe00dc226859d0912051401888b7006a39ac0d8828b000200ec0b28ef8806b00e401b8035089a00cc023804d008a057c023819d006612246fe807f004e07ec14486f50e2e1bbc36a80430efe14e487584d9020e059a026c28900fe05140af84b1059201b403788d2808f00c43b9804310f101163c482611181010e5428032807f00cc01887730322204a01cceed006f0f740a284a30912113465840358b3a12240a283dd006e00e42c384a3101e0f740a28039094600cc0ce84891bfa1bcc397844d006a1bec355862b10761e4c7ed807f054a315a01cc44d007200fc533807e807f11340ce8033091237f4379872f007206242b8814507ba190c046403985120a34833807e806f00cc0ce84891bfa1bcc397844d006a163c1ee8639152e16a476682890ae215d403f80651d5a20ea01ac58f051e1394558403380a2016c31a804d00fe00c4029803f007a011c01a804301523f840194035807a011c01b8035007e3b9c7768045041600e2028c059009b014402d863d05da00fc0d0803100a6015437a86fb1b161aac848824300ba0a24026806d008628ac040805f011600ca02ac63d007e068425784750052015409e804680ab1234019405180a23a9435986f700aa05dc01c4055807e0684159803280a30bb40bb803905ae0154028804680e705dc028814721da0502038c28920cd01b63de81bf039600ec54f82ac80b31c9c03f402f80061e4a003c00701b1009e0138238800f132c0038a08803716740bb806a800f00140af8239005e001c00284cd02be3fdc00d811f024a02b4488402f8246006e26080b0800f01b4003805900f1001e036802f098201640588007055e006a003c071098213340af83dd000a0ce40658fcf000e38e462f8c83187603fc1de4071899a3f540368ce7040e0992036c00502be08e2035c37b0b69019632182fd011900c6032803102ad019e00180488063085403a803100cb08540628dd680c711f4893401380262c42000c0011601017e000822e80bb000441b40558002097a029c001110501360008252809700040e640498002105a023c0010fbd011600088ea80870004462403f80021e3a01cc001127100de0008750806b00043a940338002245a018c15f0d8d00b63218b2a8057057c007402980020a82013c005046900660158018803b00041ae401982be001400183a0800b007406280031f5200640008f77098207540028bd28033007400c822b006a0ae42c28fc8804b000409d401d818a0072011c001054d008600083b2803b13342658021004608c4007801907ba08ac01a818f042a00945b98b610bc2007402a8381005a2db200ec047003900962658231001e006411580250052320c000802707ba00d401883190d721b14617850d006632640358363071e0a9a019c035005900c61bb802d193100a601a80210462003c26580230bc200dc014821504560064019809500e6009401884a08067026c0a28032806f13040f48005107500ce1ee8c4b006606642be40338b4631ea018c001184631d4035800f0a1a178422a8f9d0a1e1f841d9838f06ce1b3c3818fad1b7e31e2014c4cb004208ac00c8025005212547ce8fa904c900a601a80190042085411884cb0046009400785e10052148c0168377004e00c404a84a08063026c0a2815b02c229d464780e304d6006a016cf63092a3792014c001096e060c1834025831e10a2011c023098231b2011c4cd09b231a41718c71031e2d7c00c83dd03ca317c013843b000a07a465e8c48804308c400784cb00320f74115818f042a133426083ad103e10942148007184e3dc40138341087a1ae4346802118e20b8c1068c38804300846178c4714023262010c34107c900765b08b5906221cb441f40198996008411580350462020400c80230bfa3e1c58784cd1f523d8c7bb891105720934060801d1185008e0108231043e000400c89270c72008411580810f66008c12c848080471ecc05480ab118624cc4cd40218462003c115818f0102000c2668d811fee000449382bd00760ecc40481ac803b000423a892704b620243cb4019899a063c7fb400f800232d400781bb1901003e00c800f198600741f080d519590076000816f004200745e28cbf15a22722010c1230031003e00c800f0246316a007c0010042301c1fb801d178a00a4007402187ee0064016804900420ce41a0806303e232fa010c001003a2f1400c8123004226ea00ec019005a0364091818f0672316c58a84cd1902008c012804903d604842658cb5198600742d183170d7e1c0c7a78c4501ae00e48878e5301bd009665a8001180e133400c818f162a) (ReplayFast.packedGroup 6 0x3c3c985170f11000600680030026016c0088033001201fc0028001034200543ee80190a72002c78580170fae243c48181510962069448940178066002403f80050026016c00a8019001602a429c8011034218e41e383870a922e1474a81c3002e0a24142813880331f2c24688c0801718e429c80a90326388c00586630b4e1c7c8964015801201fc00280130e8622dc00c8015004a007200cc0050066449c3e54015800a002403f8033011605d4460401382ee0032008c38f00450036002800900fe00cc006906300222322006c15f000a003c0198f81001a0004019856f0a36449a006c005001201fc0d080330c721f2c3f185391d523a2c0eb4001800a06840008033118614e4006892b1d162442006c033000a00044618539034200340bb805b1e160184483400d8066001400088c30a72002403f81a11062000c74d801f0fb2006402d40099dda00cc0068007007a00243f18011878e246a006c00500123bb446440098066003400891290011004601e8006801300cc00685391d5a18e43da80090d2e1c7c39c80410a950036019815f000a3df4007400980661bdc0068e78800b00240028475001a000c0d3851a801b11d44d387dd0baa04c2002c00908ea001c000815f00fe004401d800d00061f7401481650042175419c810b1df20e2c00280131a8e244425880ef12250016003800308ea0004018815f000a422c2fe80f10b0a12343ec4011802a05dc004851b0012269c03f80150ade002400080190fb200446c040198002057c831848d08fa24ac0828924802b0684004807f00b6003401984750c72057c2fe857101fa03d2006c0091b0200540068008802b269c004400d8ade146a004c007006639e437d86ab00360064004807f144e3f6c144800d116e01a4199400d82be001c019800900fe289c73c86fb0d56003400c8fdb051200dc2cc801500fe036c59c40198036000400c88311dda007e000807f0f3a05dc45b4019803600cc73c86fb0d56001c0af8019003e419c03f8a271fb605dc45b8bfb21be338200fc0331cf21bec35582891fb63bb403f401b801a001c14d807f0e860a24036400d801a006c4708eed001a00cc73c86fb0d56006c47080030f9e001c0af807f02aa00dc469401b801a00cc0af800f0a2e2362006c0331cf21bec355800900fe289c3a18289051a003472380070066057c00780270a2e080c473400d80b605dc0038001125602d4034806a801300247768033000e00f43f18a8512350026003803d0066057c0048255001d00260038ee7006608f4000815f0012003c28b88e6801339e437887050ce21bbc35281a10c7204a42f58e490d520ac404280cd03fe19b434840078072001c03f8001006221f43b9803302be016c0048881001a21dc2718451208215c401680490055003601580670062016c019806110261394044809f001a2c4a004c0310ee600cc01f87bf0012018c4334009800e01fc02d803f003e190c01887bf00561dcc019801b1cf21bd438b86ef0dd21cf440984e51d1a081443d8deb06b60e946b6804b001221e200fc033003600c43df80350ee639e437887050ce21bbc37481a10e921d2c000815f110e116c00f8ed7001e00c43b981a1006600043a58749003639e437886710e0a00d437786e908b6007c31c817310ce0ee4758800700fe06a4379872f0bc2010c2c583c110fe385c6d5860d0c2a0c045418289041200bc2d540438a2e144c01a86390cf2194c0218ef30902029c4eb40439cf21bd46c581a11bc23e8200fc5cd02a613845398e19003e033c28985731d0900fe003807f1e6e000c02d800700fe00c43b98033003639e437a8717054a204c02485468073001c02c402f800e01fc0d48001006221f401984e510260a946cf4007800e00c43b982ed0036289c3a180470512219c01780970fa226a451181cb0c3a30640888220805f0bb4039814101f20dcc4d4401b8062006c440847910f1006e018800110fa15bc49d87be800f00c4176828b0e86000443e800702ee26342b78914800f00c4019877305da0a2c73b88130d66198c35b886708da000443e805b02f2334c29b80ef10f5000601980310072001c3b98e790df61aac000801b00fe0a2c7ed401b8062001c00088130ee606841ee80330e4e016c22684e5208200fc03880f280030004756807e800300e40198031000e1dcc73c86fb0d5600bc43380010f7e0bb47ed801b00e6016a00dc2890b3a26a402b80da800f00e40178033008601fc0d18dfd0df61aac00d804500b61134003877f2122208408a80f8800f057c01b801b0006011402d804300fe001c08e8792800f006c0038003008a016c01c8033008601fc0d18dfd0df61aac7ed8289051a01b44708795009d001e022805b089a010c03f803902be03443b680071a960632022c02f008a1dfc00d80110f2600e4019804300fe068c6fe86f10e0a0f740af802704061e0c1658ced173d011601c8033008601fc0d18dfd0dea362c0af80071a96030a00dc001008601fc01c80330eb6289c01787cb034637f437d86ab1fb601140af801a808b0a2402d88b7051a1ed403687ce8087000401e875b03421c9c776805b0fc63cdc144829d1ea100e6242800107ba1f5c0018d80805f00e42438001006600bc130844d00b60f740bb8d80805f00bc3ad4039806614e40af803900fe)) (q (ReplayFast.packedGroup 1 0x674003803300b6002403f800b051222dc3c0876d00da1dfc29c8f0b00c21e1a005c001001201fc00280030eb62cec3c440099dda0016000803302be) (ReplayFast.packedGroup 0 0x502ee000400280030eb6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25886 : (runProg 6 (evenMask 217) (s25886,get4 s25886 0) p25886).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h40 h48 h68 h72 h76 h88 h90 h94 h102 h108 h112 h114
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s25886 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5164 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1048,(R Z6192 u94 94),Z1048,Z1048⟩,⟨Z2155,(R (R (R Z7315 u24 24) u88 88) u108 108),Z2155,Z2155⟩,(R u63 Z3232 63)⟩,⟨⟨Z247,(R (R Z5335 u26 26) u90 90),Z247,Z247⟩,⟨Z1388,Z6448,Z1388,Z1388⟩,⟨Z2355,(R (R Z7529 u24 24) u88 88),Z2355,Z2355⟩,Z3491⟩,⟨⟨(R Z510 u90 90),(R (R Z5541 u26 26) u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1657 u88 88),(R (R Z6932 u24 24) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2691,(R (R Z7692 u94 94) u108 108),Z2691,Z2691⟩,Z3771⟩,⟨⟨(R u79 Z745 79),(R Z5789 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1941,(R Z7127 u94 94),Z1941,Z1941⟩,Z3003,(R (R (R Z4813 u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5208 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1086,Z6272,Z1086,Z1086⟩,⟨(R Z2184 u108 108),(R (R (R Z7400 u24 24) u88 88) u94 94),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u127 Z3259 127)⟩,⟨⟨(R Z298 u102 102),Z5381,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1429,(R Z6520 u94 94),Z1429,Z1429⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R (R Z7549 u24 24) u40 40) u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3585⟩,⟨⟨(R u76 (R u68 Z602 68) 76),(R (R Z5564 u26 26) u90 90),(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1773,Z6979,Z1773,Z1773⟩,⟨(R Z2776 u50 50),(R Z7741 u40 40),(R Z2776 u50 50),(R Z2776 u50 50)⟩,Z3832⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5845,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z2022,(R Z7166 u108 108),Z2022,Z2022⟩,Z3086,(R Z4857 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5258,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1151 u24 24),(R (R Z6362 u24 24) u88 88),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2241,(R (R Z7497 u24 24) u88 88),Z2241,Z2241⟩,(R u127 Z3292 127)⟩,⟨⟨(R (R Z375 u4 4) u40 40),(R (R (R Z5422 u26 26) u90 90) u102 102),(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,⟨(R Z1496 u94 94),Z6588,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u114 (R u113 Z2571 113) 114),(R (R Z7565 u24 24) u88 88),(R u114 (R u113 Z2571 113) 114),(R u114 (R u113 Z2571 113) 114)⟩,Z3639⟩,⟨⟨(R u79 Z660 79),(R Z5608 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1832,(R Z7020 u40 40),Z1832,Z1832⟩,⟨(R u127 Z2841 127),(R Z7801 u40 40),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3881⟩,⟨⟨(R (R Z911 u81 81) u90 90),Z6056,(R (R Z911 u81 81) u90 90),(R (R Z911 u81 81) u90 90)⟩,⟨Z2095,(R (R Z7211 u24 24) u88 88),Z2095,Z2095⟩,Z3119,Z5077⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z5296,(R u76 (R u68 Z187 68) 76),(R u76 (R u68 Z187 68) 76)⟩,⟨(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R Z6396 u24 24) u88 88),(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R (R Z1283 u81 81) u90 90) u121 121)⟩,⟨Z2327,(R (R (R Z7513 u24 24) u88 88) u94 94),Z2327,Z2327⟩,Z3395⟩,⟨⟨(R u65 Z450 65),(R (R Z5520 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6676 u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2657,Z7663,Z2657,Z2657⟩,Z3710⟩,⟨⟨Z712,Z5731,Z712,Z712⟩,⟨Z1885,(R (R Z7085 u24 24) u88 88),Z1885,Z1885⟩,⟨(R Z2910 u88 88),(R Z7848 u108 108),(R Z2910 u88 88),(R Z2910 u88 88)⟩,(R Z4758 u72 72)⟩,⟨⟨Z979,Z6110,Z979,Z979⟩,⟨Z2138,(R Z7252 u108 108),Z2138,Z2138⟩,Z3195,(R (R Z5113 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5178,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1063,(R Z6208 u40 40),Z1063,Z1063⟩,⟨Z2159,(R (R Z7319 u24 24) u88 88),Z2159,Z2159⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨Z261,Z5345,Z261,Z261⟩,⟨Z1394,Z6472,Z1394,Z1394⟩,⟨(R u48 Z2361 48),(R (R Z7536 u24 24) u88 88),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3498⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5545 u26 26) u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6949 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2701 49),(R Z7711 u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3794⟩,⟨⟨(R u79 Z749 79),(R Z5799 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1945 u40 40),Z7133,(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z3018,(R (R (R (R Z4817 u26 26) u72 72) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5223 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1096,(R (R Z6294 u24 24) u88 88),Z1096,Z1096⟩,⟨(R Z2188 u108 108),(R (R Z7407 u24 24) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3264⟩,⟨⟨(R u15 Z308 15),(R Z5388 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u76 Z1440 76),Z6540,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7553 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3596⟩,⟨⟨(R u15 Z621 15),(R (R Z5570 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1788,(R Z6991 u94 94),Z1788,Z1788⟩,⟨(R u114 Z2792 114),(R Z7752 u40 40),(R u114 Z2792 114),(R u114 Z2792 114)⟩,Z3848⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5855,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2029,Z7186,Z2029,Z2029⟩,Z3092,(R (R Z4869 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5268 u102 102),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1168,(R (R Z6372 u24 24) u88 88),Z1168,Z1168⟩,⟨Z2250,(R (R (R Z7501 u24 24) u88 88) u94 94),Z2250,Z2250⟩,(R u127 Z3299 127)⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),(R (R Z5430 u26 26) u90 90),(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1503,(R Z6612 u108 108),Z1503,Z1503⟩,⟨(R u114 (R u113 Z2575 113) 114),(R Z7625 u108 108),(R u114 (R u113 Z2575 113) 114),(R u114 (R u113 Z2575 113) 114)⟩,Z3647⟩,⟨⟨Z683,Z5662,Z683,Z683⟩,⟨Z1845,(R Z7029 u108 108),Z1845,Z1845⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7824 u40 40) u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,(R (R Z4257 u26 26) u90 90)⟩,⟨⟨Z941,Z6068,Z941,Z941⟩,⟨Z2107,(R Z7227 u94 94),Z2107,Z2107⟩,(R Z3123 u108 108),Z5087⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5317,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1341,(R Z6406 u94 94),Z1341,Z1341⟩,⟨Z2339,(R (R (R (R Z7517 u24 24) u88 88) u94 94) u108 108),Z2339,Z2339⟩,Z3413⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R Z5525 u26 26) u90 90),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6696,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2667,(R Z7670 u40 40),Z2667,Z2667⟩,Z3733⟩,⟨⟨(R Z720 u94 94),(R Z5755 u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1912,(R (R Z7089 u24 24) u88 88),Z1912,Z1912⟩,(R u49 Z2921 49),(R Z4767 u72 72)⟩,⟨⟨Z998,Z6132,Z998,Z998⟩,⟨Z2142,(R (R Z7273 u40 40) u108 108),Z2142,Z2142⟩,Z3200,Z5140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5193,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1074 u81 81) u117 117),Z6228,(R (R Z1074 u81 81) u117 117),(R (R Z1074 u81 81) u117 117)⟩,⟨Z2170,Z7341,Z2170,Z2170⟩,(R u127 Z3251 127)⟩,⟨⟨Z270,Z5363,Z270,Z270⟩,⟨Z1412,Z6492,Z1412,Z1412⟩,⟨Z2368,(R (R (R Z7541 u24 24) u88 88) u108 108),Z2368,Z2368⟩,Z3524⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5552 u26 26) u90 90) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1733 u50 50),(R (R Z6955 u24 24) u88 88),(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨Z2753,(R (R Z7724 u94 94) u108 108),Z2753,Z2753⟩,Z3813⟩,⟨⟨(R u79 Z753 79),(R Z5805 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z7147 u108 108),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,(R u63 Z3035 63),(R (R (R Z4824 u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5228 u26 26) u90 90),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1121,(R Z6330 u108 108),Z1121,Z1121⟩,⟨Z2204,(R Z7448 u108 108),Z2204,Z2204⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z318 15),Z5402,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1470,(R Z6552 u108 108),Z1470,Z1470⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),(R (R (R Z7557 u24 24) u88 88) u108 108),(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,Z3617⟩,⟨⟨(R u79 Z645 79),(R (R Z5575 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1813 u97 97),Z6997,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2806,(R Z7759 u108 108),Z2806,Z2806⟩,Z3861⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6030,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z2079 u72 72) u102 102),(R (R Z7203 u24 24) u88 88),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,Z3099,(R Z4887 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5275,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1179 u88 88),(R (R Z6380 u24 24) u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u48 Z2259 48),(R (R (R Z7505 u24 24) u40 40) u88 88),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3324⟩,⟨⟨(R u1 Z426 1),Z5466,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1510,(R (R Z6636 u40 40) u108 108),Z1510,Z1510⟩,⟨(R u49 Z2595 49),(R Z7640 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3668⟩,⟨⟨Z691,Z5711,Z691,Z691⟩,⟨(R u68 Z1854 68),(R (R Z7039 u24 24) u88 88),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2891,(R Z7833 u108 108),Z2891,Z2891⟩,(R (R Z4409 u26 26) u90 90)⟩,⟨⟨(R Z964 u81 81),Z6080,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2116,(R Z7238 u94 94),Z2116,Z2116⟩,(R u63 Z3138 63),(R (R Z5103 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5327 u26 26) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1366,Z6426,Z1366,Z1366⟩,⟨Z2345,(R (R (R Z7521 u24 24) u88 88) u94 94),Z2345,Z2345⟩,Z3452⟩,⟨⟨(R Z484 u26 26),(R (R Z5532 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1628 u24 24),(R Z6890 u94 94),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2671 u50 50),(R Z7678 u108 108),(R Z2671 u50 50),(R Z2671 u50 50)⟩,Z3759⟩,⟨⟨(R u15 Z728 15),Z5768,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R Z1922 u97 97) u102 102) u117 117),(R (R Z7093 u24 24) u88 88),(R (R (R Z1922 u97 97) u102 102) u117 117),(R (R (R Z1922 u97 97) u102 102) u117 117)⟩,Z2965,(R (R Z4775 u72 72) u102 102)⟩,⟨⟨(R u68 Z1006 68),(R Z6152 u108 108),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2147,(R Z7286 u108 108),Z2147,Z2147⟩,Z3217,Z5150⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5199 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,Z6248,Z1082,Z1082⟩,⟨Z2180,(R (R Z7378 u40 40) u108 108),Z2180,Z2180⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z294 u72 72),Z5372,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z6504 u94 94),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2393,(R (R Z7545 u24 24) u88 88),Z2393,Z2393⟩,Z3553⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5557 u26 26) u90 90) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1737 u50 50),Z6972,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨Z2768,(R Z7730 u94 94),Z2768,Z2768⟩,Z3826⟩,⟨⟨(R u15 Z760 15),Z5821,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2007,Z7160,Z2007,Z2007⟩,(R u127 Z3051 127),(R Z4847 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5233 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z6354 u24 24) u88 88),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R Z2236 u108 108),(R (R (R Z7490 u24 24) u88 88) u94 94),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u79 Z343 79),(R (R Z5418 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1492,Z6572,Z1492,Z1492⟩,⟨(R (R u49 Z2524 49) u50 50),(R (R Z7561 u24 24) u88 88),(R (R u49 Z2524 49) u50 50),(R (R u49 Z2524 49) u50 50)⟩,Z3632⟩,⟨⟨(R u79 Z656 79),(R (R Z5585 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1818,(R Z7011 u108 108),Z1818,Z1818⟩,⟨(R u63 Z2815 63),Z7764,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3874⟩,⟨⟨(R (R Z888 u26 26) u50 50),(R (R Z6046 u24 24) u88 88),(R (R Z888 u26 26) u50 50),(R (R Z888 u26 26) u50 50)⟩,⟨Z2083,(R (R Z7207 u24 24) u88 88),Z2083,Z2083⟩,Z3110,Z5063⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),(R Z5283 u102 102),(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,⟨(R Z1259 u26 26),(R (R Z6388 u24 24) u88 88),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2313,(R (R Z7509 u24 24) u88 88),Z2313,Z2313⟩,Z3376⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5512 u26 26) u90 90) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1520,(R Z6656 u108 108),Z1520,Z1520⟩,⟨Z2647,Z7648,Z2647,Z2647⟩,Z3683⟩,⟨⟨Z704,(R Z5719 u102 102),Z704,Z704⟩,⟨(R Z1865 u108 108),(R (R Z7068 u24 24) u88 88),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2906,(R Z7843 u108 108),Z2906,Z2906⟩,(R Z4751 u72 72)⟩,⟨⟨(R (R Z969 u81 81) u115 115),Z6094,(R (R Z969 u81 81) u115 115),(R (R Z969 u81 81) u115 115)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z7245 u94 94),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,(R u127 Z3166 127),(R (R Z5108 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z5331 u26 26) u90 90) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1371,Z6434,Z1371,Z1371⟩,⟨(R u48 Z2350 48),(R (R Z7525 u24 24) u88 88),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3460⟩,⟨⟨Z492,(R (R Z5536 u26 26) u90 90),Z492,Z492⟩,⟨(R (R Z1653 u88 88) u94 94),Z6905,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u114 Z2686 114),Z7685,(R u114 Z2686 114),(R u114 Z2686 114)⟩,Z3763⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5777,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1931,(R Z7118 u94 94),Z1931,Z1931⟩,(R (R Z2989 u26 26) u50 50),(R (R Z4790 u72 72) u102 102)⟩,⟨⟨(R Z1018 u88 88),Z6172,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2151,(R (R (R Z7309 u24 24) u88 88) u94 94),Z2151,Z2151⟩,(R Z3226 u94 94),(R Z5158 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5170,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1051,Z6196,Z1051,Z1051⟩,⟨Z2156,(R (R Z7316 u24 24) u88 88),Z2156,Z2156⟩,(R u63 Z3234 63)⟩,⟨⟨Z251,(R (R Z5337 u26 26) u90 90),Z251,Z251⟩,⟨Z1390,Z6460,Z1390,Z1390⟩,⟨Z2358,(R (R Z7530 u24 24) u88 88),Z2358,Z2358⟩,Z3493⟩,⟨⟨Z512,(R (R (R Z5542 u26 26) u90 90) u102 102),Z512,Z512⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6946 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2692,(R Z7696 u94 94),Z2692,Z2692⟩,Z3773⟩,⟨⟨(R u79 Z746 79),(R Z5795 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1942,Z7128,Z1942,Z1942⟩,(R u114 Z3005 114),(R (R (R Z4814 u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5212,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1093,(R Z6276 u108 108),Z1093,Z1093⟩,⟨(R Z2185 u108 108),(R (R Z7401 u24 24) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u127 Z3260 127)⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z5382 u102 102),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R u76 Z1430 76),(R Z6530 u94 94),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R (R Z7550 u24 24) u40 40) u88 88),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3587⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R (R Z5566 u26 26) u90 90),(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1774,Z6980,Z1774,Z1774⟩,⟨(R Z2778 u50 50),(R Z7743 u108 108),(R Z2778 u50 50),(R Z2778 u50 50)⟩,Z3842⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5850,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z2024,Z7167,Z2024,Z2024⟩,Z3087,(R Z4858 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5259 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1153 u24 24),(R (R Z6364 u24 24) u88 88),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u48 Z2243 48),(R (R Z7498 u24 24) u88 88),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u127 Z3294 127)⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),(R (R Z5424 u26 26) u90 90),(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨(R Z1497 u94 94),Z6600,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u114 (R u113 Z2572 113) 114),(R (R Z7566 u24 24) u88 88),(R u114 (R u113 Z2572 113) 114),(R u114 (R u113 Z2572 113) 114)⟩,Z3641⟩,⟨⟨Z669,(R Z5623 u102 102),Z669,Z669⟩,⟨(R Z1839 u40 40),Z7024,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u127 Z2852 127),(R Z7810 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3885⟩,⟨⟨Z917,(R Z6058 u94 94),Z917,Z917⟩,⟨Z2096,(R (R Z7212 u24 24) u88 88),Z2096,Z2096⟩,(R Z3120 u108 108),Z5078⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z5297,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R Z6398 u24 24) u88 88),(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R (R Z1285 u81 81) u90 90) u121 121)⟩,⟨Z2328,(R (R (R Z7514 u24 24) u88 88) u94 94),Z2328,Z2328⟩,Z3397⟩,⟨⟨(R u65 Z452 65),(R (R Z5521 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6684 u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2664,Z7664,Z2664,Z2664⟩,Z3718⟩,⟨⟨Z715,Z5736,Z715,Z715⟩,⟨Z1894,(R (R Z7086 u24 24) u88 88),Z1894,Z1894⟩,⟨(R Z2911 u88 88),Z7849,(R Z2911 u88 88),(R Z2911 u88 88)⟩,(R (R Z4759 u72 72) u102 102)⟩,⟨⟨Z985,(R (R Z6114 u24 24) u88 88),Z985,Z985⟩,⟨Z2139,Z7254,Z2139,Z2139⟩,Z3196,(R (R Z5114 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5185,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1070 u81 81),Z6212,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2167,(R Z7332 u94 94),Z2167,Z2167⟩,(R u127 Z3248 127)⟩,⟨⟨Z262,Z5352,Z262,Z262⟩,⟨Z1399,(R Z6476 u108 108),Z1399,Z1399⟩,⟨(R u48 Z2362 48),(R (R Z7537 u24 24) u88 88),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3510⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5548 u26 26) u90 90),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1712,(R (R Z6951 u24 24) u88 88),Z1712,Z1712⟩,⟨(R u49 Z2706 49),(R (R Z7715 u40 40) u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3799⟩,⟨⟨(R u79 Z750 79),(R Z5800 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1946 u40 40),Z7134,(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u63 Z3019 63),(R (R (R Z4819 u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5224 u26 26) u90 90),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1108,(R (R Z6296 u24 24) u88 88),Z1108,Z1108⟩,⟨Z2189,(R (R Z7408 u24 24) u88 88),Z2189,Z2189⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z309 15),(R Z5389 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1442 u90 90),(R Z6541 u40 40),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),(R (R Z7554 u24 24) u88 88),(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,Z3613⟩,⟨⟨(R u15 Z622 15),(R (R Z5571 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1789,Z6993,Z1789,Z1789⟩,⟨Z2794,(R Z7754 u108 108),Z2794,Z2794⟩,Z3849⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5868,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2062,(R (R Z7188 u24 24) u88 88),Z2062,Z2062⟩,Z3093,(R (R Z4875 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5270,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1171,(R (R (R Z6374 u24 24) u40 40) u88 88),Z1171,Z1171⟩,⟨(R u48 Z2253 48),(R (R Z7502 u24 24) u88 88),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3317⟩,⟨⟨Z406,Z5446,Z406,Z406⟩,⟨Z1504,Z6616,Z1504,Z1504⟩,⟨(R u114 (R u113 Z2576 113) 114),Z7627,(R u114 (R u113 Z2576 113) 114),(R u114 (R u113 Z2576 113) 114)⟩,Z3654⟩,⟨⟨Z688,Z5706,Z688,Z688⟩,⟨(R u68 Z1848 68),Z7031,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7826 u40 40) u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,(R (R Z4259 u26 26) u90 90)⟩,⟨⟨Z948,Z6070,Z948,Z948⟩,⟨Z2108,Z7228,Z2108,Z2108⟩,(R u63 Z3126 63),(R (R Z5088 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5318 u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1343,(R Z6408 u94 94),Z1343,Z1343⟩,⟨Z2341,(R (R (R Z7518 u24 24) u88 88) u94 94),Z2341,Z2341⟩,Z3417⟩,⟨⟨(R Z481 u12 12),(R (R Z5529 u26 26) u90 90),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6700,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2668 u50 50),(R Z7671 u40 40),(R Z2668 u50 50),(R Z2668 u50 50)⟩,Z3735⟩,⟨⟨(R Z721 u94 94),(R Z5758 u102 102),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R (R Z1918 u97 97) u102 102) u117 117),(R (R (R Z7090 u24 24) u88 88) u108 108),(R (R (R Z1918 u97 97) u102 102) u117 117),(R (R (R Z1918 u97 97) u102 102) u117 117)⟩,(R u49 Z2926 49),(R Z4768 u72 72)⟩,⟨⟨(R u68 Z999 68),Z6136,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2144,(R Z7278 u108 108),Z2144,Z2144⟩,Z3201,Z5141⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5194 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1075 u81 81) u117 117),Z6232,(R (R Z1075 u81 81) u117 117),(R (R Z1075 u81 81) u117 117)⟩,⟨Z2171,(R Z7350 u94 94),Z2171,Z2171⟩,(R u127 Z3252 127)⟩,⟨⟨Z272,(R Z5364 u102 102),Z272,Z272⟩,⟨(R (R Z1415 u12 12) u26 26),(R Z6496 u94 94),(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2380,(R (R Z7542 u24 24) u88 88),Z2380,Z2380⟩,Z3536⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5553 u26 26) u90 90) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1734,(R (R Z6956 u24 24) u88 88),Z1734,Z1734⟩,⟨Z2755,(R (R Z7726 u94 94) u108 108),Z2755,Z2755⟩,Z3814⟩,⟨⟨(R u79 Z754 79),(R Z5809 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z2002 u40 40) u47 47),(R (R Z7153 u40 40) u108 108),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,(R u63 Z3036 63),(R (R (R Z4825 u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5229 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1123 u88 88) u94 94),Z6346,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R Z2212 u47 47),Z7476,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z320 15),Z5406,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1471,Z6556,Z1471,Z1471⟩,⟨(R u49 Z2514 49),(R (R (R Z7558 u24 24) u88 88) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3618⟩,⟨⟨(R u79 Z646 79),(R (R Z5579 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1814 u97 97) u115 115),Z6998,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u63 Z2808 63),(R Z7761 u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3864⟩,⟨⟨Z864,Z6036,Z864,Z864⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z7204 u24 24) u88 88) u94 94),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,Z3101,(R Z4888 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5276,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1180 u88 88),(R (R (R Z6382 u24 24) u88 88) u108 108),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2266 u12 12),(R (R Z7506 u24 24) u88 88),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3326⟩,⟨⟨(R u65 Z434 65),(R (R Z5509 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1514,(R Z6648 u40 40),Z1514,Z1514⟩,⟨(R u49 Z2597 49),(R Z7642 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3672⟩,⟨⟨Z694,Z5715,Z694,Z694⟩,⟨(R u68 Z1857 68),Z7041,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2897,(R Z7836 u108 108),Z2897,Z2897⟩,(R (R Z4411 u26 26) u90 90)⟩,⟨⟨(R (R Z965 u81 81) u115 115),(R Z6082 u108 108),(R (R Z965 u81 81) u115 115),(R (R Z965 u81 81) u115 115)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7240 u94 94),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,(R u63 Z3140 63),(R (R Z5104 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5328 u26 26) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1367,Z6428,Z1367,Z1367⟩,⟨Z2347,(R (R Z7522 u24 24) u88 88),Z2347,Z2347⟩,Z3455⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R (R (R Z5533 u26 26) u90 90) u102 102),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1629,(R Z6896 u108 108),Z1629,Z1629⟩,⟨(R Z2673 u50 50),Z7682,(R Z2673 u50 50),(R Z2673 u50 50)⟩,Z3760⟩,⟨⟨(R u15 Z731 15),Z5771,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z7094 u24 24) u88 88),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,Z2966,(R (R (R Z4785 u26 26) u72 72) u90 90)⟩,⟨⟨(R u68 Z1010 68),Z6156,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2148,Z7290,Z2148,Z2148⟩,Z3220,Z5151⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5201,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1083,(R Z6252 u94 94),Z1083,Z1083⟩,⟨Z2181,Z7395,Z2181,Z2181⟩,(R u127 Z3256 127)⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z5373 u102 102),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1425,(R Z6512 u94 94),Z1425,Z1425⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R (R Z7546 u24 24) u40 40) u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3557⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R (R (R Z5558 u26 26) u90 90) u102 102),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨(R (R Z1760 u97 97) u102 102),Z6974,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨Z2769,(R Z7731 u94 94),Z2769,Z2769⟩,Z3829⟩,⟨⟨(R u15 Z761 15),Z5822,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2009,(R Z7163 u108 108),Z2009,Z2009⟩,(R u127 Z3063 127),(R Z4848 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5234 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z6356 u24 24) u88 88),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R Z2237 u108 108),(R (R Z7491 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z344 79),(R (R Z5419 u26 26) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1493,(R Z6576 u40 40),Z1493,Z1493⟩,⟨(R u114 (R u113 Z2568 113) 114),(R (R Z7562 u24 24) u88 88),(R u114 (R u113 Z2568 113) 114),(R u114 (R u113 Z2568 113) 114)⟩,Z3633⟩,⟨⟨(R u79 Z657 79),(R (R Z5586 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1820,Z7012,Z1820,Z1820⟩,⟨(R u63 Z2824 63),Z7765,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3875⟩,⟨⟨(R (R Z889 u26 26) u50 50),(R (R Z6048 u24 24) u88 88),(R (R Z889 u26 26) u50 50),(R (R Z889 u26 26) u50 50)⟩,⟨Z2084,(R (R (R Z7208 u24 24) u40 40) u88 88),Z2084,Z2084⟩,Z3112,(R Z5064 u102 102)⟩⟩,⟨⟨⟨(R u68 Z177 68),(R Z5284 u102 102),(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R Z1260 u26 26),(R (R Z6390 u24 24) u88 88),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2318 u47 47),(R (R Z7510 u24 24) u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3378⟩,⟨⟨(R u65 Z446 65),(R (R Z5514 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1553,Z6660,Z1553,Z1553⟩,⟨Z2652,Z7649,Z2652,Z2652⟩,Z3697⟩,⟨⟨Z706,(R Z5720 u102 102),Z706,Z706⟩,⟨Z1871,(R (R Z7082 u24 24) u88 88),Z1871,Z1871⟩,⟨(R Z2907 u88 88),(R Z7844 u108 108),(R Z2907 u88 88),(R Z2907 u88 88)⟩,(R (R (R Z4754 u26 26) u72 72) u90 90)⟩,⟨⟨Z970,Z6098,Z970,Z970⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z7246 u94 94),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,(R (R Z3175 u117 117) u121 121),(R (R Z5109 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5332 u26 26) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1375,Z6436,Z1375,Z1375⟩,⟨(R u48 Z2351 48),(R (R (R Z7526 u24 24) u88 88) u108 108),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3467⟩,⟨⟨(R u76 Z496 76),(R (R Z5537 u26 26) u90 90),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z6906 u94 94),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u114 Z2687 114),Z7686,(R u114 Z2687 114),(R u114 Z2687 114)⟩,Z3764⟩,⟨⟨(R u79 Z742 79),Z5778,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1932,(R Z7120 u94 94),Z1932,Z1932⟩,(R (R Z2990 u26 26) u50 50),(R Z4791 u72 72)⟩,⟨⟨Z1023,(R (R Z6178 u24 24) u88 88),Z1023,Z1023⟩,⟨Z2152,(R (R Z7310 u24 24) u88 88),Z2152,Z2152⟩,(R Z3227 u94 94),(R Z5159 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5172,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1052,Z6200,Z1052,Z1052⟩,⟨Z2157,(R (R Z7317 u24 24) u88 88),Z2157,Z2157⟩,(R u63 Z3238 63)⟩,⟨⟨Z258,(R (R Z5338 u26 26) u90 90),Z258,Z258⟩,⟨Z1392,Z6464,Z1392,Z1392⟩,⟨(R u48 Z2359 48),(R (R (R Z7532 u24 24) u40 40) u88 88),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3495⟩,⟨⟨(R u15 Z530 15),(R (R Z5543 u26 26) u90 90),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6947 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2693,(R (R Z7698 u40 40) u94 94),Z2693,Z2693⟩,Z3774⟩,⟨⟨(R u79 Z747 79),(R Z5796 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1943,Z7131,Z1943,Z1943⟩,(R u114 Z3008 114),(R (R (R Z4815 u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5213 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1094,Z6280,Z1094,Z1094⟩,⟨(R Z2186 u108 108),(R (R (R Z7404 u24 24) u40 40) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u127 Z3261 127)⟩,⟨⟨Z300,(R Z5383 u102 102),Z300,Z300⟩,⟨(R u76 Z1437 76),(R Z6532 u94 94),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7551 u24 24) u40 40) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3589⟩,⟨⟨(R u76 (R u68 Z608 68) 76),(R (R Z5567 u26 26) u90 90),(R u76 (R u68 Z608 68) 76),(R u76 (R u68 Z608 68) 76)⟩,⟨Z1783,(R Z6988 u94 94),Z1783,Z1783⟩,⟨(R Z2779 u50 50),Z7744,(R Z2779 u50 50),(R Z2779 u50 50)⟩,Z3843⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5851,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2027,(R (R Z7174 u24 24) u88 88),Z2027,Z2027⟩,Z3088,(R (R Z4859 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5261,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1154 u24 24),(R (R Z6368 u24 24) u88 88),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u48 Z2247 48),(R (R Z7499 u24 24) u88 88),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u127 Z3295 127)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5428 u26 26) u90 90),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1499,(R Z6604 u40 40),Z1499,Z1499⟩,⟨(R u114 (R u113 Z2573 113) 114),(R Z7592 u108 108),(R u114 (R u113 Z2573 113) 114),(R u114 (R u113 Z2573 113) 114)⟩,Z3642⟩,⟨⟨Z671,Z5652,Z671,Z671⟩,⟨(R (R Z1840 u4 4) u40 40),(R Z7027 u108 108),(R (R Z1840 u4 4) u40 40),(R (R Z1840 u4 4) u40 40)⟩,⟨Z2859,Z7813,Z2859,Z2859⟩,(R (R Z4197 u26 26) u90 90)⟩,⟨⟨Z922,Z6062,Z922,Z922⟩,⟨Z2104,(R (R Z7213 u24 24) u88 88),Z2104,Z2104⟩,(R Z3121 u108 108),Z5083⟩⟩,⟨⟨⟨Z194,Z5301,Z194,Z194⟩,⟨(R (R (R Z1286 u81 81) u90 90) u121 121),(R (R Z6400 u24 24) u88 88),(R (R (R Z1286 u81 81) u90 90) u121 121),(R (R (R Z1286 u81 81) u90 90) u121 121)⟩,⟨Z2329,(R (R (R (R Z7515 u24 24) u40 40) u88 88) u94 94),Z2329,Z2329⟩,Z3399⟩,⟨⟨Z455,(R (R Z5522 u26 26) u90 90),Z455,Z455⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6688 u108 108),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2665,Z7665,Z2665,Z2665⟩,Z3719⟩,⟨⟨(R Z718 u94 94),Z5737,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1896,(R (R Z7087 u24 24) u88 88),Z1896,Z1896⟩,⟨(R u49 Z2917 49),Z7850,(R u49 Z2917 49),(R u49 Z2917 49)⟩,(R Z4761 u72 72)⟩,⟨⟨(R (R Z995 u4 4) u24 24),(R (R Z6116 u24 24) u88 88),(R (R Z995 u4 4) u24 24),(R (R Z995 u4 4) u24 24)⟩,⟨Z2140,(R Z7260 u108 108),Z2140,Z2140⟩,Z3197,Z5138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5186,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1071 u81 81) u117 117),(R Z6216 u108 108),(R (R Z1071 u81 81) u117 117),(R (R Z1071 u81 81) u117 117)⟩,⟨Z2168,Z7333,Z2168,Z2168⟩,(R u127 Z3249 127)⟩,⟨⟨Z263,(R Z5354 u102 102),Z263,Z263⟩,⟨Z1401,Z6480,Z1401,Z1401⟩,⟨(R u48 Z2363 48),(R (R (R Z7539 u24 24) u40 40) u88 88),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3517⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5550 u26 26) u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1723,(R (R (R Z6952 u24 24) u40 40) u88 88),Z1723,Z1723⟩,⟨(R u49 Z2707 49),(R (R Z7718 u94 94) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3810⟩,⟨⟨(R u79 Z751 79),(R Z5801 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1950 u40 40),(R Z7140 u108 108),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u63 Z3024 63),(R (R (R Z4820 u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5225 u26 26) u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1109,Z6312,Z1109,Z1109⟩,⟨Z2191,(R (R Z7409 u24 24) u88 88),Z2191,Z2191⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z314 15),Z5397,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1447,(R Z6544 u40 40),Z1447,Z1447⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R Z7555 u24 24) u88 88),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3614⟩,⟨⟨(R u15 Z633 15),(R (R Z5572 u26 26) u90 90),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1796,(R Z6994 u40 40),Z1796,Z1796⟩,⟨(R u114 Z2797 114),Z7755,(R u114 Z2797 114),(R u114 Z2797 114)⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5898 u24 24) u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2077 u102 102) u112 112),(R Z7191 u94 94),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,Z3094,(R Z4883 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5271,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1176 u88 88),(R (R (R Z6376 u24 24) u40 40) u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u48 Z2254 48),(R (R Z7503 u24 24) u88 88),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3318⟩,⟨⟨(R u1 Z414 1),Z5453,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1508,Z6628,Z1508,Z1508⟩,⟨(R u114 (R u113 Z2577 113) 114),(R (R Z7638 u94 94) u108 108),(R u114 (R u113 Z2577 113) 114),(R u114 (R u113 Z2577 113) 114)⟩,Z3661⟩,⟨⟨Z689,(R Z5708 u102 102),Z689,Z689⟩,⟨Z1850,Z7032,Z1850,Z1850⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7827 u40 40),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,(R Z4277 u102 102)⟩,⟨⟨Z949,(R Z6076 u40 40),Z949,Z949⟩,⟨Z2110,Z7230,Z2110,Z2110⟩,(R u63 Z3127 63),Z5094⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5320,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1355,Z6412,Z1355,Z1355⟩,⟨Z2342,(R (R (R Z7519 u24 24) u88 88) u94 94),Z2342,Z2342⟩,Z3418⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R (R Z5530 u26 26) u90 90),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1606,Z6706,Z1606,Z1606⟩,⟨(R Z2669 u50 50),(R Z7672 u40 40),(R Z2669 u50 50),(R Z2669 u50 50)⟩,Z3756⟩,⟨⟨(R Z722 u94 94),(R Z5759 u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R Z1919 u97 97) u102 102),(R (R Z7091 u24 24) u88 88),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R u49 Z2929 49),(R (R (R Z4770 u26 26) u72 72) u90 90)⟩,⟨⟨(R u68 Z1004 68),Z6140,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2145,(R Z7284 u108 108),Z2145,Z2145⟩,Z3209,Z5146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5196,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1076,(R (R Z6238 u24 24) u88 88),Z1076,Z1076⟩,⟨Z2172,Z7353,Z2172,Z2172⟩,(R u127 Z3253 127)⟩,⟨⟨Z281,Z5366,Z281,Z281⟩,⟨(R (R Z1417 u12 12) u26 26),(R Z6498 u94 94),(R (R Z1417 u12 12) u26 26),(R (R Z1417 u12 12) u26 26)⟩,⟨Z2381,(R (R Z7543 u24 24) u88 88),Z2381,Z2381⟩,Z3538⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5554 u26 26) u90 90) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1735 u50 50),(R (R Z6957 u24 24) u88 88),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2761,(R Z7727 u94 94),Z2761,Z2761⟩,Z3817⟩,⟨⟨(R u79 Z757 79),(R Z5810 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2004,(R Z7158 u108 108),Z2004,Z2004⟩,(R u63 Z3037 63),(R Z4838 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5230 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z6350 u24 24) u88 88),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R Z2214 u47 47),Z7483,(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u79 Z340 79),Z5411,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1490,Z6564,Z1490,Z1490⟩,⟨(R u49 Z2515 49),(R (R (R Z7559 u24 24) u88 88) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3619⟩,⟨⟨(R u79 Z647 79),(R (R Z5580 u26 26) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1815 u97 97) u115 115),Z6999,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u63 Z2811 63),(R Z7762 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3866⟩,⟨⟨(R (R Z886 u26 26) u50 50),Z6040,(R (R Z886 u26 26) u50 50),(R (R Z886 u26 26) u50 50)⟩,⟨(R (R Z2081 u72 72) u112 112),(R (R Z7205 u24 24) u88 88),(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,Z3106,(R (R Z5059 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5277 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1181,(R (R (R Z6384 u24 24) u88 88) u108 108),Z1181,Z1181⟩,⟨Z2295,(R (R (R Z7507 u24 24) u88 88) u108 108),Z2295,Z2295⟩,Z3327⟩,⟨⟨(R u65 Z437 65),(R (R Z5510 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1515,(R Z6652 u40 40),Z1515,Z1515⟩,⟨(R u49 Z2598 49),Z7644,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3680⟩,⟨⟨Z695,Z5716,Z695,Z695⟩,⟨(R u68 Z1860 68),(R (R Z7054 u24 24) u88 88),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2899,Z7839,Z2899,Z2899⟩,(R Z4593 u102 102)⟩,⟨⟨(R (R Z966 u81 81) u115 115),(R Z6084 u108 108),(R (R Z966 u81 81) u115 115),(R (R Z966 u81 81) u115 115)⟩,⟨(R Z2131 u97 97),(R (R Z7243 u94 94) u108 108),(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R u127 Z3153 127),(R (R Z5105 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5329 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1369,(R Z6430 u108 108),Z1369,Z1369⟩,⟨Z2348,(R (R Z7523 u24 24) u88 88),Z2348,Z2348⟩,Z3456⟩,⟨⟨(R u76 Z486 76),(R (R Z5534 u26 26) u90 90),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1630 u24 24),Z6898,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u114 Z2684 114),Z7683,(R u114 Z2684 114),(R u114 Z2684 114)⟩,Z3761⟩,⟨⟨(R u15 Z732 15),Z5772,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1929,(R Z7113 u108 108),Z1929,Z1929⟩,Z2977,(R Z4788 u72 72)⟩,⟨⟨(R u68 Z1012 68),Z6166,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2149,(R (R Z7293 u24 24) u88 88),Z2149,Z2149⟩,Z3224,Z5155⟩⟩⟩,⟨⟨⟨⟨Z35,Z5202,Z35,Z35⟩,⟨Z1084,Z6256,Z1084,Z1084⟩,⟨Z2182,Z7396,Z2182,Z2182⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z5376,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u76 Z1426 76),(R (R Z6516 u94 94) u108 108),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R (R (R Z7547 u24 24) u40 40) u88 88) u108 108),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3575⟩,⟨⟨(R u76 Z594 76),(R (R Z5559 u26 26) u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1765,(R Z6975 u40 40),Z1765,Z1765⟩,⟨Z2773,(R Z7732 u94 94),Z2773,Z2773⟩,Z3830⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5826,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z2010,(R Z7164 u108 108),Z2010,Z2010⟩,Z3071,(R (R Z4850 u72 72) u102 102)⟩⟩,⟨⟨⟨Z88,(R Z5238 u102 102),Z88,Z88⟩,⟨Z1129,(R (R (R Z6358 u24 24) u88 88) u94 94),Z1129,Z1129⟩,⟨(R Z2238 u108 108),(R (R (R Z7494 u24 24) u40 40) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u79 Z346 79),(R (R Z5420 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1494 u94 94),Z6580,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u114 (R u113 Z2569 113) 114),(R (R Z7563 u24 24) u88 88),(R u114 (R u113 Z2569 113) 114),(R u114 (R u113 Z2569 113) 114)⟩,Z3635⟩,⟨⟨(R u79 Z658 79),(R Z5599 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1821,Z7014,Z1821,Z1821⟩,⟨(R u63 Z2826 63),Z7766,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3879⟩,⟨⟨Z902,Z6050,Z902,Z902⟩,⟨Z2086,(R (R Z7209 u24 24) u88 88),Z2086,Z2086⟩,Z3115,Z5066⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z5292,(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨Z1273,(R (R Z6392 u24 24) u88 88),Z1273,Z1273⟩,⟨(R Z2319 u47 47),(R (R Z7511 u24 24) u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3380⟩,⟨⟨(R u65 Z447 65),(R (R Z5518 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6662,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2655,Z7650,Z2655,Z2655⟩,Z3699⟩,⟨⟨Z708,(R Z5723 u102 102),Z708,Z708⟩,⟨Z1873,(R (R Z7083 u24 24) u88 88),Z1873,Z1873⟩,⟨(R Z2908 u88 88),(R Z7845 u108 108),(R Z2908 u88 88),(R Z2908 u88 88)⟩,(R Z4756 u72 72)⟩,⟨⟨Z972,Z6100,Z972,Z972⟩,⟨Z2136,(R Z7247 u94 94),Z2136,Z2136⟩,Z3177,(R (R Z5110 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5333 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1381,Z6438,Z1381,Z1381⟩,⟨(R u48 Z2352 48),(R (R Z7527 u24 24) u88 88),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3488⟩,⟨⟨(R u76 Z498 76),(R (R Z5539 u26 26) u90 90),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R Z1655 u94 94),(R (R Z6918 u24 24) u88 88),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u114 Z2688 114),Z7687,(R u114 Z2688 114),(R u114 Z2688 114)⟩,Z3765⟩,⟨⟨(R u79 Z743 79),Z5781,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1933,(R (R Z7123 u94 94) u108 108),Z1933,Z1933⟩,(R (R Z2991 u26 26) u50 50),(R Z4797 u72 72)⟩,⟨⟨Z1025,(R (R Z6180 u24 24) u88 88),Z1025,Z1025⟩,⟨Z2153,(R (R Z7311 u24 24) u88 88),Z2153,Z2153⟩,(R Z3228 u94 94),(R Z5160 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5177,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1057,Z6204,Z1057,Z1057⟩,⟨Z2158,(R (R Z7318 u24 24) u88 88),Z2158,Z2158⟩,(R u63 Z3241 63)⟩,⟨⟨Z260,(R (R Z5339 u26 26) u90 90),Z260,Z260⟩,⟨Z1393,(R Z6468 u40 40),Z1393,Z1393⟩,⟨(R u48 Z2360 48),(R (R (R Z7534 u24 24) u88 88) u108 108),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3496⟩,⟨⟨(R u15 Z531 15),(R (R Z5544 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2698 u115 115),(R Z7709 u94 94),(R Z2698 u115 115),(R Z2698 u115 115)⟩,Z3793⟩,⟨⟨(R u79 Z748 79),(R Z5797 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1944,(R Z7132 u108 108),Z1944,Z1944⟩,(R (R Z3014 u90 90) u121 121),(R (R (R Z4816 u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5222 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,Z6292,Z1095,Z1095⟩,⟨Z2187,(R (R (R Z7406 u24 24) u88 88) u108 108),Z2187,Z2187⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z302 15),(R Z5384 u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u76 Z1439 76),Z6536,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z7552 u24 24) u88 88) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3591⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z5569 u26 26) u90 90),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1786,(R Z6989 u94 94),Z1786,Z1786⟩,⟨(R u114 Z2790 114),Z7746,(R u114 Z2790 114),(R u114 Z2790 114)⟩,Z3847⟩,⟨⟨(R u79 Z787 79),Z5852,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2028,(R Z7177 u94 94),Z2028,Z2028⟩,Z3091,(R Z4861 u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5267,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1167,(R (R Z6370 u24 24) u88 88),Z1167,Z1167⟩,⟨(R u48 Z2248 48),(R (R Z7500 u24 24) u88 88),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u127 Z3297 127)⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),(R (R Z5429 u26 26) u90 90),(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨Z1502,Z6608,Z1502,Z1502⟩,⟨(R u114 (R u113 Z2574 113) 114),Z7620,(R u114 (R u113 Z2574 113) 114),(R u114 (R u113 Z2574 113) 114)⟩,Z3644⟩,⟨⟨Z677,Z5655,Z677,Z677⟩,⟨(R (R Z1844 u4 4) u40 40),(R Z7028 u108 108),(R (R Z1844 u4 4) u40 40),(R (R Z1844 u4 4) u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7818 u40 40) u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,(R (R Z4199 u26 26) u90 90)⟩,⟨⟨Z934,Z6064,Z934,Z934⟩,⟨Z2105,(R (R Z7214 u24 24) u88 88),Z2105,Z2105⟩,(R Z3122 u108 108),Z5086⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5313 u26 26) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1287 u81 81) u121 121),Z6404,(R (R Z1287 u81 81) u121 121),(R (R Z1287 u81 81) u121 121)⟩,⟨Z2330,(R (R (R Z7516 u24 24) u88 88) u94 94),Z2330,Z2330⟩,Z3412⟩,⟨⟨Z459,(R (R (R Z5523 u26 26) u90 90) u102 102),Z459,Z459⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6690,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2666,(R (R Z7668 u40 40) u108 108),Z2666,Z2666⟩,Z3729⟩,⟨⟨Z719,Z5752,Z719,Z719⟩,⟨Z1897,(R (R (R Z7088 u24 24) u40 40) u88 88),Z1897,Z1897⟩,⟨(R u49 Z2920 49),Z7852,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4766 u72 72)⟩,⟨⟨(R (R Z996 u4 4) u24 24),Z6118,(R (R Z996 u4 4) u24 24),(R (R Z996 u4 4) u24 24)⟩,⟨Z2141,Z7262,Z2141,Z2141⟩,Z3198,(R Z5139 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5192,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1072 u81 81) u117 117),Z6220,(R (R Z1072 u81 81) u117 117),(R (R Z1072 u81 81) u117 117)⟩,⟨Z2169,Z7335,Z2169,Z2169⟩,(R u127 Z3250 127)⟩,⟨⟨Z267,Z5362,Z267,Z267⟩,⟨Z1403,Z6488,Z1403,Z1403⟩,⟨(R u48 Z2364 48),(R (R Z7540 u24 24) u88 88),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3521⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R (R Z5551 u26 26) u90 90) u102 102),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1725,(R (R (R Z6954 u24 24) u88 88) u108 108),Z1725,Z1725⟩,⟨(R u49 Z2719 49),(R Z7720 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3811⟩,⟨⟨(R u79 Z752 79),(R Z5802 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1977,Z7142,Z1977,Z1977⟩,(R u63 Z3025 63),(R (R (R Z4823 u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z5226 u26 26) u90 90) u102 102),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1112,(R Z6324 u40 40),Z1112,Z1112⟩,⟨Z2203,(R (R Z7410 u24 24) u88 88),Z2203,Z2203⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u15 Z315 15),Z5401,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1452,Z6548,Z1452,Z1452⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R (R Z7556 u24 24) u88 88),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,Z3616⟩,⟨⟨(R u15 Z634 15),(R (R Z5574 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6996 u108 108),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R Z2803 u102 102) u117 117),Z7758,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,Z3860⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5902,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R Z7202 u24 24) u88 88),(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z2078 u72 72) u102 102) u112 112)⟩,Z3096,(R Z4886 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5274,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1177 u88 88),(R (R Z6378 u24 24) u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2256,(R (R Z7504 u24 24) u88 88),Z2256,Z2256⟩,Z3320⟩,⟨⟨(R u1 Z415 1),Z5463,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1509,(R Z6632 u40 40),Z1509,Z1509⟩,⟨(R u114 Z2593 114),(R Z7639 u94 94),(R u114 Z2593 114),(R u114 Z2593 114)⟩,Z3666⟩,⟨⟨Z690,Z5710,Z690,Z690⟩,⟨(R u68 Z1851 68),Z7034,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2888,(R Z7831 u40 40),Z2888,Z2888⟩,(R Z4279 u102 102)⟩,⟨⟨Z960,Z6078,Z960,Z960⟩,⟨Z2113,Z7236,Z2113,Z2113⟩,(R u63 Z3128 63),(R (R Z5102 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5325,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1356,(R Z6424 u40 40),Z1356,Z1356⟩,⟨Z2344,(R (R (R Z7520 u24 24) u88 88) u94 94),Z2344,Z2344⟩,Z3420⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R Z5531 u26 26) u90 90),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R Z1627 u24 24),(R (R Z6887 u24 24) u88 88),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2670 u50 50),Z7675,(R Z2670 u50 50),(R Z2670 u50 50)⟩,Z3758⟩,⟨⟨(R Z723 u94 94),(R Z5760 u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R (R Z1920 u97 97) u102 102) u117 117),(R (R Z7092 u24 24) u88 88),(R (R (R Z1920 u97 97) u102 102) u117 117),(R (R (R Z1920 u97 97) u102 102) u117 117)⟩,(R u49 Z2932 49),(R Z4774 u72 72)⟩,⟨⟨Z1005,(R Z6144 u40 40),Z1005,Z1005⟩,⟨Z2146,(R Z7285 u108 108),Z2146,Z2146⟩,Z3215,(R Z5148 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5197,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1081,(R (R Z6240 u24 24) u88 88),Z1081,Z1081⟩,⟨Z2179,Z7364,Z2179,Z2179⟩,(R u127 Z3254 127)⟩,⟨⟨Z290,Z5371,Z290,Z290⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z6500 u94 94),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2384,(R (R Z7544 u24 24) u88 88),Z2384,Z2384⟩,Z3542⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5556 u26 26) u90 90) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1736 u50 50),(R (R Z6958 u24 24) u88 88),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2767,(R Z7728 u94 94),Z2767,Z2767⟩,Z3823⟩,⟨⟨Z758,(R Z5816 u102 102),Z758,Z758⟩,⟨Z2006,Z7159,Z2006,Z2006⟩,(R u127 Z3050 127),(R Z4842 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5232 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1125 u88 88),(R (R Z6352 u24 24) u88 88),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2229,(R (R Z7489 u24 24) u88 88),Z2229,Z2229⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z341 79),Z5417,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1491,Z6568,Z1491,Z1491⟩,⟨(R u49 Z2518 49),(R (R (R Z7560 u24 24) u88 88) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3620⟩,⟨⟨(R u79 Z648 79),(R (R Z5584 u26 26) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z7009 u40 40),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u63 Z2814 63),Z7763,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3868⟩,⟨⟨(R Z887 u50 50),Z6042,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R Z7206 u24 24) u88 88),(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,Z3108,Z5062⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),(R Z5278 u102 102),(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨Z1235,(R (R Z6386 u24 24) u88 88),Z1235,Z1235⟩,⟨Z2300,(R (R Z7508 u24 24) u88 88),Z2300,Z2300⟩,Z3328⟩,⟨⟨(R u65 Z440 65),(R (R Z5511 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1516,(R Z6654 u108 108),Z1516,Z1516⟩,⟨(R u49 Z2610 49),(R Z7645 u40 40),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3682⟩,⟨⟨Z702,(R Z5718 u102 102),Z702,Z702⟩,⟨(R u68 Z1863 68),Z7065,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2902,Z7841,Z2902,Z2902⟩,Z4649⟩,⟨⟨(R (R Z967 u81 81) u115 115),Z6086,(R (R Z967 u81 81) u115 115),(R (R Z967 u81 81) u115 115)⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z7244 u94 94),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,(R u127 Z3154 127),(R (R (R Z5106 u26 26) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5330 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1370,(R Z6432 u108 108),Z1370,Z1370⟩,⟨(R u48 Z2349 48),(R (R (R Z7524 u24 24) u40 40) u88 88),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3458⟩,⟨⟨(R u76 Z489 76),(R (R Z5535 u26 26) u90 90),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1631 u24 24),(R (R Z6903 u24 24) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u114 Z2685 114),Z7684,(R u114 Z2685 114),(R u114 Z2685 114)⟩,Z3762⟩,⟨⟨(R u15 Z735 15),Z5773,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1930,Z7115,Z1930,Z1930⟩,(R Z2986 u50 50),(R Z4789 u72 72)⟩,⟨⟨(R u68 Z1016 68),Z6168,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2150,(R (R Z7308 u24 24) u88 88),Z2150,Z2150⟩,(R Z3225 u94 94),Z5156⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5203,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1085,Z6264,Z1085,Z1085⟩,⟨(R Z2183 u108 108),(R (R Z7399 u24 24) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u127 Z3258 127)⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z5380,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u76 Z1428 76),(R Z6518 u94 94),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2397 u112 112),(R (R (R Z7548 u24 24) u40 40) u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3582⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R (R Z5560 u26 26) u90 90),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1770,Z6978,Z1770,Z1770⟩,⟨(R Z2774 u50 50),Z7737,(R Z2774 u50 50),(R Z2774 u50 50)⟩,Z3831⟩,⟨⟨(R u15 Z766 15),Z5841,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2013,(R Z7165 u108 108),Z2013,Z2013⟩,Z3085,(R Z4852 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5247,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1150 u24 24),(R (R (R Z6360 u24 24) u88 88) u94 94),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2240 u108 108),(R (R (R Z7496 u24 24) u88 88) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z349 u72 72),(R (R Z5421 u26 26) u90 90),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1495 u94 94),(R Z6584 u108 108),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u114 (R u113 Z2570 113) 114),(R (R Z7564 u24 24) u88 88),(R u114 (R u113 Z2570 113) 114),(R u114 (R u113 Z2570 113) 114)⟩,Z3637⟩,⟨⟨(R u79 Z659 79),Z5607,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1826,(R Z7019 u40 40),Z1826,Z1826⟩,⟨(R u127 Z2840 127),(R Z7800 u40 40),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3880⟩,⟨⟨(R u114 Z903 114),Z6052,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z2087,(R (R (R Z7210 u24 24) u88 88) u108 108),Z2087,Z2087⟩,(R Z3118 u108 108),(R (R Z5074 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z5295,(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z6394 u24 24) u88 88),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2326,(R (R (R Z7512 u24 24) u88 88) u94 94),Z2326,Z2326⟩,Z3392⟩,⟨⟨(R u65 Z449 65),(R (R Z5519 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6672,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2656,(R Z7660 u40 40),Z2656,Z2656⟩,Z3703⟩,⟨⟨Z710,(R Z5724 u102 102),Z710,Z710⟩,⟨Z1879,(R (R (R Z7084 u24 24) u88 88) u94 94),Z1879,Z1879⟩,⟨(R Z2909 u88 88),(R Z7846 u108 108),(R Z2909 u88 88),(R Z2909 u88 88)⟩,(R Z4757 u72 72)⟩,⟨⟨Z974,Z6108,Z974,Z974⟩,⟨Z2137,Z7248,Z2137,Z2137⟩,Z3194,(R (R Z5112 u26 26) u90 90)⟩⟩,⟨⟨⟨Z244,(R (R Z5334 u26 26) u90 90),Z244,Z244⟩,⟨Z1382,Z6446,Z1382,Z1382⟩,⟨Z2353,(R (R Z7528 u24 24) u88 88),Z2353,Z2353⟩,Z3489⟩,⟨⟨(R u76 Z500 76),(R (R Z5540 u26 26) u90 90),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R (R Z1656 u88 88) u94 94),Z6920,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2690,(R (R Z7690 u40 40) u94 94),Z2690,Z2690⟩,Z3767⟩,⟨⟨(R u79 Z744 79),Z5788,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1934,(R Z7125 u94 94),Z1934,Z1934⟩,(R u114 Z3002 114),(R (R (R Z4799 u26 26) u72 72) u90 90)⟩,⟨⟨Z1046,Z6184,Z1046,Z1046⟩,⟨Z2154,(R (R (R Z7313 u24 24) u40 40) u88 88),Z2154,Z2154⟩,(R Z3229 u94 94),(R Z5163 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25886 ok25886)
