import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s37403 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 801730903021076492) (lf 57349)) (node (lf 51131384569869) (lf 963883580894396494) (lf 103361073053756) (lf 51131384569869)) (node (lf 35738222026797) (lf 102258876825644) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990819) (lf 1004418175557320724) (lf 1990819) (lf 1990819))) (node (node (lf 9740061028098951421956) (lf 3342697) (lf 1098968478964940820) (lf 9740061028098951421956)) (node (lf 319523) (lf 702645109048705048) (lf 319523) (lf 319523)) (node (lf 127008023044231) (lf 918833288352202804) (lf 127008023044231) (lf 127008023044231)) (node (lf 1657395039200723048) (lf 93464864260138) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731956875) (lf 85764591607836) (lf 945853789289201714) (lf 9731956875)) (node (lf 1966224) (lf 109961632088092) (lf 1966224) (lf 1966224)) (node (lf 1071978770998018190) (lf 136347764326464) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136905775554745) (lf 122610311200836) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12147925125) (lf 963877534721294388) (lf 909820589123387434) (lf 12147925125)) (node (lf 101717107957911) (lf 13422133288) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139091) (lf 1004403881100640264) (lf 138003542139091) (lf 138003542139091)) (node (lf 3293443) (lf 6936642379230459625480) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597575) (lf 3293511) (lf 7453250294686092181516) (lf 1597575)) (node (lf 121506572181645) (lf 136354475827320) (lf 1098993765584666706) (lf 121506572181645)) (node (lf 68723570810925) (lf 15034023980) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040911015) (lf 122608164307004) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885787659) (lf 3187075) (lf 9002812830075578630164) (lf 2885787659)) (node (lf 88859811120685952419553314) (lf 83567179038744) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 99739700883462732043010058) (lf 123157516648502) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16443662515) (lf 1004418177570586674) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389081661512712200) (lf 123158389817372) (lf 103365099520060) (lf 10035389081661512712200)) (node (lf 8929061901273753084066) (lf 1080949679992438812) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12470512451469747699730) (lf 119860190216282) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846315707) (lf 1004418179181199434) (lf 16846315707) (lf 16846315707))) (node (node (lf 7896026202252887867526) (lf 123158390030390) (lf 846777889579302968) (lf 7896026202252887867526)) (node (lf 31339772813337) (lf 98964368425000) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398229021) (lf 1099000913752653832) (lf 51133398229021) (lf 51133398229021)) (node (lf 3277077) (lf 1098968478159634440) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3195219) (lf 7453331359479384997900) (lf 11074084997)) (node (lf 778263) (lf 109960826781712) (lf 778263) (lf 778263)) (node (lf 1564847) (lf 1117024657037197356) (lf 1564847) (lf 1564847)) (node (lf 1925291) (lf 11006632024) (lf 1925291) (lf 1925291))) (node (node (lf 24740957888523) (lf 783715955024183312) (lf 909808495569223700) (lf 24740957888523)) (node (lf 10920940896786378440712) (lf 8043600154838469885976) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8634058124478159274122) (lf 1080966172667019322) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905641320629) (lf 122607895248952) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12013707411) (lf 136352529055784) (lf 11006574672) (lf 12013707411)) (node (lf 11363716799950966136852) (lf 837755300919853084) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16376283284) (lf 8855401038958056620110) (lf 16376283284) (lf 16376283284)) (node (lf 1007711) (lf 1004423677276291154) (lf 1007711) (lf 1007711))) (node (node (lf 101715094462613) (lf 13423370304) (lf 891813888269008952) (lf 101715094462613)) (node (lf 66524816023577) (lf 113263120072744) (lf 66524816023577) (lf 66524816023577)) (node (lf 1008927827197264028) (lf 909804096918732812) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3162407) (lf 801715507442368520) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3440987) (lf 76971720179724) (lf 13355786375)) (node (lf 1826959) (lf 79173159223312) (lf 1826959) (lf 1826959)) (node (lf 11953940561512599404548) (lf 837768495059386420) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7584211023) (lf 860290894061338662) (lf 7584211023) (lf 7584211023))) (node (node (lf 112710479126669) (lf 878300893584719896) (lf 1098969579550310438) (lf 112710479126669)) (node (lf 164930771066892) (lf 1117002668952191000) (lf 164930771066892) (lf 164930771066892)) (node (lf 14832738445) (lf 136352864600128) (lf 14832738445) (lf 14832738445)) (node (lf 16577880279) (lf 990895278490615868) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182836931263069331460) (lf 878300895061114926) (lf 846767995316830246) (lf 10182836931263069331460)) (node (lf 134702591025301) (lf 8043699236229295472668) (lf 134702591025301) (lf 134702591025301)) (node (lf 999917328870719638) (lf 1117015867520909402) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445859000902036996286) (lf 5460866824533992112136) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361555) (lf 117661167542358) (lf 945859281344299068) (lf 10537361555)) (node (lf 103916399648923) (lf 1117024657037197352) (lf 103916399648923) (lf 103916399648923)) (node (lf 942183) (lf 122606553563156) (lf 942183) (lf 942183)) (node (lf 3227955) (lf 74772696924168) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 90119) (lf 3522881) (lf 891802895568650252) (lf 90119)) (node (lf 103914386186389) (lf 981902377450422358) (lf 111056043720772) (lf 103914386186389)) (node (lf 33539064504349) (lf 1116994970222805036) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852597349) (lf 122605479460884) (lf 7852597349) (lf 7852597349))) (node (node (lf 84122371432581) (lf 3506545) (lf 6789167512429386874900) (lf 84122371432581)) (node (lf 1368227) (lf 83565836828696) (lf 1368227) (lf 1368227)) (node (lf 8486466154191170060422) (lf 1008923976355463220) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974511) (lf 105014769680426) (lf 1974511) (lf 1974511))) (node (node (lf 11745222795) (lf 878300893853155356) (lf 101166076166200) (lf 11745222795)) (node (lf 92484965266054652776169490) (lf 85770228793372) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 62127843434513) (lf 123158994157644) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153058410315284664) (lf 134153237332036) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5838675991) (lf 1116991671687872547) (lf 93465468403754) (lf 5838675991)) (node (lf 135802102669463) (lf 810743593928343592) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003542139035) (lf 74773166587912) (lf 138003542139035) (lf 138003542139035)) (node (lf 3178761) (lf 8117233999950018412552) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3260747) (lf 801717705391882252) (lf 1335443)) (node (lf 8117288054694580748428) (lf 5756068777307456864272) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 103916332548252) (lf 963882476215304236) (lf 103916332548252) (lf 103916332548252)) (node (lf 1108016365720617126) (lf 108862657781830) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 80396297311661228071944203) (lf 3416479) (lf 9002839851673342902292) (lf 80396297311661228071944203)) (node (lf 100617059360903) (lf 1080947480969183256) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410416455883) (lf 981894682144096310) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846315699) (lf 122607492726834) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731940489) (lf 107212853706780) (lf 1098981674178215996) (lf 9731940489)) (node (lf 1482805) (lf 810733699129049116) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 136352864632952) (lf 14430134419) (lf 14430134419)) (node (lf 1130536563082215610) (lf 1004423676739420234) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 48929945346057) (lf 107214598537270) (lf 7748479288848530505784) (lf 48929945346057)) (node (lf 66524816023607) (lf 1116992771199516712) (lf 66524816023607) (lf 66524816023607)) (node (lf 1567303803656044572) (lf 122606553497612) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3424537) (lf 6789167505832317108232) (lf 3424537) (lf 3424537)))) (node (node (node (lf 738671712145571973) (lf 3342675) (lf 8117414146134136815628) (lf 738671712145571973)) (node (lf 1319063) (lf 109960826814480) (lf 1319063) (lf 1319063)) (node (lf 11806492703664705601568) (lf 819750793988456494) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846250155) (lf 122610311790684) (lf 16846250155) (lf 16846250155))) (node (node (lf 24740957888517) (lf 107212047908880) (lf 1098959680724140052) (lf 24740957888517)) (node (lf 58827026571307) (lf 1008908581313396760) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535388921869) (lf 109963646042170) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712114357) (lf 1099000916973879352) (lf 16712114357) (lf 16712114357))) (node (node (lf 12013756563) (lf 98966985670700) (lf 120957285662808) (lf 12013756563)) (node (lf 134702591025331) (lf 1080949679992602652) (lf 134702591025331) (lf 134702591025331)) (node (lf 48934106587207) (lf 8855419053356566134862) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105595) (lf 1099000918718709842) (lf 2105595) (lf 2105595))) (node (node (lf 101715094446217) (lf 117660831105088) (lf 909828286778523704) (lf 101715094446217)) (node (lf 136901614297241) (lf 136352864600104) (lf 136901614297241) (lf 136901614297241)) (node (lf 778319) (lf 105012756414476) (lf 778319) (lf 778319)) (node (lf 3457321) (lf 828737104132898824) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355901063) (lf 3244381) (lf 990868890010189836) (lf 13355901063)) (node (lf 2214830097) (lf 123158725263376) (lf 2214830097) (lf 2214830097)) (node (lf 56630687948871) (lf 963869282075672628) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175194343) (lf 1004411579695415334) (lf 16175194343) (lf 16175194343))) (node (node (lf 918813498284261508) (lf 107212584779800) (lf 93469494771754) (lf 918813498284261508)) (node (lf 11142328850567594819598) (lf 7896134288639582126104) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 61028331806795) (lf 1117004865827602496) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577650871) (lf 108858027065412) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339626131) (lf 918829992434565166) (lf 909818389160558630) (lf 99516339626131)) (node (lf 134702322458773) (lf 918820094212669468) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526426882073) (lf 14966620223) (lf 66526426882073) (lf 66526426882073)) (node (lf 8658067521) (lf 6789032397843495747592) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550627475) (lf 15034024131) (lf 7453376421863937851452) (lf 12550627475)) (node (lf 138001394393243) (lf 123156979630124) (lf 138001394393243) (lf 138001394393243)) (node (lf 1925349) (lf 1004400583371014164) (lf 1925349) (lf 1925349)) (node (lf 3359031) (lf 1098953083654438920) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 90169349439500) (lf 1106053)) (node (lf 121508719730843) (lf 1080981571400237142) (lf 5906235460) (lf 121508719730843)) (node (lf 68723570860061) (lf 15032909868) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876133) (lf 105014770303018) (lf 1876133) (lf 1876133))) (node (node (lf 684626317392527492) (lf 3277173) (lf 765693305882492948) (lf 684626317392527492)) (node (lf 125356406513826) (lf 109961363652632) (lf 125356406513826) (lf 125356406513826)) (node (lf 13490503816) (lf 1117015864970772532) (lf 13490503816) (lf 13490503816)) (node (lf 7852679251) (lf 1004403883919212594) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892968591) (lf 89620667170844) (lf 945857087824085048) (lf 13892968591)) (node (lf 102816619602099) (lf 837755296490553372) (lf 102816619602099) (lf 102816619602099)) (node (lf 12396716465226540220432) (lf 981897981886939214) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2056315) (lf 122608834707526) (lf 2056315) (lf 2056315))) (node (node (lf 10268893319) (lf 100066497396790) (lf 9002839868166017318962) (lf 10268893319)) (node (lf 7010591510958326464662) (lf 109962840096808) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407790235) (lf 74773166686216) (lf 138003407790235) (lf 138003407790235)) (node (lf 3326217) (lf 765702105733611528) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3490127) (lf 7453313345080875483148) (lf 872488965)) (node (lf 8117414157133615890572) (lf 702640709391581200) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 103916332548252) (lf 112158508154924) (lf 103916332548252) (lf 103916332548252)) (node (lf 13282196226605860044900) (lf 122609103831114) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13624254603) (lf 3539325) (lf 7748479269057321205780) (lf 13624254603)) (node (lf 819750800901554310) (lf 810731500105793560) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410282221707) (lf 1008918478931460150) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727597867123) (lf 122607895085112) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1204243) (lf 10939269160) (lf 11006574660) (lf 1204243)) (node (lf 33538661834773) (lf 9150395794262824747036) (lf 33538661834773) (lf 33538661834773)) (node (lf 8929206034056095482002) (lf 1008923977966075980) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 114852675792889672658288700) (lf 122609640030288) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 48932092846101) (lf 927843788759089210) (lf 9002857885863061717048) (lf 48932092846101)) (node (lf 35737953542185) (lf 102262903357480) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709890977949) (lf 860288693293219852) (lf 123709890977949) (lf 123709890977949)) (node (lf 3473693) (lf 765686708812726280) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617319431) (lf 3490135) (lf 76971183210508) (lf 2617319431)) (node (lf 1269911) (lf 1008905282241593360) (lf 1269911) (lf 1269911)) (node (lf 581699) (lf 1008919577906233390) (lf 581699) (lf 581699)) (node (lf 131957100675276) (lf 134153237725300) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 81000834017453136398098442) (lf 963877532305375248) (lf 801732004143317030) (lf 81000834017453136398098442)) (node (lf 837765199679471754) (lf 123155503382552) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132727140421) (lf 8043744288718243676218) (lf 51132727140421) (lf 51132727140421)) (node (lf 8121147507) (lf 1004411581171810364) (lf 8121147507) (lf 8121147507))) (node (node (lf 1220629) (lf 13086752812) (lf 134151425392744) (lf 1220629)) (node (lf 99517816152213) (lf 927851484870721564) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151174) (lf 123159127752782) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105535) (lf 14966128728) (lf 2105535) (lf 2105535))) (node (node (lf 828750302635278484) (lf 15033983040) (lf 1098979471933440056) (lf 828750302635278484)) (node (lf 1116994424628740248) (lf 123159127375912) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1827023) (lf 105012756545548) (lf 1827023) (lf 1827023)) (node (lf 3391789) (lf 846751502105542664) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13745036271623) (lf 3162467) (lf 801730903557947412) (lf 13745036271623)) (node (lf 4362346513) (lf 1008919575892967440) (lf 4362346513) (lf 4362346513)) (node (lf 118211393167559) (lf 1116991671687970868) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943791) (lf 1004423674323501094) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 963859940656201752) (lf 93469495066666) (lf 1171471)) (node (lf 11745419407) (lf 1008923974476415000) (lf 11745419407) (lf 11745419407)) (node (lf 100949364644900102929465358) (lf 123159127375936) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 70926621122649) (lf 122609103093828) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 99516339658901) (lf 123156980588590) (lf 6936804527508742930474) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 8043744272225569259548) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 189124053770264) (lf 1004379691844468744) (lf 189124053770264) (lf 189124053770264)) (node (lf 17249018097) (lf 630578720528236552) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698373275) (lf 927853686511222860) (lf 909830484191166524) (lf 14698373275)) (node (lf 138001260044443) (lf 123157382332460) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925351) (lf 122605479165972) (lf 1925351) (lf 1925351)) (node (lf 3359035) (lf 6789068428839538032652) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 6936723446222775697420) (lf 1597573)) (node (lf 103914654638221) (lf 123159933640794) (lf 990902974870585418) (lf 103914654638221)) (node (lf 35738221912093) (lf 112163608428588) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047274535) (lf 105015709827128) (lf 7047274535) (lf 7047274535))) (node (node (lf 900803498022609030) (lf 3408249) (lf 6936777493816350752788) (lf 900803498022609030)) (node (lf 1368103) (lf 1116976278524985368) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 837769590544482358) (lf 1663051) (lf 1663051)) (node (lf 7718199347) (lf 1004411580500721714) (lf 7718199347) (lf 7718199347))) (node (node (lf 44532435656717) (lf 927831143905607708) (lf 1098979475154960440) (lf 44532435656717)) (node (lf 133603213615283) (lf 927827290380140572) (lf 133603213615283) (lf 133603213615283)) (node (lf 63228026216531) (lf 117661166960726) (lf 63228026216531) (lf 63228026216531)) (node (lf 8389615675) (lf 122608834904134) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642899) (lf 918841538581725238) (lf 1098976173398458418) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 98960341893160) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029609626) (lf 122604674023432) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490065) (lf 90169080938504) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630618117) (lf 3260753) (lf 828739304229896204) (lf 4630618117)) (node (lf 221207) (lf 7526974222785304559632) (lf 221207) (lf 221207)) (node (lf 516151) (lf 1080983764853276716) (lf 516151) (lf 516151)) (node (lf 7181262891) (lf 115461540053074) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624369291) (lf 3506559) (lf 909808493555908628) (lf 13624369291)) (node (lf 31338833174537) (lf 9150395792063801491480) (lf 31338833174537) (lf 31338833174537)) (node (lf 8634058124478226456770) (lf 1117015865104990262) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13724918087124272316468) (lf 122607895183416) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5570207763) (lf 117658683621416) (lf 945864784405479494) (lf 5570207763)) (node (lf 64325524332597) (lf 900822190524940316) (lf 64325524332597) (lf 64325524332597)) (node (lf 16443482261) (lf 1117015866581385292) (lf 16443482261) (lf 16443482261)) (node (lf 1056879) (lf 6980100176) (lf 1056879) (lf 1056879))) (node (node (lf 84626873552489231146975240) (lf 123158390063162) (lf 945857082321043512) (lf 84626873552489231146975240)) (node (lf 66524279119913) (lf 131948912050216) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101305037) (lf 105012756250636) (lf 15101305037) (lf 15101305037)) (node (lf 3408159) (lf 801715505026449416) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4765048839) (lf 3277145) (lf 909804095912099852) (lf 4765048839)) (node (lf 1237135) (lf 900822189719633936) (lf 1237135) (lf 1237135)) (node (lf 1663171) (lf 7527091336166825705524) (lf 1663171) (lf 1663171)) (node (lf 15705342156) (lf 860285396503117862) (lf 15705342156) (lf 15705342156))) (node (node (lf 112709673787531) (lf 878287699444989976) (lf 91270471614502) (lf 112709673787531)) (node (lf 8633913991695749628042) (lf 963880281621315608) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12249052440094493458444) (lf 112163608428608) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16712130803) (lf 122608163618876) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182728842672787832836) (lf 15033720876) (lf 6936804525309719674918) (lf 10182728842672787832836)) (node (lf 103916265447573) (lf 1117002669220626460) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116164807) (lf 981902374833176662) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056383) (lf 1099000919389798492) (lf 2056383) (lf 2056383))) (node (node (lf 1269787) (lf 10939760704) (lf 1098979471933636664) (lf 1269787)) (node (lf 33539064487979) (lf 1117012562409111592) (lf 33539064487979) (lf 33539064487979)) (node (lf 1153045214564941984) (lf 1098955282677751820) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3408175) (lf 9002857859474782650376) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9739988966106397196292) (lf 3178857) (lf 909817294615035924) (lf 9739988966106397196292)) (node (lf 10805780625) (lf 1117015862554853392) (lf 10805780625) (lf 10805780625)) (node (lf 118210990497927) (lf 123158725558324) (lf 118210990497927) (lf 118210990497927)) (node (lf 1974385) (lf 1099000915765919782) (lf 1974385) (lf 1974385))) (node (node (lf 3154239499) (lf 123155503407128) (lf 97867541282866) (lf 3154239499)) (node (lf 1425552) (lf 9150666008041444212760) (lf 1425552) (lf 1425552)) (node (lf 131405532717199) (lf 136354475212864) (lf 131405532717199) (lf 131405532717199)) (node (lf 66527500640313) (lf 122609640030276) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12147957909) (lf 107214463828020) (lf 828755796904312874) (lf 12147957909)) (node (lf 31339772796967) (lf 1116978477817331740) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961242) (lf 122606553464840) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162371) (lf 738671711876186120) (lf 3162371) (lf 3162371))) (node (node (lf 51129237069837) (lf 123158994116684) (lf 103359999246396) (lf 51129237069837)) (node (lf 9224227824150619963546) (lf 100059853537324) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990891) (lf 1004413777510744084) (lf 1990891) (lf 1990891)) (node (lf 3506491) (lf 666609716570521612) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 828752500785348620) (lf 90117)) (node (lf 85837127663781805736280084) (lf 963883583041880142) (lf 1098981670956761148) (lf 85837127663781805736280084)) (node (lf 35738222026781) (lf 109963645501484) (lf 35738222026781) (lf 35738222026781)) (node (lf 1597603) (lf 105013293285396) (lf 1597603) (lf 1597603))) (node (node (lf 84122371432583) (lf 3285391) (lf 6936723450620822208532) (lf 84122371432583)) (node (lf 352291) (lf 900805697581842456) (lf 352291) (lf 352291)) (node (lf 8486466157489772093634) (lf 1008919578308886580) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1657386792662138960) (lf 122606955561002) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9731956871) (lf 89620666974236) (lf 97867541446706) (lf 9731956871)) (node (lf 1466419) (lf 918820090991149084) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 927853686846767180) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303956283577) (lf 12818645060) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6641530511650192507012) (lf 981891933230809140) (lf 909820590197129258) (lf 6641530511650192507012)) (node (lf 135802102669491) (lf 112155286667304) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439131) (lf 846751500964691976) (lf 121510733439131) (lf 121510733439131)) (node (lf 3318163) (lf 666607516205088776) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 3162443) (lf 6789203536828359393292) (lf 1204363)) (node (lf 121508719730837) (lf 15033720956) (lf 134148204068952) (lf 121508719730837)) (node (lf 68723570810909) (lf 131954818023468) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577781959) (lf 12819136580) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033271307) (lf 3219847) (lf 6936804515414115024916) (lf 5033271307)) (node (lf 88859811084653856798556166) (lf 109961363685400) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 1116992771199598646) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577880275) (lf 105015306551346) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956877) (lf 1080953531236483100) (lf 103365099585596) (lf 9731956877)) (node (lf 8929043885775664726162) (lf 1116978477548273692) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12470512453668770955282) (lf 131956429357168) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846250203) (lf 111057050468426) (lf 16846250203) (lf 16846250203))) (node (node (lf 1253401) (lf 1080971125167358006) (lf 7305757431078695960632) (lf 1253401)) (node (lf 66524279136309) (lf 837769590141796392) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605853) (lf 1004384090159480844) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293461) (lf 6936723444023752441864) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000375941) (lf 3227987) (lf 846753701128798220) (lf 10000375941)) (node (lf 516111) (lf 918813493921382416) (lf 516111) (lf 516111)) (node (lf 11806208975238779568160) (lf 131949717749804) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040943819) (lf 14966620248) (lf 16040943819) (lf 16040943819))) (node (node (lf 24740957921293) (lf 878300893047848976) (lf 9002920916466635718676) (lf 24740957921293)) (node (lf 1333122668064743432) (lf 1008906382290108440) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 1679437) (lf 1116994970222854202) (lf 1679437) (lf 1679437)) (node (lf 16443662517) (lf 105015709335608) (lf 16443662517) (lf 16443662517))) (node (node (lf 14161191059) (lf 10939760680) (lf 11006705744) (lf 14161191059)) (node (lf 103916265447603) (lf 109961632284700) (lf 103916265447603) (lf 103916265447603)) (node (lf 134155184259220) (lf 9150548944137946316878) (lf 134155184259220) (lf 134155184259220)) (node (lf 1007679) (lf 115455701016658) (lf 1007679) (lf 1007679))) (node (node (lf 101715094462601) (lf 112163272884288) (lf 909828285167910968) (lf 101715094462601)) (node (lf 66524279021593) (lf 119860189937704) (lf 66524279021593) (lf 66524279021593)) (node (lf 1826911) (lf 76972189941772) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 9002812823478508863496) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3473755) (lf 990868890010124300) (lf 11208351879)) (node (lf 8191210140627507527822) (lf 918844284810657808) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1459221259480481796) (lf 109963242897460) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584210991) (lf 1004406082137194534) (lf 7584210991) (lf 7584210991))) (node (node (lf 112710479093893) (lf 819744752580083736) (lf 801734203166572586) (lf 112710479093893)) (node (lf 1433647) (lf 109961364340760) (lf 1433647) (lf 1433647)) (node (lf 120960038027404) (lf 13422788672) (lf 120960038027404) (lf 120960038027404)) (node (lf 16577880247) (lf 1004423675799896124) (lf 16577880247) (lf 16577880247))) (node (node (lf 86321931657363) (lf 878301994572759086) (lf 8117414160427787976742) (lf 86321931657363)) (node (lf 103915996881045) (lf 1008918477186629660) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568553951382) (lf 123159933059162) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105473) (lf 738667313829609480) (lf 2105473) (lf 2105473))) (node (node (lf 10537361547) (lf 119860190535770) (lf 103359999148092) (lf 10537361547)) (node (lf 138001394393267) (lf 136347764326440) (lf 138001394393267) (lf 138001394393267)) (node (lf 942187) (lf 860278798225293332) (lf 942187) (lf 942187)) (node (lf 3309875) (lf 1098953083654373384) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 155655) (lf 3547567) (lf 909817294078165004) (lf 155655)) (node (lf 121506572230805) (lf 981902379597906006) (lf 111056580591684) (lf 121506572230805)) (node (lf 68723570860085) (lf 102262903357484) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047258181) (lf 1099000914557960212) (lf 7047258181) (lf 7047258181))) (node (node (lf 110510650499205) (lf 3539313) (lf 6936741465019331723284) (lf 110510650499205)) (node (lf 1400995) (lf 810731499300388888) (lf 1400995) (lf 1400995)) (node (lf 8486466157489704943750) (lf 1008926175378751540) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2105585) (lf 1004423674591936554) (lf 2105585) (lf 2105585))) (node (node (lf 13892706443) (lf 819744752848519196) (lf 891813892295540792) (lf 13892706443)) (node (lf 92487031301390908245950482) (lf 783712100156801052) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843418129) (lf 1117004871196672076) (lf 62127843418129) (lf 62127843418129)) (node (lf 136905708437688) (lf 134148203995204) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5838659591) (lf 1116991671687995444) (lf 828760192534904882) (lf 5838659591)) (node (lf 100617327796375) (lf 819750793317302312) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855819) (lf 122604673859592) (lf 138003407855819) (lf 138003407855819)) (node (lf 3211529) (lf 666607518621007880) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3293515) (lf 9002812825677532119052) (lf 1597587)) (node (lf 8117414157133615939732) (lf 684626312492679184) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685099188) (lf 123158993141804) (lf 12685099188) (lf 12685099188)) (node (lf 62129454243881) (lf 122608835395654) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9597722763) (lf 3441021) (lf 846758098370002964) (lf 9597722763)) (node (lf 127005875364007) (lf 1116976278525018136) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206509478091) (lf 123158725574710) (lf 129206509478091) (lf 129206509478091)) (node (lf 16309182643) (lf 1099000916571226162) (lf 16309182643) (lf 16309182643))) (node (node (lf 10805715085) (lf 10939105320) (lf 111061680865348) (lf 10805715085)) (node (lf 33538930286643) (lf 900818891990007836) (lf 33538930286643) (lf 33538930286643)) (node (lf 16309248211) (lf 8043708269816829296716) (lf 16309248211) (lf 16309248211)) (node (lf 68727329235005) (lf 111057654505546) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 18143619751945) (lf 102265520652346) (lf 846777890921480248) (lf 18143619751945)) (node (lf 31339772715033) (lf 102258876825640) (lf 31339772715033) (lf 31339772715033)) (node (lf 12839492372788972978204) (lf 860278797688422412) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3490073) (lf 6936741458422261956616) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1105927) (lf 3359063) (lf 846753702739410956) (lf 1105927)) (node (lf 1319055) (lf 123154966347792) (lf 1319055) (lf 1319055)) (node (lf 11806492703664705568800) (lf 1116988373153087534) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15772246187) (lf 12819136616) (lf 15772246187) (lf 15772246187))) (node (node (lf 42334217805837) (lf 109960826740752) (lf 81370840498196) (lf 42334217805837)) (node (lf 90068884532266470469812234) (lf 109961363849240) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132458688581) (lf 1008918479199895610) (lf 51132458688581) (lf 51132458688581)) (node (lf 16443547829) (lf 105015977476156) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161240211) (lf 107214463729708) (lf 11006705752) (lf 14161240211)) (node (lf 103915996995749) (lf 1116978477548437532) (lf 103915996995749) (lf 103915996995749)) (node (lf 65426915254355) (lf 9150566958536455831630) (lf 65426915254355) (lf 65426915254355)) (node (lf 2105591) (lf 120952655151192) (lf 2105591) (lf 2105591))) (node (node (lf 101715631349897) (lf 119857706909760) (lf 101160975990840) (lf 101715631349897)) (node (lf 136901614280857) (lf 13422788648) (lf 136901614280857) (lf 136901614280857)) (node (lf 1843423) (lf 76972190007308) (lf 1843423) (lf 1843423)) (node (lf 3162411) (lf 846751501300236296) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3277149) (lf 76972793987084) (lf 13356032135)) (node (lf 4362346525) (lf 1117002668415320080) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504854511682) (lf 981883680853590068) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175194319) (lf 1004413778718703654) (lf 16175194319) (lf 16175194319))) (node (node (lf 918820095555379338) (lf 109964250251288) (lf 909820594223661098) (lf 918820095555379338)) (node (lf 11745452199) (lf 8043708241229526974488) (lf 11745452199) (lf 11745452199)) (node (lf 44535523106831) (lf 112158508154944) (lf 44535523106831) (lf 44535523106831)) (node (lf 9150697582724241866934) (lf 122608834625604) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537312403) (lf 918841538044854318) (lf 91266445148198) (lf 10537312403)) (node (lf 6936804533563976614036) (lf 7896134290838605381660) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 189124053770326) (lf 12819136607) (lf 189124053770326) (lf 189124053770326)) (node (lf 8658034801) (lf 6936606350433440595976) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698111123) (lf 131954818703472) (lf 891816085681651772) (lf 14698111123)) (node (lf 102816351084699) (lf 837768490630152236) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 1004403881905946644) (lf 1990885) (lf 1990885)) (node (lf 3424567) (lf 738671712144621580) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 990882087370981388) (lf 1138821)) (node (lf 88521223348365) (lf 1117010368419266646) (lf 120952453726276) (lf 88521223348365)) (node (lf 35738221977645) (lf 131948912050220) (lf 35738221977645) (lf 35738221977645)) (node (lf 16443547813) (lf 122606956347434) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379382255801213173892) (lf 3309941) (lf 765693306419363860) (lf 7379382255801213173892)) (node (lf 125355399856260) (lf 918817891967893528) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490503816) (lf 123157382922292) (lf 13490503816) (lf 13490503816)) (node (lf 7852679219) (lf 1004406082942500914) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187857) (lf 107212853215260) (lf 101166076330040) (lf 1187857)) (node (lf 100617462112403) (lf 85766202294300) (lf 100617462112403) (lf 100617462112403)) (node (lf 1513271052884099088) (lf 123159128375374) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8389615731) (lf 1004418178912763974) (lf 8389615731) (lf 8389615731))) (node (node (lf 12282175639) (lf 107214598045750) (lf 7748479285549995622450) (lf 12282175639)) (node (lf 9076653869361651925158) (lf 123156979630120) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675210) (lf 1004418174752014344) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522827) (lf 828752500516913160) (lf 3522827) (lf 3522827)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 828739302619283468) (lf 1409359877)) (node (lf 270363) (lf 702640709660016656) (lf 270363) (lf 270363)) (node (lf 12685050012) (lf 123159127375916) (lf 12685050012) (lf 12685050012)) (node (lf 13282160193960349040680) (lf 12819136592) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11476787339) (lf 3359103) (lf 846758099712180244) (lf 11476787339)) (node (lf 1035927981531652258) (lf 900818891721572376) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129207314800843) (lf 1008919578443104310) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727597867109) (lf 1004411580903374904) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1543675923) (lf 13086752808) (lf 120957285662788) (lf 1543675923)) (node (lf 64325524299827) (lf 810733703155580956) (lf 64325524299827) (lf 64325524299827)) (node (lf 16443482323) (lf 963882478765523020) (lf 16443482323) (lf 16443482323)) (node (lf 14020102025499227422780) (lf 6376063056) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 31338296188937) (lf 963877535123947578) (lf 891813885987291192) (lf 31338296188937)) (node (lf 35737953542169) (lf 13422297128) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832853197) (lf 1004403881369075724) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 765686709349597192) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3178841) (lf 76971720081420) (lf 4764803079)) (node (lf 1269903) (lf 9150395787665754980368) (lf 1269903) (lf 1269903)) (node (lf 614467) (lf 6863008549512073887796) (lf 614467) (lf 614467)) (node (lf 16108044516) (lf 134151425392735) (lf 16108044516) (lf 16108044516))) (node (node (lf 81000834017453136196747268) (lf 123156242235408) (lf 828753601907589158) (lf 81000834017453136196747268)) (node (lf 1053944579064422562) (lf 1080947480969347096) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 44535388872717) (lf 1008923976758116410) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147479) (lf 909830485197799484) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944596496403) (lf 113262784528428) (lf 6789167522324991524902) (lf 15944596496403)) (node (lf 134702322573477) (lf 963880281889751068) (lf 134702322573477) (lf 134702322573477)) (node (lf 103366625961301253300994070) (lf 1008926177660452950) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2056439) (lf 134153237332056) (lf 2056439) (lf 2056439))) (node (node (lf 828746454143238280) (lf 131952334995520) (lf 101162049798200) (lf 828746454143238280)) (node (lf 136351858475160) (lf 1117005965339246632) (lf 136351858475160) (lf 136351858475160)) (node (lf 140752589668572) (lf 76972794044428) (lf 140752589668572) (lf 140752589668572)) (node (lf 3440941) (lf 846751502642413576) (lf 3440941) (lf 3440941)))) (node (node (node (lf 22541666164743) (lf 3260771) (lf 828752501322219540) (lf 22541666164743)) (node (lf 10805813401) (lf 8043744265628499492880) (lf 10805813401) (lf 10805813401)) (node (lf 127007486189767) (lf 98964368523316) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911055) (lf 105014501376038) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973575) (lf 963877532842246168) (lf 1098971778573565994) (lf 1140973575)) (node (lf 16040452263) (lf 1008926173499703320) (lf 16040452263) (lf 16040452263)) (node (lf 100949364644900102929432590) (lf 981902372551442496) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528306077785) (lf 6375997508) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537345173) (lf 123158389964846) (lf 7453313361573549899818) (lf 10537345173)) (node (lf 9002857884217955877012) (lf 1008923974744850460) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794139) (lf 1004384089891045384) (lf 1794139) (lf 1794139)) (node (lf 17249018081) (lf 8117197971152999383048) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043618171440365453450) (lf 963882483530252364) (lf 7748542341442337062972) (lf 8043618171440365453450)) (node (lf 7010609527555859234970) (lf 1116991671687872556) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990887) (lf 1004411578487455764) (lf 1990887) (lf 1990887)) (node (lf 3391803) (lf 6936642381429482881036) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 747674509326467084) (lf 1138823)) (node (lf 121506840682637) (lf 131956429316208) (lf 6980042832) (lf 121506840682637)) (node (lf 68723839311917) (lf 113263120072748) (lf 68723839311917) (lf 68723839311917)) (node (lf 7449927719) (lf 122607895871544) (lf 7449927719) (lf 7449927719))) (node (node (lf 900803498022609028) (lf 3424633) (lf 7453286327881157722132) (lf 900803498022609028)) (node (lf 30239724216359) (lf 83571205537816) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033081294923) (lf 9150422830154240180278) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577896691) (lf 909824987639660594) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035172900632860393480) (lf 963877533110681628) (lf 103365099421756) (lf 10035172900632860393480)) (node (lf 102816619585683) (lf 963856087935975452) (lf 102816619585683) (lf 102816619585683)) (node (lf 50033618214931) (lf 123159933681754) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255332443) (lf 1099000917913403462) (lf 8255332443) (lf 8255332443))) (node (node (lf 12282159239) (lf 963877534855512118) (lf 1098976173398556722) (lf 12282159239)) (node (lf 1515577) (lf 109963242799144) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 1004423672310235144) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522833) (lf 90169081004040) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630683653) (lf 3293521) (lf 9002839847275296391180) (lf 4630683653)) (node (lf 221199) (lf 9150287701274697891856) (lf 221199) (lf 221199)) (node (lf 516143) (lf 131956428636204) (lf 516143) (lf 516143)) (node (lf 1958123) (lf 115459727548498) (lf 1958123) (lf 1958123))) (node (node (lf 13624500363) (lf 3539327) (lf 81370840334356) (lf 13624500363)) (node (lf 57728185999399) (lf 819738699360550936) (lf 57728185999399) (lf 57728185999399)) (node (lf 8043708269824413548682) (lf 109963645550650) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13724936101522781798452) (lf 1004418177973239864) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5570453523) (lf 15033720872) (lf 108862657724486) (lf 5570453523)) (node (lf 64325255864341) (lf 1008908581581832220) (lf 64325255864341) (lf 64325255864341)) (node (lf 16376365266) (lf 123158993535052) (lf 16376365266) (lf 16376365266)) (node (lf 1056863) (lf 14966128720) (lf 1056863) (lf 1056863))) (node (node (lf 84628054252200188107210772) (lf 1116994973108994106) (lf 101160975892536) (lf 84628054252200188107210772)) (node (lf 66524279119897) (lf 136347495432232) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101304989) (lf 76972189843468) (lf 15101304989) (lf 15101304989)) (node (lf 3440927) (lf 801715505831755784) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3293529) (lf 7748542315054057996300) (lf 9597689991)) (node (lf 1564823) (lf 109960826978320) (lf 1564823) (lf 1564823)) (node (lf 1728707) (lf 9150404814656219037748) (lf 1728707) (lf 1728707)) (node (lf 16107995340) (lf 1004400584578973734) (lf 16107995340) (lf 16107995340))) (node (node (lf 112710479093899) (lf 89620398538776) (lf 91270471680038) (lf 112710479093899)) (node (lf 33538124898317) (lf 981894680130830360) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832738507) (lf 113263120072768) (lf 14832738507) (lf 14832738507)) (node (lf 16712130791) (lf 1004418178241675324) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182836931263069331474) (lf 15033983020) (lf 828753596270444582) (lf 10182836931263069331474)) (node (lf 134702859493557) (lf 109961632776220) (lf 134702859493557) (lf 134702859493557)) (node (lf 118211661586583) (lf 1080987070233444438) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023663) (lf 134153237332072) (lf 2023663) (lf 2023663))) (node (node (lf 3959660571) (lf 13087244352) (lf 891816085010546748) (lf 3959660571)) (node (lf 94905178124558541550665754) (lf 131956428636200) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140752589668512) (lf 1099000914021089292) (lf 140752589668512) (lf 140752589668512)) (node (lf 3440943) (lf 909801896486141960) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9740061023700435124228) (lf 3211625) (lf 90169886244884) (lf 9740061023700435124228)) (node (lf 15100813465) (lf 123154967003152) (lf 15100813465) (lf 15100813465)) (node (lf 127008023109831) (lf 109963243388980) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129856913489) (lf 1004400584847409194) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5301723147) (lf 123158389784600) (lf 891810593760657458) (lf 5301723147)) (node (lf 1966254) (lf 85764860084252) (lf 1966254) (lf 1966254)) (node (lf 1071978770998051014) (lf 15033401408) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 113643749955258445950943288) (lf 6376063044) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 99516339626117) (lf 109964250480692) (lf 7453331375972059414570) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 95660598984744) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 860278797419986952) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3187075) (lf 6124985639985762959368) (lf 3187075) (lf 3187075))) (node (node (lf 33537050976269) (lf 1080976073842098252) (lf 990895278289190972) (lf 33537050976269)) (node (lf 9224227823600260169882) (lf 918834384642424876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925315) (lf 105013293219860) (lf 1925315) (lf 1925315)) (node (lf 3522875) (lf 666609717644263436) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155653) (lf 3473729) (lf 846766899294863372) (lf 155653)) (node (lf 85837127663781805736280076) (lf 123159128072270) (lf 990895279094595644) (lf 85837127663781805736280076)) (node (lf 68723839311931) (lf 918836583665713196) (lf 68723839311931) (lf 68723839311931)) (node (lf 8929278100447367282850) (lf 122605479329812) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110510650499207) (lf 3457393) (lf 7305658332095684329492) (lf 110510650499207)) (node (lf 417827) (lf 7526974227183351070744) (lf 417827) (lf 417827)) (node (lf 7896134315035445444742) (lf 9150512901047276126260) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1657395039200723024) (lf 1004413778987139114) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 11745239183) (lf 89620667007004) (lf 1098976176620077106) (lf 11745239183)) (node (lf 32439284441139) (lf 123155771621404) (lf 32439284441139) (lf 32439284441139)) (node (lf 62127843434573) (lf 963882483865796684) (lf 62127843434573) (lf 62127843434573)) (node (lf 140754200477940) (lf 6980100164) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1237015) (lf 123157383241780) (lf 9002920928561263624234) (lf 1237015)) (node (lf 101717107859607) (lf 15032746024) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139083) (lf 1004406080123928584) (lf 138003542139083) (lf 138003542139083)) (node (lf 3326211) (lf 666607517010395144) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335435) (lf 3195211) (lf 6936777489418304241676) (lf 1335435)) (node (lf 121508719730829) (lf 15033983100) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570745373) (lf 136352864600108) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577781927) (lf 11006632004) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885804043) (lf 3375485) (lf 828743701202665492) (lf 2885804043)) (node (lf 88859811120682653817520134) (lf 918817891967926296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233316286277107722) (lf 918844287360794678) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577880243) (lf 122607492595762) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956873) (lf 1116999920441557020) (lf 990895283121127484) (lf 9731956873)) (node (lf 8929061900174174208146) (lf 85770228826140) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14698602707) (lf 136354475868280) (lf 14698602707) (lf 14698602707)) (node (lf 16846250171) (lf 122609103208522) (lf 16846250171) (lf 16846250171))) (node (node (lf 13745439023113) (lf 1116999922186387510) (lf 7453331383668640809016) (lf 13745439023113)) (node (lf 35737953558569) (lf 100059853537320) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718491165) (lf 105014367453196) (lf 68725718491165) (lf 68725718491165)) (node (lf 3326229) (lf 747672310840082440) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074117765) (lf 3277139) (lf 7748479264659274694668) (lf 11074117765)) (node (lf 86441664369572614215221262) (lf 123154966315024) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806492703664705601592) (lf 6862999539014284247086) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040943787) (lf 120959098191964) (lf 16040943787) (lf 16040943787))) (node (node (lf 42333143965709) (lf 878301992559493136) (lf 81369766690836) (lf 42333143965709)) (node (lf 1400875) (lf 9150404799263056248856) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 102262903406650) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712114405) (lf 122607895380024) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013723795) (lf 13087244328) (lf 134151425392720) (lf 12013723795)) (node (lf 101716973740197) (lf 918820090991345692) (lf 101716973740197) (lf 101716973740197)) (node (lf 16376365204) (lf 963883578277150798) (lf 16376365204) (lf 16376365204)) (node (lf 909407) (lf 122609640210514) (lf 909407) (lf 909407))) (node (node (lf 88520954912905) (lf 113260637044800) (lf 909828285704781880) (lf 88520954912905)) (node (lf 101717107974297) (lf 15034023976) (lf 101717107974297) (lf 101717107974297)) (node (lf 778331) (lf 122604942393356) (lf 778331) (lf 778331)) (node (lf 3326247) (lf 6936804508817045258248) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 76972793921548) (lf 13355835527)) (node (lf 1318945) (lf 963880281084444688) (lf 1318945) (lf 1318945)) (node (lf 11953940561512599404548) (lf 918833285130879028) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449731119) (lf 105014501081126) (lf 7449731119) (lf 7449731119))) (node (node (lf 702640716170477700) (lf 878301993096364056) (lf 828755800930844714) (lf 702640716170477700)) (node (lf 11142112669538808283150) (lf 1008918476918194200) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1695823) (lf 981896874993221696) (lf 1695823) (lf 1695823)) (node (lf 16577781975) (lf 122608163815484) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516071190675) (lf 95668450885678) (lf 846767996390572070) (lf 99516071190675)) (node (lf 134702859460773) (lf 8855355975473992138780) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108007568553853078) (lf 136354475245688) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8658067577) (lf 6124949611188743929864) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550643867) (lf 119860190797914) (lf 990895278289092668) (lf 12550643867)) (node (lf 103916399583387) (lf 109962840096812) (lf 103916399583387) (lf 103916399583387)) (node (lf 106994141370981130044981282) (lf 1004393986301149204) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326259) (lf 9002956938666584981512) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 155659) (lf 3178821) (lf 90169349373964) (lf 155659)) (node (lf 103914386186381) (lf 123159664943190) (lf 990902974870536260) (lf 103914386186381)) (node (lf 33539064438813) (lf 13422297132) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852564549) (lf 105014501867558) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187370117) (lf 3178869) (lf 765693305077186580) (lf 110511187370117)) (node (lf 1466531) (lf 819738698689347608) (lf 1466531) (lf 1466531)) (node (lf 1646790) (lf 9150566944242804670516) (lf 1646790) (lf 1646790)) (node (lf 1990771) (lf 122606955855914) (lf 1990771) (lf 1990771))) (node (node (lf 11745222791) (lf 878301993364799516) (lf 909828290805055544) (lf 11745222791)) (node (lf 92487031319405306755432466) (lf 810733698323677212) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1513271052884099148) (lf 112163608821836) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 140754200477880) (lf 134155384815684) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5838921751) (lf 107214464319540) (lf 828760193877082162) (lf 5838921751)) (node (lf 135801968418983) (lf 837765192095219752) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410684874907) (lf 1004411577682149384) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260681) (lf 9002677715489687502856) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 6936804511016068513804) (lf 7158066364012550996100)) (node (lf 8117414157133615939724) (lf 900803498021683216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 103916332548252) (lf 1080976068271767596) (lf 103916332548252) (lf 103916332548252)) (node (lf 66527500738601) (lf 111063493541962) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403029131) (lf 3473789) (lf 7305757411287486660628) (lf 10403029131)) (node (lf 127005338427527) (lf 783709902341521432) (lf 127005338427527) (lf 127005338427527)) (node (lf 113813212455051) (lf 1117002670965456950) (lf 113813212455051) (lf 113813212455051)) (node (lf 9224480056519836713138) (lf 1004406083345154104) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10805715081) (lf 100066497314856) (lf 11006509124) (lf 10805715081)) (node (lf 31339638579221) (lf 7527082315773431414812) (lf 31339638579221) (lf 31339638579221)) (node (lf 14698569875) (lf 1008919579919499340) (lf 14698569875) (lf 14698569875)) (node (lf 14020102025499227619420) (lf 122609103339594) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 31337759285257) (lf 107214866481210) (lf 8117414170323392626744) (lf 31337759285257)) (node (lf 66524279136297) (lf 109963645501480) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101305051) (lf 1004393985764278284) (lf 15101305051) (lf 15101305051)) (node (lf 3375389) (lf 765686708007419912) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3408215) (lf 9002857861673805905932) (lf 1006706695)) (node (lf 1564833) (lf 1080943082922672144) (lf 1564833) (lf 1564833)) (node (lf 1597507) (lf 918844286823923758) (lf 1597507) (lf 1597507)) (node (lf 16175161549) (lf 11006705759) (lf 16175161549) (lf 16175161549))) (node (node (lf 81000833945388945089052676) (lf 109964250185744) (lf 1098959680724336660) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 918817891968090136) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 918836586887086138) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117027414004498612) (lf 103360468910140) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14161436819) (lf 102265520603180) (lf 134151425392728) (lf 14161436819)) (node (lf 103915996995733) (lf 85770228989980) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106587159) (lf 981897976786665550) (lf 48934106587159) (lf 48934106587159)) (node (lf 2105583) (lf 122610311200856) (lf 2105583) (lf 2105583))) (node (node (lf 6789122479188201341064) (lf 119859854393408) (lf 990893079265935416) (lf 6789122479188201341064)) (node (lf 101717040857240) (lf 123158993141800) (lf 101717040857240) (lf 101717040857240)) (node (lf 1827035) (lf 122604942458892) (lf 1827035) (lf 1827035)) (node (lf 3244331) (lf 7305757404690416893960) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 747687708029403156) (lf 7305658333200028598407)) (node (lf 2214797329) (lf 109960827469840) (lf 2214797329) (lf 2214797329)) (node (lf 12027736546106338197510) (lf 123157382430772) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194287) (lf 1004418176765280294) (lf 16175194287) (lf 16175194287))) (node (node (lf 918820095354028164) (lf 918823944382414872) (lf 93469494870058) (lf 918820095354028164)) (node (lf 11745452175) (lf 1008919576429838360) (lf 11745452175) (lf 11745452175)) (node (lf 61028197556295) (lf 963883575726948416) (lf 61028197556295) (lf 61028197556295)) (node (lf 2039929) (lf 111063492804676) (lf 2039929) (lf 2039929))) (node (node (lf 12147925139) (lf 963877534318641198) (lf 7453286339975785627690) (lf 12147925139)) (node (lf 9002857885867424759972) (lf 8043708243428550230044) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 189121973370904) (lf 105015977697340) (lf 189121973370904) (lf 189121973370904)) (node (lf 8658034753) (lf 630578719186059272) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550627467) (lf 136352865214584) (lf 891816086218522684) (lf 12550627467)) (node (lf 138001260109995) (lf 98960341893164) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876163) (lf 1004406080929234964) (lf 1876163) (lf 1876163)) (node (lf 3473719) (lf 6272559594774731063308) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 90169349570572) (lf 1204357)) (node (lf 103914654638229) (lf 117660831416406) (lf 6980042820) (lf 103914654638229)) (node (lf 35738221977629) (lf 136347495432236) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892455) (lf 105015307173938) (lf 1892455) (lf 1892455))) (node (node (lf 900799099506311300) (lf 3252619) (lf 765693307493105684) (lf 900799099506311300)) (node (lf 1026919682161262724) (lf 123155503185944) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13490503816) (lf 9150666023434607001652) (lf 13490503816) (lf 13490503816)) (node (lf 7986896947) (lf 105015306387506) (lf 7986896947) (lf 7986896947))) (node (node (lf 44531361898509) (lf 109964250284060) (lf 990893084097871928) (lf 44531361898509)) (node (lf 133602945179827) (lf 109961632120860) (lf 133602945179827) (lf 133602945179827)) (node (lf 1513271052884082704) (lf 981902379933450326) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 8389615723) (lf 122608834773062) (lf 8389615723) (lf 8389615723))) (node (node (lf 14429659287) (lf 109963377926198) (lf 846774593460338738) (lf 14429659287)) (node (lf 9076653869361651925142) (lf 819754091852234792) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191345281055680184474) (lf 105012487979016) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3326221) (lf 846766899026427912) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630585349) (lf 3211601) (lf 828739303156154380) (lf 4630585349)) (node (lf 270351) (lf 702640711002193936) (lf 270351) (lf 270351)) (node (lf 532543) (lf 123159664312364) (lf 532543) (lf 532543)) (node (lf 13282196222757368004648) (lf 11006632016) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13624270987) (lf 3383707) (lf 846758100785922068) (lf 13624270987)) (node (lf 1035923583015338118) (lf 7527082313574408159256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416439435) (lf 8043744286519220420662) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727597867061) (lf 1004413779926663224) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1812111379) (lf 13423108136) (lf 11006705732) (lf 1812111379)) (node (lf 64324987412501) (lf 6863008536317934354460) (lf 64324987412501) (lf 64324987412501)) (node (lf 14832787605) (lf 1008926176989364300) (lf 14832787605) (lf 14832787605)) (node (lf 14020088513050675216444) (lf 14965997648) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 48930482233353) (lf 981886984287633466) (lf 909828284765208632) (lf 48930482233353)) (node (lf 66524816023605) (lf 112155286831144) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832853149) (lf 860290892316508172) (lf 14832853149) (lf 14832853149)) (node (lf 3522845) (lf 9002776794681489833992) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617368583) (lf 3211609) (lf 990868890010025996) (lf 2617368583)) (node (lf 1564827) (lf 900819990696345616) (lf 1564827) (lf 1564827)) (node (lf 680003) (lf 819754092523339828) (lf 680003) (lf 680003)) (node (lf 131957100675276) (lf 134155385208948) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 81000834017453136398098436) (lf 123158389719056) (lf 846768000417103910) (lf 81000834017453136398098436)) (node (lf 1053937981793255562) (lf 1116976278525181976) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132727140365) (lf 123157785575482) (lf 51132727140365) (lf 51132727140365)) (node (lf 8121147447) (lf 1004413780195098684) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004497941) (lf 117660831105068) (lf 7453250308979743342630) (lf 29139004497941)) (node (lf 134702322573461) (lf 981894680399265820) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215052822) (lf 8855419057754612645974) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056431) (lf 134155384815704) (lf 2056431) (lf 2056431))) (node (node (lf 828750302635278472) (lf 131954482479168) (lf 1098979471933505592) (lf 828750302635278472)) (node (lf 136351858458776) (lf 123159664312360) (lf 136351858458776) (lf 136351858458776)) (node (lf 123709958095008) (lf 122604942589964) (lf 123709958095008) (lf 123709958095008)) (node (lf 3457325) (lf 8117414143935113560072) (lf 3457325) (lf 3457325)))) (node (node (node (lf 22541666230281) (lf 3309923) (lf 846766899831734292) (lf 22541666230281)) (node (lf 10805813393) (lf 1008923973939544080) (lf 10805813393) (lf 10805813393)) (node (lf 113812943986823) (lf 927851486481334324) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040911023) (lf 122606687420454) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154255887) (lf 123155503144984) (lf 828760198977355826) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 1117015863091724312) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532717255) (lf 123159664312384) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528306077753) (lf 14965932100) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 99516071190661) (lf 95668451377198) (lf 828755795293700138) (lf 99516071190661)) (node (lf 9002857885867424645268) (lf 1117015863360159772) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 51133398278219) (lf 105014367420424) (lf 51133398278219) (lf 51133398278219)) (node (lf 17248952545) (lf 630578721601978376) (lf 17248952545) (lf 17248952545))) (node (node (lf 1286173) (lf 981896882039767116) (lf 909830484728037436) (lf 1286173)) (node (lf 9224227824150620029098) (lf 98964368425004) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892547) (lf 909832138022010900) (lf 1892547) (lf 1892547)) (node (lf 3440955) (lf 666609715228344332) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 747674509863337996) (lf 1204359)) (node (lf 121508719763613) (lf 136354475565176) (lf 134148203937872) (lf 121508719763613)) (node (lf 68723839311901) (lf 117661166649388) (lf 68723839311901) (lf 68723839311901)) (node (lf 6912794663) (lf 103365099380796) (lf 6912794663) (lf 6912794663))) (node (node (lf 1138699) (lf 3449251) (lf 801722102901522452) (lf 1138699)) (node (lf 56628003282983) (lf 810731499300421656) (lf 56628003282983) (lf 56628003282983)) (node (lf 58829979639883) (lf 109963377115190) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846332147) (lf 1004413779524010034) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035389081661512728588) (lf 981874339434151964) (lf 891816091318796348) (lf 10035389081661512728588)) (node (lf 133603213631667) (lf 981870486713892892) (lf 133603213631667) (lf 133603213631667)) (node (lf 12470512453668972421186) (lf 1080983770759037018) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8255135803) (lf 111063492853834) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642887) (lf 981884785264377910) (lf 97863514914866) (lf 14429642887)) (node (lf 35737953558581) (lf 123157382332456) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810525) (lf 122604674154504) (lf 1810525) (lf 1810525)) (node (lf 3178773) (lf 990882087102545928) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9463472261) (lf 3342673) (lf 846753700323491852) (lf 9463472261)) (node (lf 778267) (lf 702640715028725776) (lf 778267) (lf 778267)) (node (lf 1564859) (lf 136354475212844) (lf 1564859) (lf 1564859)) (node (lf 2056427) (lf 122609640702034) (lf 2056427) (lf 2056427))) (node (node (lf 7453250302387237781643) (lf 734172510832263184) (lf 1098959680724041748) (lf 7453250302387237781643)) (node (lf 57727112241161) (lf 900819991233216536) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634004080183119200394) (lf 918836583665762362) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13724936103172250566708) (lf 101160975851576) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10134659219) (lf 15033983016) (lf 111061680914506) (lf 10134659219)) (node (lf 64325524299797) (lf 8855274910680699322396) (lf 64325524299797) (lf 64325524299797)) (node (lf 14765670548) (lf 8043744299713359953998) (lf 14765670548) (lf 14765670548)) (node (lf 1007735) (lf 134148203995216) (lf 1007735) (lf 1007735))) (node (node (lf 84628054252200188107210760) (lf 102265521143866) (lf 990893079265837112) (lf 84628054252200188107210760)) (node (lf 35737953443865) (lf 8322023464) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709890863261) (lf 122604942295052) (lf 123709890863261) (lf 123709890863261)) (node (lf 3490079) (lf 7748434226463977652232) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 909804096448970764) (lf 10134560903)) (node (lf 1826967) (lf 918813493921579024) (lf 1826967) (lf 1826967)) (node (lf 1459221259950268482) (lf 837768491032854580) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 1957999) (lf 860288695038050342) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720901) (lf 107212584583192) (lf 990883188493221926) (lf 86321394720901)) (node (lf 164930771066922) (lf 123158725328920) (lf 164930771066922) (lf 164930771066922)) (node (lf 121509793849485) (lf 119860189937728) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712130775) (lf 105015977639996) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182836929063844724740) (lf 10939760684) (lf 828753596807315494) (lf 10182836929063844724740)) (node (lf 101716973625493) (lf 7600977378459460927516) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 1117015867252473942) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023647) (lf 134148204068959) (lf 2023647) (lf 2023647))) (node (node (lf 6107144219) (lf 112163609403468) (lf 909830483788464188) (lf 6107144219)) (node (lf 94905178124558541550600218) (lf 136354475212840) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843877) (lf 105014367518740) (lf 843877) (lf 843877)) (node (lf 3457327) (lf 74772159954952) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9740061028098481635332) (lf 3260777) (lf 90169886310420) (lf 9740061028098481635332)) (node (lf 15100813457) (lf 1116971880747565072) (lf 15100813457) (lf 15100813457)) (node (lf 118211393151111) (lf 1008918478797242420) (lf 118211393151111) (lf 118211393151111)) (node (lf 70926084153425) (lf 1004406082405629994) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 5301723143) (lf 1116999920173121560) (lf 909824992270172210) (lf 5301723143)) (node (lf 16107552912) (lf 837755296490520604) (lf 16107552912) (lf 16107552912)) (node (lf 999912930287337614) (lf 1117024657037197376) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 113643749955258445950812216) (lf 14965997636) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10537312389) (lf 918841538447507508) (lf 909820588183814186) (lf 10537312389)) (node (lf 93696104730989123407757334) (lf 100059182366760) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825607806998102042) (lf 1004393985495842824) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3219847) (lf 6272559592575707807752) (lf 3219847) (lf 3219847))) (node (node (lf 51129237020685) (lf 1117004870861127756) (lf 103361072988220) (lf 51129237020685)) (node (lf 1548349) (lf 123157516566572) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 81370236452884) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 9002677717688710758412) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3506497) (lf 90169349275660) (lf 286725)) (node (lf 86322065875085) (lf 123159128334414) (lf 1098981670956892220) (lf 86322065875085)) (node (lf 33539064504365) (lf 1080966172666970156) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876069) (lf 1004423673115541524) (lf 1876069) (lf 1876069))) (node (node (lf 110511187370119) (lf 3482023) (lf 9002758786880050085908) (lf 110511187370119)) (node (lf 1351843) (lf 1008892088638734360) (lf 1351843) (lf 1351843)) (node (lf 8486430125394151096454) (lf 8043744285419708792884) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1657395039200673872) (lf 1004418177033715754) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 13892722831) (lf 783715955829489692) (lf 846777896021753912) (lf 13892722831)) (node (lf 30240126951443) (lf 1116978477548240924) (lf 30240126951443) (lf 30240126951443)) (node (lf 44535523155985) (lf 981896882375311436) (lf 44535523155985) (lf 44535523155985)) (node (lf 1153058410315284664) (lf 14966128708) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3691192343) (lf 123158390014004) (lf 93465468338218) (lf 3691192343)) (node (lf 135802102669479) (lf 136347495268392) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733373595) (lf 105012487815176) (lf 121510733373595) (lf 121510733373595)) (node (lf 3350935) (lf 666607517547266056) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3244363) (lf 801717704855011340) (lf 1597579)) (node (lf 6936696433977169445004) (lf 136352529088632) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 103916399665309) (lf 13422788652) (lf 103916399665309) (lf 103916399665309)) (node (lf 15503777959) (lf 14966620228) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033517067) (lf 3391869) (lf 8117396136133673811988) (lf 5033517067)) (node (lf 88859811120685952352403462) (lf 123155503218712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 963880283634581558) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846315731) (lf 1004423675128807474) (lf 16846315731) (lf 16846315731))) (node (node (lf 88520417976457) (lf 89620667662364) (lf 103365099716668) (lf 88520417976457)) (node (lf 8929061901273685835922) (lf 6862999529118679597084) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16309215443) (lf 15034024060) (lf 16309215443) (lf 16309215443)) (node (lf 16846119099) (lf 990902975072010314) (lf 16846119099) (lf 16846119099))) (node (node (lf 48929945346069) (lf 100066497888310) (lf 846777890384609336) (lf 48929945346069)) (node (lf 35737953558553) (lf 109963377033256) (lf 35737953558553) (lf 35737953558553)) (node (lf 1567320846287716428) (lf 90169349496844) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 3375385) (lf 6567806576947399835656) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074183301) (lf 3293523) (lf 846753701665669132) (lf 11074183301)) (node (lf 1319067) (lf 1116971880478474256) (lf 1319067) (lf 1319067)) (node (lf 96718788228421268288241696) (lf 9150395804158429397038) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846250187) (lf 120957285687388) (lf 16846250187) (lf 16846250187))) (node (node (lf 42334217707533) (lf 89619861864464) (lf 990873288056635412) (lf 42334217707533)) (node (lf 32438747504683) (lf 900822190256504856) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132727140427) (lf 123158725607482) (lf 51132727140427) (lf 51132727140427)) (node (lf 136905641205941) (lf 1098983324787834936) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14161207443) (lf 95668450738220) (lf 115459727491154) (lf 14161207443)) (node (lf 101716973740181) (lf 123155771818012) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 1008926177123582030) (lf 1761367) (lf 1761367)) (node (lf 115457138689183988937637950) (lf 1098993770618060882) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 101715631349909) (lf 113262784528448) (lf 8117477220718175928376) (lf 101715631349909)) (node (lf 136901614297269) (lf 131954818023464) (lf 136901614297269) (lf 136901614297269)) (node (lf 778327) (lf 1004418175020449804) (lf 778327) (lf 778327)) (node (lf 3424553) (lf 828737103596027912) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208417415) (lf 3539291) (lf 1098955282677628940) (lf 11208417415)) (node (lf 2214830105) (lf 981894679593959440) (lf 2214830105) (lf 2214830105)) (node (lf 1630279) (lf 927840484519837748) (lf 1630279) (lf 1630279)) (node (lf 16175194347) (lf 122606687125542) (lf 16175194347) (lf 16175194347))) (node (node (lf 7526974222789667537028) (lf 837759151089598488) (lf 846770199440359466) (lf 7526974222789667537028)) (node (lf 11142328850567594852366) (lf 9150503878454858579992) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535523139655) (lf 123158993141824) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577781943) (lf 1099000917242314812) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268876947) (lf 107214061174830) (lf 9002857875967457067046) (lf 10268876947)) (node (lf 134702859460757) (lf 9150503880653881835548) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798001593970114710) (lf 122605479125012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658067569) (lf 6567671468958578475016) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698127515) (lf 15034024099) (lf 103361072889916) (lf 14698127515)) (node (lf 138001394393259) (lf 918829986595848236) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892581) (lf 1004396185324437524) (lf 1892581) (lf 1892581)) (node (lf 3424565) (lf 74773770731528) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 945846091097194508) (lf 77978150488493595035746308)) (node (lf 121506572230797) (lf 123159665205334) (lf 111057654333508) (lf 121506572230797)) (node (lf 68723570860077) (lf 112155286831148) (lf 68723570860077) (lf 68723570860077)) (node (lf 2007269) (lf 122606687911974) (lf 2007269) (lf 2007269))) (node (node (lf 110511187435657) (lf 3195253) (lf 7453250299084138692628) (lf 110511187435657)) (node (lf 98967120789636) (lf 83567179005976) (lf 98967120789636) (lf 98967120789636)) (node (lf 13490503816) (lf 1080987067951743028) (lf 13490503816) (lf 13490503816)) (node (lf 8255348851) (lf 1099000916034355242) (lf 8255348851) (lf 8255348851))) (node (node (lf 13892706439) (lf 837759151358033948) (lf 101166076264504) (lf 13892706439)) (node (lf 92487031319406406267060242) (lf 819740897712635932) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1513254010252525584) (lf 963883583377424462) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 140754200461496) (lf 1004413780866187334) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10268893331) (lf 837769597188259894) (lf 828760194950823986) (lf 10268893331)) (node (lf 135801968418967) (lf 95661806960680) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003407855771) (lf 1004413776705437704) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293449) (lf 747687707224096776) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3457359) (lf 828739301813977100) (lf 1089541)) (node (lf 8117414155484147122316) (lf 1008889889078575120) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685099164) (lf 1117004865827602476) (lf 12685099164) (lf 12685099164)) (node (lf 66528037642281) (lf 111061681037386) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476770955) (lf 3506557) (lf 846758099175309332) (lf 11476770955)) (node (lf 127005875298439) (lf 6715425574329711493144) (lf 127005875298439) (lf 127005875298439)) (node (lf 129207314784459) (lf 109963377606710) (lf 129207314784459) (lf 129207314784459)) (node (lf 2007157) (lf 105015709040696) (lf 2007157) (lf 2007157))) (node (node (lf 720655664502898824) (lf 107214597963816) (lf 115459727441988) (lf 720655664502898824)) (node (lf 64325255864371) (lf 1008905283046899740) (lf 64325255864371) (lf 64325255864371)) (node (lf 133605092909203) (lf 8043744298613848326220) (lf 133605092909203) (lf 133605092909203)) (node (lf 14020102025499227619388) (lf 1099000918181838922) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 48929945329673) (lf 109964250529850) (lf 846777891995222072) (lf 48929945329673)) (node (lf 66524279136281) (lf 963872580610506792) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709890977997) (lf 1004400582834143244) (lf 123709890977997) (lf 123709890977997)) (node (lf 3391773) (lf 7453250292487068925960) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543577607) (lf 3424599) (lf 909804095509397516) (lf 1543577607)) (node (lf 1826977) (lf 9150368766067990708240) (lf 1826977) (lf 1826977)) (node (lf 565315) (lf 109962840735790) (lf 565315) (lf 565315)) (node (lf 16175112397) (lf 14966620264) (lf 16175112397) (lf 16175112397))) (node (node (lf 81000834017446539126980612) (lf 918841536031588368) (lf 765703207124287526) (lf 81000834017446539126980612)) (node (lf 102816082649227) (lf 981868287690801176) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132458688525) (lf 1008919578711539770) (lf 51132458688525) (lf 51132458688525)) (node (lf 2023543) (lf 122608163520572) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 10939269164) (lf 120957285761116) (lf 7748434236364146507923)) (node (lf 134702859460787) (lf 918844285615964188) (lf 134702859460787) (lf 134702859460787)) (node (lf 48934106488855) (lf 1117015866715603022) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105567) (lf 12818645080) (lf 2105567) (lf 2105567))) (node (node (lf 720660063086346376) (lf 15033720896) (lf 101162049732664) (lf 720660063086346376)) (node (lf 136351858475188) (lf 1117004865827602472) (lf 136351858475188) (lf 136351858475188)) (node (lf 1827031) (lf 1004423672578670604) (lf 1827031) (lf 1827031)) (node (lf 3309867) (lf 7453331357280361742344) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3514795) (lf 765702106538917908) (lf 1122313)) (node (lf 4362346521) (lf 8043708236831480463376) (lf 4362346521) (lf 4362346521)) (node (lf 12027736550504384708614) (lf 1080962874132135988) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943823) (lf 122606687289382) (lf 16040943823) (lf 16040943823))) (node (node (lf 918820095555379332) (lf 918841536568459288) (lf 93469494935594) (lf 918820095555379332)) (node (lf 16040452267) (lf 8043744270026546003992) (lf 16040452267) (lf 16040452267)) (node (lf 43435743043599) (lf 981897974504865856) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528440393817) (lf 111057050353732) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 86321931657349) (lf 981880387217866798) (lf 9002812842170206535722) (lf 86321931657349)) (node (lf 9002857885867424759956) (lf 1008919576698273820) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1549304248486510616) (lf 14966128703) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 8657969217) (lf 630578719991365640) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698111115) (lf 13423370364) (lf 9002902924058358759484) (lf 14698111115)) (node (lf 138001260109979) (lf 109963242799148) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876131) (lf 105013293121556) (lf 1876131) (lf 1876131)) (node (lf 3506487) (lf 6567707499954620760076) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 6789149493632830849036) (lf 1335429)) (node (lf 121506840682645) (lf 123159933378650) (lf 111056580640842) (lf 121506840682645)) (node (lf 68723839311925) (lf 8322023468) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047274567) (lf 122607493218354) (lf 7047274567) (lf 7047274567))) (node (node (lf 900803497552822404) (lf 3375481) (lf 9002776801278559600660) (lf 900803497552822404)) (node (lf 1026919682161262724) (lf 1080947480969150488) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1646728) (lf 1116991671956865076) (lf 1646728) (lf 1646728)) (node (lf 8255332403) (lf 122607492431922) (lf 8255332403) (lf 8255332403))) (node (node (lf 44531361882121) (lf 918841536836894748) (lf 101166076461112) (lf 44531361882121)) (node (lf 102816485367955) (lf 918820090991181852) (lf 102816485367955) (lf 102816485367955)) (node (lf 1728595) (lf 123159665246294) (lf 1728595) (lf 1728595)) (node (lf 8389615707) (lf 1004423676470984774) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159251) (lf 109964250497078) (lf 9002857882564526833714) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 837768490630152232) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675162) (lf 74773166751752) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3457297) (lf 90169080840200) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409392645) (lf 3244369) (lf 8117396131735627300876) (lf 1409392645)) (node (lf 778273) (lf 900805697044971536) (lf 778273) (lf 778273)) (node (lf 516155) (lf 1080981565829988396) (lf 516155) (lf 516155)) (node (lf 1925227) (lf 14966620240) (lf 1925227) (lf 1925227))) (node (node (lf 11476885643) (lf 3408255) (lf 9002857866071852417044) (lf 11476885643)) (node (lf 1035927981061849222) (lf 1008905282778464280) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206509461643) (lf 1008923976489680950) (lf 129206509461643) (lf 129206509461643)) (node (lf 13724936103172250681444) (lf 101161445752888) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3422724115) (lf 13423370280) (lf 134151425392708) (lf 3422724115)) (node (lf 33538930286613) (lf 837755296893321244) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443400341) (lf 981896877275037772) (lf 16443400341) (lf 16443400341)) (node (lf 14020102025498824769596) (lf 122610311200848) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 48932092846089) (lf 123157785894970) (lf 101160439021624) (lf 48932092846089)) (node (lf 31339638497305) (lf 15032909864) (lf 31339638497305) (lf 31339638497305)) (node (lf 121510733389981) (lf 1004406080392364044) (lf 121510733389981) (lf 121510733389981)) (node (lf 3359007) (lf 6936777487219280986120) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764852231) (lf 3227993) (lf 7453376395475658784780) (lf 4764852231)) (node (lf 1826971) (lf 9150404794865009737744) (lf 1826971) (lf 1826971)) (node (lf 1630403) (lf 900819993112264756) (lf 1630403) (lf 1630403)) (node (lf 16108044492) (lf 860280998456541222) (lf 16108044492) (lf 16108044492))) (node (node (lf 86321394720907) (lf 107212048400400) (lf 91270471516198) (lf 86321394720907)) (node (lf 1053944578863022218) (lf 918844285347528728) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132458639373) (lf 1116994970491748410) (lf 51132458639373) (lf 51132458639373)) (node (lf 7986667575) (lf 103360469008444) (lf 7986667575) (lf 7986667575))) (node (node (lf 83417800140907063963435012) (lf 119857706909740) (lf 6936777503711955402790) (lf 83417800140907063963435012)) (node (lf 103916265447589) (lf 123158725361692) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038389123694614) (lf 9150566962934502342742) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056415) (lf 122610311299164) (lf 2056415) (lf 2056415))) (node (node (lf 828750302635262088) (lf 136352529055808) (lf 990893080071340088) (lf 828750302635262088)) (node (lf 1531963) (lf 1117010363385823272) (lf 1531963) (lf 1531963)) (node (lf 1153045214564941984) (lf 1098983321835044876) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359023) (lf 846751503716155400) (lf 3359023) (lf 3359023)))) (node (node (node (lf 79790579942186610048679940) (lf 3342691) (lf 90169886146580) (lf 79790579942186610048679940)) (node (lf 15100813469) (lf 9150566924451595370512) (lf 15100813469) (lf 15100813469)) (node (lf 127008023060679) (lf 963880283500363828) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040714415) (lf 1098983323579875366) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301739535) (lf 123156242300952) (lf 846774597486870578) (lf 5301739535)) (node (lf 16174669969) (lf 123155503874072) (lf 16174669969) (lf 16174669969)) (node (lf 113813078204559) (lf 131956428636224) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528305946681) (lf 115461539381316) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10268876933) (lf 819754099167117364) (lf 828755795830571050) (lf 10268876933)) (node (lf 1499191) (lf 123155772309532) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 90169081061384) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303889133792) (lf 9002641686692668473352) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 15944730714125) (lf 123158993854540) (lf 8117477222917199183932) (lf 15944730714125)) (node (lf 9224227824150620029082) (lf 837769590141796396) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892515) (lf 909808494965243924) (lf 1892515) (lf 1892515)) (node (lf 3473723) (lf 666609716033650700) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335431) (lf 3260743) (lf 747674510937079820) (lf 1335431)) (node (lf 103914386137229) (lf 136354475212867) (lf 134148204068944) (lf 103914386137229)) (node (lf 33538661785629) (lf 119860189937708) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040911047) (lf 105015978262588) (lf 16040911047) (lf 16040911047))) (node (node (lf 1812045835) (lf 3539321) (lf 801722104512135188) (lf 1812045835)) (node (lf 30239321546759) (lf 819738698689380376) (lf 30239321546759) (lf 30239321546759)) (node (lf 50033081278475) (lf 981884780365217846) (lf 50033081278475) (lf 50033081278475)) (node (lf 16443662547) (lf 122607492530226) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035389081661512728584) (lf 123156242333724) (lf 909830489828311100) (lf 10035389081661512728584)) (node (lf 6863008549520194945170) (lf 123155771654172) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12470404365078690807826) (lf 1117012567778066522) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846315739) (lf 122609103142986) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429905047) (lf 123157517459510) (lf 1098976173398753330) (lf 14429905047)) (node (lf 31339772813353) (lf 1116991671687872552) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718605901) (lf 1098953083654496264) (lf 68725718605901) (lf 68725718605901)) (node (lf 3195157) (lf 90169081135112) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000343173) (lf 3162451) (lf 7305757406889440149516) (lf 10000343173)) (node (lf 188431) (lf 79167790317584) (lf 188431) (lf 188431)) (node (lf 1564855) (lf 15033401388) (lf 1564855) (lf 1564855)) (node (lf 1925323) (lf 12819136600) (lf 1925323) (lf 1925323))) (node (node (lf 1155085) (lf 878287698908119056) (lf 9002902902068126203924) (lf 1155085)) (node (lf 57728185999369) (lf 7527091320773662916632) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634058123378647646346) (lf 123157785083962) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16712114419) (lf 105015709204536) (lf 16712114419) (lf 16712114419))) (node (node (lf 10403094675) (lf 136350381572136) (lf 111061680980042) (lf 10403094675)) (node (lf 93091568025198314593337364) (lf 9150422815860589019164) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134155184259220) (lf 1008923978100293710) (lf 134155184259220) (lf 134155184259220)) (node (lf 1007727) (lf 134155384815696) (lf 1007727) (lf 1007727))) (node (node (lf 84122774184073) (lf 13423108160) (lf 891813887195267128) (lf 84122774184073)) (node (lf 66524816023593) (lf 112163608428584) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832738461) (lf 1004411577950584844) (lf 14832738461) (lf 14832738461)) (node (lf 3522847) (lf 801715506368626696) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 8117477196528920117260) (lf 11208302727)) (node (lf 1564815) (lf 123154966511632) (lf 1564815) (lf 1564815)) (node (lf 1459208065340948484) (lf 9150422829054728552500) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 7584211047) (lf 1004403883113906214) (lf 7584211047) (lf 7584211047))) (node (node (lf 112709673787525) (lf 810737553325326360) (lf 91270471811110) (lf 112709673787525)) (node (lf 1351112876580225036) (lf 1080973871933161496) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 13758980237) (lf 15034024000) (lf 13758980237) (lf 13758980237)) (node (lf 16712130743) (lf 122608163684412) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182836931262867980292) (lf 13087244332) (lf 846767993974652966) (lf 10182836931262867980292)) (node (lf 134702591025317) (lf 7896125283639350624284) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568553951430) (lf 123159664623702) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023615) (lf 134155384815720) (lf 2023615) (lf 2023615))) (node (node (lf 6107389979) (lf 113263121031246) (lf 103359462277180) (lf 6107389979)) (node (lf 103916399648939) (lf 15033401384) (lf 103916399648939) (lf 103916399648939)) (node (lf 942181) (lf 90169886367764) (lf 942181) (lf 942181)) (node (lf 3162419) (lf 74772696825864) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740061028098951421958) (lf 3309929) (lf 90169886441492) (lf 9740061028098951421958)) (node (lf 1008894837687255184) (lf 702645107706527768) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 127007486173319) (lf 9150503893848021368884) (lf 127007486173319) (lf 127007486173319)) (node (lf 13577380161132323209296) (lf 105014769516586) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5301985295) (lf 107212585271320) (lf 97867541381170) (lf 5301985295)) (node (lf 16107552912) (lf 85766202261532) (lf 16107552912) (lf 16107552912)) (node (lf 1071978770998050958) (lf 131949717749824) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 113643749955258445145505848) (lf 120952655151172) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12147990677) (lf 927848737702264884) (lf 7453376411968333201450) (lf 12147990677)) (node (lf 101717107957927) (lf 4295327784) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 1004400582565707784) (lf 121510733439179) (lf 121510733439179)) (node (lf 3285391) (lf 6567707497755597504520) (lf 3285391) (lf 3285391))) (node (node (lf 51131384569877) (lf 112163273277516) (lf 9002956967253887303740) (lf 51131384569877)) (node (lf 35738222026805) (lf 1116992771199516716) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990851) (lf 122605479264276) (lf 1990851) (lf 1990851)) (node (lf 3375425) (lf 747687707492532236) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p37403 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16e4648533b85da02cc16a53398f46224a99bc06b0c4e122a99ac10d021200b2231c44f08c54cce00c85ed24994cc62fa802125414cbe21f86df03260e5297bd32f25ee2a441d38ba6a5ef0ef497b532f959632741d58bb2a65b0654989532b850e010497f93298bce4932993c26b0806076c101532583de0404131532384061ed640587b4a64309e40e6531f8cd2199c302531d887e064c1c8489b913a226a499c933263a2a3c1d48a8ca63b0f041d78ba492670f0c1d683bf1575237698e88dd078224ca98ec3c3077e23a27c4cfd71eea07ec7c54f73a63a3dcc0ff82011ec13dce7c481fb1ee54c767c08f6b03fa3f5298dc05f263300fc0485317a57620325d4c44f007605749678462958b2ea4562531588b61502604cc0916972d2c59f840116454c4e2e786e508ee1592988c5cf247e4bfc3728564a61f2f24986cae100ea29aa97cc94113ae0ef447e4c09a5f230542018c08a61717d401082b687ef10f41fb5309848e09440e64ca38082017c04845d784f6175a5d4cca3077a0e9c5d44ca397760eac6514f7b9f463dec0fd8f64958b2b1454c83a515a94c1e00c802101214c1697e92fea60700740485301864e00b416781ed07f14bfe02f82b6a5fb1894310876086170a1418552fb84e6073297cc40d0832330a97bcabd074a2b2a43fc61124991e3e43f886d0f1d082e3af875d04154bd613c81d487f310f41fc52f38c9602ec16b52f18eca1ad43984297850e184c1a98296a5df0a0402882a6a5db182c31a52eb8cea19c4302456f8a9215ba2edc7750bb5299653285b925d348cc56e52e794c62d3c0618c1894cb4b9c9748d0514ca031c60e52e98ad22d6461280cb1a154b9e56b8a2d018e2a8a919cd17241b15a46925089a11206dc0d78ff0a11340d40d68ff894fb182c2314a7789aa134c264920c947729dc51d85a314f9316e7d49089035e45da55cd23315724b9c62a83c118b54b9e1d383af18e12ae69198ab9155e0ea455852e5808e060a971c7530e921c32970c1950ac51e0e22986390f064b7296fc24704a2073a96ec283014e0b2a96ac28725a94b6e34f853c902b21b440a52d98c261b323d1c86d0f450a3e022828ea5af0f0c35c52d5808a0a5a969c60f0d994b4622784d703fa49e494492cf902e1e963fe87a4a59b17c42f98728a59717a42f58728a47f189c91f52c98eb21d543a982ab0732096417a42ad8eb21d5415682f489ff172c08384fea58f198c21d80f505cd4b163b48446a56f0a1c1b492b6a5871a4c09b815d06164b0695d879ca57f115c2e885cf09154af60d7815ca57722843ef52b9850e0d7495bc04705294ad613c81d7820e04ba0e9c1d30492075a959c14d0a610dee21c837aa5631e2c4074461806a1182957c45700ca044424542b5851201ac17982b4a55b0dfc91f52ab816212ea954c1e703c612ea953c5cf0cb600b40f08262a54b1ffc3ebc8b50fad4a8e126825f025d1ebe45487ae81df06540ea40eb81d6004c07752a185120ad294fc0b1097948fe144923ea53b08ec08e529b83ba15ea934c5d1022249a294cc0b1097d4a5e31f8654a52b01149265293887a1c943338760a523172c2dd85d6a51f173421e87270ec14a3614a928b808e1512118c6ab029a0c8a117c22f048e08c2944c335026e057a237c61d00b211ba3c5c8a30f151c3e28b853a8e171c3c3a5870a8f4f212c45a87a6a50f1dec406445d889e1172942c03d025203a2232c44f08c94a0e13981d0a503086409380e48eff1dfc44886baa4ff1ba40cf8394a4fb1844889482390462284406527b838a06fc13152798c1a00ec23252778dd2067c2b147a191061e8293ac24510be22a43dc409b815e039204cc09b00220262939c5cb0bb549c693890b706be428a938c36506ae42a2850c36506964282931c72507e9001e003800524c549be05782eb05a949b60c18023027e04ac072413f827e04f4131526b8aba1baa92dc7df114222323e0d25b0f810a4e143802f0c220a4a934c67709fd499e2e886770a054996034802ca45f0a341aa922ea4c71a4c185526183260f140e647c58ba213fa3c3c7870f8920864368820a4bf2284411525d86d2206630992488ef71dec40c525b914221e23e5c8a10f9549660ca8262a4af15d42a48d3c908b1dfc42252558c2e11b243dc6350efb1df443d52538c6a178435b481b8efa206a928c28706ba0a3a927c827112a210a3c1c4a30f061f3a415c287051d1e0e3c1882aa49b0a1c149524b91421f023e6c8950f9949261438296a48f186431a4797910e1e5a922c27501ba08a232dc199033a00b232bc65b0bd2195a921c19b032e00b2920c191031e00b226cc0c709b148fe03582b6a47b173425484fe8487090c11d871907ba1ccc91dc7f1116a2292224c435089148e61a38141064548de061811aa46b48d41da839d07622ea291ad23519460e7c5dd523587460ee45d25233a46648d41dd83a3157548d69198ca307422b52919c3b5073a0ecc562522f82821a8419151c7a45e46f426691c6a45f133c26b91b4842f078c0f384be8417082c10b8262a45b092c129822ca45748ac916922f225148ae915833906564412918c7510e9207941fb522f865e43da916d1072457446419990f4a4530ecc1da88fca44f1414689445f889e117a912d225244e00c47f552279ef2489601980371ec5) (ReplayFast.packedGroup 6 0xe529dac0f5276711249c0811ca70f4e1c9ba8684a7631d9c2d281dd0e2e126c39987130af54ebe39993ad8f6a22c29d5c1df0e3a0f723d8c7b1023917962f28c90a7531264254889d19194e9e1258259039d4e960c98396a747017c950529da53a08129d0d38108914e7e0c481bca73b1da422445e58bca1dd49ab8432a72b079c2cc45e58bca1ddc9ca539b8c4e12222f2c5e5173e10ca9ccc1e508552e7e2de898b84ee17524c4c253025d17969ca85e50eed1d8e2ce85d48bcb2e7c64a93950ec631fc2f2871584ee16ec2ea47138ffa22ba2f2cc71192e0ff44c58989166216949c38801100a220c44287370e661cfc38a87130bca1a029cbc0bb09c54e5632b8433271e32429c9c27302e608a29c8c4a924d1090e38c8733048622943eb82e6a71f09dc2de85d8a71b09f49c5c5b90bb14e26254873983e21c9c2cc468788e214043ad85648d071a1c39c8682a70f09ac9c2c76f08914e0e13e9272a7031e64403537f88920b849bec7d510094dee0209248a6f31de43ce815ca6ef041c9a953759012222a9b9c77910194dc613e85d8a6df032c170536d84ee17623d5c7ab100d4dae9688094a6d31c6439953678cca0ba23d8c7970f614d964228812a6c71c5c2bc5361899a44b29afc80f0efa18c49aec67906014d6e27080eaa6b309640ea533b84f649ca992c0e104514c4638b8732a60b20543dd53018c220a4297cc0b301761f12968c05b00ba098a962c24510e51e6e08e86850f36222a961c66b0a014af600d8090a53718349a145e58c121ae431588770bc94a36139934ea513036c016528188e2159244ec717113949be07b811ea4db01044155255829a1aac192525391061cda91bc28d26014286021926c958b18249294a7d85124c42499c2892609237614292c291770a1c94648b980664af245bc269246d22d62e69324916700d453e4783814e1e0a454c8dd25f1229e4998ac4914710d49624461889e1182450c03b25a122762e2929a912b114492a4891807a4a02443c03b251121be36d870490db0d8c8504865851649ba184c2850611112e21a844a85cf10ec17342cb85060b2a166c2830599129e22984a688d71144235437d88720df2152c28105490a8614082a085470a0415142a785020a9a174c43b05d10b9621d82e48947114c251430f850a0c3a186c2850619111e21a8446888b10d42224443886a110a405c03b08bd148622a852088db1144236451d88aa147228fc4550a3d15ee2e2857a89e3172427847b790161eda054c80b0151202640588088ff7202c3fd479b90161e6a122c86f04891ece43787b2905b21bc416483190de20c23fec86f10c91e6643787988f5721bc3d5400f8ffa003a3cac7fd0f291e463fe87908fcb1ff43f2478190da1e0242dc86d10b520ee436883a908f21b44234885910e2212417c887105d1f7644387dc8fab221c3ea47c9910e1f223f3c89d0fcd213e44e884e910722a4453485f9152217a3f9c8a90fe51f4645487d090e322d44384785916a1e1242ec8b510b9212e45a884a8fe322d43f847e9916a1fa243bc883112121ae441886a90b3220c42c4869912a21a241bc895106d209e44a882690ab228c42a4835914620d23dfc8a10f7d1de64508778907f228441f474791761d1a43ac8b70e8d21ce45c874690e322cc3a345e590e617923dfc8710bc91ef643b85e48f7721d42f242458f7a09123dbc7bf04891e4e3dd82448f0b1edc12240a98f2602a2007c785001d1e063c0800e8ef31de400743db886e0f6a1eec43707b915f62e2857c8af317142bc45518b8e15422abc5c70aad154e2e385528aab171c2aa44f38b9213ca250c4530941129622984a48a47115429152ff85164cea2edc5cb0bb5175e2e585d6a5c30a2497f52dd8b9e4b82956c62725590a3e143828e855b18e496e410d821a0ab2954c45925514aae22c92aaa5671aac959529988b24a6293cc44f24f14d5e13b9290a53f116494f446f88a211ba931c43d24c54d56023925085eb110417a4291850e0a42281c5d10a050b4614582d085ab0a2c16a42d385160b4a2c9c5cd0b25130622c84c08977116425d44b988b212e291cc28d247113f62e884fc89f7174427d45018ba214021c9c43f07250e5e21f8396873310fc1cc43fb887a0fea1fac43d07e90fce21e83f2856f0a2415b42b385120aca16bc28b05ad0c7e146831e86470a34191453188b614c2158c2890561122622b84888acf173c2b345658b9e15922b1c5cf0ac50e4621f8390872b10fc1ca4327851a0c9a190c28d06410c96146832485b30a2c16c448b88ae122a243c457090d120e22b8482890b115c24244bd88b212f225fc459097d157e2e7855e8ac3173c2b053538cd648f22cdc5cd0b35165e2e685968b2b17342ca45998b9a166210bc459042d17562e585d48ba7172c2e945d98b96176299bc457266d4cbe1e4932ea617184494a52f385164bca301c60326154ade30992b6a4ef173c93b4231851a08c293fc43f24fd4d4618592c102bd1ea644e87a8a69f05cc0e742b58c4e0ad23dcc7b904894d3601d8462a6974b3c231534982722ea23efc7df1142223435c47c7913a1f1a988c1952622073a428c7ef10de21423f5c89d0fd54d1e3938c8ca4b7496c185429585620acc00885e705294d1601d93438d72118c9a0c81511254cfe09b8ba8a67b)) (q (ReplayFast.packedGroup 6 0x52b610f8428a9571a8419054a988063182a53c0a101a552960238818a9472ca459384051665528621e842aa93f02bc16854978c2e4bb2a49c69902761482a47c1b102b9315e62b8ab3074e318aa44c8770d7135ee706933d293a396473294971af610fc73b94931bc6523c01d948918aa1a4c18587e325761e8c446815d0d72068c1e083cd1cb9527621e843f06420c7c2f5949b802a4922a44d489066a3962a49ce77087a10fca0994931cb20cbc72e9499a9220f3aa4bce730c1639926bdcd7b1c19525634986b8a91f10f421f8131026e0c7c72c485190a21552a46d48d074a0eac558548d95160e9c5cc4d7ba91e096c1269495256e184c6f19249008235eca4694971cb9523612d824d087e5232a4ad4912929525e0e681ad15160e945585495a91e10fc08e83cf1cba0ea41d68b98a92739dc21f8e73292204741e786f51cb952463a8875f0e09523e70694891cb21d4421f875f291e39dc1978e5d0e0a0f3aa47d4891cb2096c126843f256e184c6f19249065a010472e948d839e0f32a45c0411031522621e843f06420c7c2f5801524923832a43c3cb290b05e40e85483887e1104a40c05f056151fe21b871910e151f63f487fea76709c49d9547b8a5e159a352c6a90d4951e60628269040951de3ba9370a8eb092c3e2547384a2166aa38c195039d51be028803500fa51b6958845ea4cb098c0a39264a8d707c43938596a8d30404081802ca8cf16eca32c77326d9518e0f181e128c30224041802ca8bf22dca2ed38108950f6e0ed871907b5516e3738398a8b31dcc93954578dae06341be5455884a0b1c9ed54538fd61fd2a28c5a5275f10449d74313a48600b41898394a89f0ebc0c386d506f951360cf8566a8971b4c37e414b83c2089a0a3c14b028e098aa24c16d0059511e0bf8226a88b07942138226a88709bc20b87690766111aa20ca790a0e353aa1fc7690e2e167c9e8543d887a079413144d9821e19ac26c543b83ca0fe29a7c27325124d3aa1cc5bf2786505c0164bf385aa19bc5f954378cee04442805407831a501a9d5c401058e4eaaa1ac35127c950ce10a813ea8630ca4a09922aa85f0f7422487f3100150b6057942aa5234a44232537da6fa0b7aa15c64105a91e6e1348767018a1e6aa14c16702ee00b2a13c03d01c950962928562a8471ea40dc542180a20a92a0fc52d0a79507632482d6a83708e41ee53e1a7c2080aa0cc42b0455505e0f0816b045150560c48244a827050418f5411833e1592a07c1950ac9090e1638242a81b14943a98596a817116c22c8594a813079411552898b7e09440c8818f27264f0c94454078dae0deaa02c4a92801500e0f58262a8031d243a6859927f7094c3e253e9a75a08129f0c7b30ff14ebe0ed8719275e08129e2c04301c94ef61298598a753149493b5347819e4b1e3ca8816a52318d4916c77d101d3236117922d045a32340974c97810a00b2648c27727ad323601f808527dd0476646811d1316324264ad3bd0895323664885bb0239321621e93e898ff00fc968802c8bcb4b44048411d823a17949fd4c718a2e14f2623c7a91006112a5f9c64b0f892cc6311848894a709f42ed45e5966231c41358c970ed210742ce8c9127a21c5c5f9411d94a631c459885e5192e1074948811d18fe03142d280eb2091047652992911922047464a87838eea174a08ed29119222cc4638826b273a201c3d987fd023a14246428783017e311c2d18c8d18bf12a42ea85d3048e1d242cc4c47883a09ac9d4820527c207749e2934718bd1e0e08e8509190a4a4459887830b46323425484e28f0704742848c8509864a445988c7104d64e743ff87d7100e1ff43b4841d0bca4ea4824926923ee030c62392c727a21c643c1529199222cc4638826b273a201c3d9841d0b3a16e463f80c5040a07745f9c5ad1919047608e8bf304ea3244a009291192950066488bf30cf22e7c32b53ff81c2195a9fec19303a14cf6309829097e72cc499e8c7f192e17945f980cb084a410c1479120a67b4cf408e93fb99224ed613e85d489b311d4280411d823a2fcc5298c9718e209c43b4841b27f602fc9da93b3188e03dc6429269192209dc26c85d90eea20b626f865689b3325c6388a5304e22fcc20d876927f602fc9d980f7190a4ed46239269192212642248807105a04742ce85bd09b231fa9fdcbf3192e31c420d8a53023a17948218c91018e2e7c63f411d823a325a9fcc4db24d104765988bf314a6030c08e8c70a7ef09dc948c77525214fd63fe857aa7e709dc2de93d6a7e311249efc205253b1ecc403411d94a609a49ce88070f661e6420e93df023a4a7462380f70b4a168c6428c7f27223232953c0dd254d4f660ed93d8a7df07840f1802ca7b310449ec53c583b207749e2438b84c60e2c17a53ed8dc21d829f5c49b0cca13c29f4c72107ee1a963528760a7cf199417353e5808e49229f1c7530ac51e6e07a86630f354f860ed840304094e7620e939ca7bf03d408e53dd808e07329edc1db27b31c641ee53d78eea17629eac64105a549662e79258a7a71da49e8c449279f1ccc9e6c88310014f2e3fe8578a79305bc0b1802ca78f4d4c254810f02161654296802ca78b166464653c381c605f411453878ede4e1a9e0c23b27654efe22393bd8f5606f2279c0ff09e54eee393859aa77314942cd53b78326) (q (ReplayFast.packedGroup 6 0x2c446008c99883a302a052c2d91c2a388c1958e1929423694194835906b6377472881370c1a00ec21e842f03ea08940af8e450f42204c23284d11c65015614080a500aa003a556d2bb06150cae70a8b0f06f236943ac82551b62177c3068e51189638441958c9b155a32646ee85371c7214e409d924f1c8a165c18593390fc638b442385750a45326609b803b02ba4b041854aad989638445878379087a10fc0d183c1155a32641638bf886570cb41958ddc9937312c708843d19360f6470f842b085e0d9c0fa8ddd026e00ec9a84c9b887a10fc62986c9193536c670a8db11b4a37741958b0f06f24c5c7288f47299e38e27a3c693161e0de409d8f46a62f2c3c1bc85371c7204ec98b8e32865710f4194832b295a387aa67ce5107361d44126843f0ebe14d42ec8e3f0e121bdc65c4f479e8e0c2a98bc5370a7238e4722869909a20c2c7add31708b93d1e95d888d0d721bdc71f4db19c2a04dc1969505175135d63c388168853178418542d9887a10fc7ad8db11c463694214832905b239441aa86a129fa0d3c6ee83271c323d1c00a8023299e03945878113025235d402882b929d1533e3078ddd0076093412a81f50456057c27087a11026119432c8e330c7e131471642d99b62369416c94c39896384216ccdb11c463d6c6d2842905b210f421f83270262395c71c8691249e395c6d88e390d223d6c6d284290652388c16c94cf1bba10f421f8327002a04c4011803b29d653cc2b9852310921e94a6154eb9c5a53ac4099279098a38caa75c03b0f42530e0af81f501d90b66a618e571c721a442fc82d91c2253dc927c4c309c2137c7228e2d014e18e42ba8523249e1292a61ce571c721a44194800529d637741a68e1f29f2204c43b86bb0e56391427094f68853395c21e843f28260c8435094c3087a10a41128542a98739446ee824d04aa387c19e94f709c23914115872b03fe2cca6ebc1ad175136c66da8db12616375a6dac43d087e1a841a983209b6337449858db51b6252761a2949c9ba310f421f8351282536d621e8db5069610aa6dac24d04aa36d4113839b0d5e10f43a8875f1ba21c1c37a8c089eb73d6c304860d1e053d6ea61860b1eb6182c21e843f0d420c841a98e4aaa0b06c471f54c38606388ca6183531e11540e00a802301d1540600d80e8a9ff166c2e04f4782623d1aa7ec43d087e1a841a4832080ef01440d68076a9f707d407254f988ca130ca7bc5eb0bf2196216cc43d08820b62a7ac6f50d7153ce26f9338a9e315d425254ed8c2e014c319807b0a1211b2a6cc05329b11e3e03d878f0c655366273846ca9a3139c68954c789ce028c2514b0f961e5344a6394ed1c45531ea638e23161f4ca458754c7961e531c9948e4aa98f2c3c9948441161e10fc15982b10c2a012c30594d90986520c232880f0efa35d4a788e1929e619e431886ed079e0ca4a6354f388820beaa78c80f0efa205c3c8843f057e539403e92ed07822e92a77c13902b953b601a8d749e8f04e421e843f1cae0c9c3508f46a9d704dc09c8e151cae38e2776c0a1014639fca5e8eeca9d300d423192b100f5539e0d18ba8a9cb0afc01a8817101e1e443be807d075e4bb2a71c79100f94ca621f84410562004421f844126520acaa70c0112499537e725860b1c45537622082f8a9b7179c2f88654a9b32c3c21f84410566535e2f394d58be21962a69c6790cad5346a418b0ea99f10f421f8141064d532e31f929ea98f531ca668e15034605e4a6554cd887e229c1e98e18a91b52345ca54cba67e3772a64c05300f9526621f9498a98f10f421f84410562007419385f30565531602981ad00f9530e21e843f1e1252ac74a42d9815e0b62a60c0a1019d52fe1ec8c02a97b10f4220864b01760b62a5cd4b91a6152ee31c84a2a97334e42b48ae49e9f182419a8f4ea96f211440f54b58ad229d2a58c751087e1d7ca5854b38b9203fc12254b187a6527e1e68f538d921c127a7c6931cb13b1e689850714d13b0e7618ec71ea61bd47a74ec78df21bdc7ad4ec39d7e3b0c3798ec6a67318fc94c4e0d8e0a34e2587cb0f1c1939de94e82029ce706dc03e446b8c2e11aa732c57f2531398603084889cbb029c31c84a49cb31bcc35c4c4988223002556c43f088231241d78aac9caf10f421f8dab829a1aac1934d7b8c264932587d30b161d312e21e8441293d2c3ea598e5d1af610f43a8875f08822c3c1b28e771cca36ac73987070dea330c62582c71cae0b4c16885e91bc7004c9264dab9b5635ec58783631bc600dc1b28e7706963964a598e5d0652398499c4e659b5635ec58783631bc600dc1a58e5906ca39dca598e5d0652398499c92d716fd39866bd83651cee18347324b0f9b5635ec21e824d04aa3984a588b0f06d2378c11381fb16222c4c2028b24961f36ac73094b1296639741268255087e52d46f1822703f62c3c58983a515f552d673b8dab296252cc72e8d7b0ea21d7c73987070dea10f460494b502e22aaaa58c2db296152d621f8c15074e2ffaa59cd7b06ae0d7c1a2835d1cc239dc72c8de3261636ac73281fb0d2604dc6bd8329110e1e7495d830d07b252c672b94af887a11049ea53398d2604dc99c830b0fc64aec3d1888d02ba0f0435c533987520e9c99c52d78d2604dca57830b0fc64aec3d1888d25ae0572a57c3ab075a4ce60ae93390d71) (ReplayFast.packedGroup 6 0x3c1c7ab8023114214c434f8f5e9c5b38b440b55598b9a53caaa8c5cd2aa253cc6ea5551aaa2556470455658b9a174405d864b098155763508324aab317342e895150c7e130c26d84c11e0e3d5c04e80bb00723a3422f88170f2a556c06982012ab1556e16d95599dca545c7275551827200dca8a84c309b63c1c7ab954183fa0564a52c7a11026117a07ec0fd1ea1186e00d80e48a97173c2e692b30a6a3aa419a8e0881fb3c1c07e8f5f0c1a1d743a787050b96173c2e688fb2aa22bd419486f71d8a0a84704854107472ea4959954085430d7472740fd9e0e03f4a5285bf0986556c2ce95271ade172c2e785c30b9a174435785390a6638247a2803b027215242a58f19266e39d4543880b101a205c409924b0f4a21640ae842315da2bcc2b887170eca4bc445588a5113621c437d86650c360ee41d182a081fb172c57295151e5a172c2e8955881f703ec07e8778aab3556424d8aecaab3172c2e68af2a94b556ca52955caa93220c39754a5aab23d5c2e585cd2a9a529412782572aca3b94115842106c25522ab2c5cb0b9a5294aac83fd0d5e0e6c5798ad10e2e1da42229563a79a1cbaab0c24f04ae546c1478228aabf184c96a555d8b962a9aaadc5cb15ed5566aac8e09294a4d5472755599eae172c2e6954d294a093c12b8151045655641ab8e4eaab305447af9549066a3aa42a195578b9e1734a925555804600740a092bf1d5217c45cb84c10aea3cb2aa9c4d708c9554657b8ab70d6a2bd2a52c5cb0e9e1d74a5287071ebe3b1457a86f71ea152967ab85cb0b9a5294aa6ca8715e6168c57b54a5a94a5524762824f04ae5534aa7c17f0455553612e875d069e0e542e58ad115860ea43648af4aa93172c55b54a59c9e3d5caa683290c26552419494a4aa9b0ca42e58a871c9e184c96a8dd503fa4f94704552b9d5254ac727554b851e393aa93c5cb0b9e549c5785549849e095c1149547a5aa393aaa2d5151e594f9e07f93e6aa8304dc75455198b9e17342e58d530ba234fc69892ab2a31549e12e824f2a4e55040e8554380820a5aaa0c1791d8a172c2e78c890e9e172c2e7875d0e1a35741dc8bd4aa7f00ec72793551c1154ee9678158aa6f21544075527aa76125ca9b84c32a4e07247a88e091e0e202ca9ec81310b215b2a9dc5cb0b9e345aa9bc5cb0b9e34c42e585cf0ba254dc69f5539898a3ceaa9bd5151e5a54d62e585cf0b9a126c6a955298ede1112a93c5cb0b9e2bc2a8cc49b1e59525e9e68730a4671bb42e585cf246535c6a938d71256e36a26d8c48d012d35c6a938dcd1baa182c6ed86f32a520ca46d893432a3236a46b88db69b63173c2e6868d0d22371c6d7c1430a6135c6194860b1b620d446d98daf1ae21a4ca4b86b910ee21f2a93cdcd1baa182c3a7875d1b4600ec2318813101e21dc3be95271bb61c1437994971ae236cca9b811d067a54d2a9bcf4f1b5e0d146d455279baa549c364860f052236a2a99c6312a5f19e432955279b4600ec3058463101e1df4a9394971ae236cca99811d2a5e54d66db95211b51549e6e686f91b66549ca99c35f1b5154c62b48c88aa5f368c1988da91b5e4b6635092d8aa5b0cc40af552b82824b92a94d51b1b5136c6194835d06be0d146d18ddb1b5e00ec349813708c6203440b881325761e946d85527a60236a2a92c45b2565548e1bb830aaa431844a8fc357052135c615f8da91ae25476020887e9b7f36fc99b8dacaa3718449f25519807636a46d195178c220d8c9f255158b9a1744a89c63f097154460308484a92f182c2e785d1292e36fc99b92471b594f062d293c0a7e3023c18053c18a1603141348767083a4f049f8550f8e4e07c41fc40078c1a223444992bb102a001c23153d18ed21c5c9e8550d8d2e1c64186539b80d64e6aa85c7710e19542609b8693066a0574960830caa0f48b431955058c161be415d86349313091c4c454b58ee64dc253cd4b514f153f63048e58a9f309f4a2c54f187ae0b5aa75c0a3099e53c2a6cc5f905ad533e379856aa987190432c54ad8c7e12f2a26c6f30c614d4632584bea673185c029846c9ca3185ca6c4e4586fe0ada71cc619284138b63d2815c9c2b1ba4a264e118906122c6eec061092d36c643b830d110e326e20886ba98a710f41ad842a98974e743c287fe988b09ac9f84b9782761a642914847835e01f23f0c00d06191f3631f8658865710145f642ad9012227a052c2d91c2a388c6d2832b014a0ab43f08ddd1c3e0cc4587843d087e11046258e1107b231143e68c528fc30b647118da5065602941568e1f1c3238543f0884707b2530a423ce1f0666394421e8751049a14e42ec884702e6335421e841708462cda423c43f07991f8621e80a51c3e0b6470a8e231b4a0cac1568c4b1c220f6421f8c53161e110462287cd85362e5a156ce1519363774a618e1906c2394430683291c3e0ab409d8e390f9a387c1ec843d0ea2093429a85d919a91f3639585351c890ab61ec8693061a1f8c3f092bb108e1f3444686bb0e5639141108db1055a38b4a7985730afe148c71c4c9b8652387c70a8c9b03ea00ec09b815f0f3a1e8495d8813189638441ec830d0bbe118a732c4dd1cc94c5e18687e50f79493e3b686fd113e20242254f478eda112a64dce1f189638441ec8c9b1b6310f46d88b4108362cda6d8c43d083210946624c9b887a)))) (q (q (ReplayFast.packedGroup 6 0x117c9b28b968a3f01c40068dd500aa03f42e585cd02aa07ec7728365191501c602a851f1eae3d4407e85391c1206c4762800d1baa01c40fd8ee506b635be0fa843280e3015428f8f571ea203f429c8e09035e36742998f4502723c1c0068dd5007201c4266845f102e1e940af83292916393a40cc0152605147e783800d1baa00e403884cd08be205c3d280550b9e17342ba8f4508b64acc29b869f1d523824298813703fa00540af83290a3d01c602a85cf0b9a174479680711e8a1a7c29880230a3718fc26040719e5a01c43fd8f5680e300346ea95651d1a3c1c01c846d08be203440b87a50f2a01c4704846d001a3754ab28e8d01423c1c01c805501fa068c2e685d10c7e556c26080d30026008c0fa820103060d9c772407188da00346ea80a105063c1c01c844f00aa03f40fe813902be03343bc832900e2393ca458d9c801b3d440068f570a3616fca8c800d1eae03f402a85391c1206bc6ce85331e75146e0068f57053f172c2e684e10b81003602a80fd034617342e8846d0a36203441f800d053e206429b80431e8a15246b78f192aaa060a40cc29f01fa00342b4846d0a36205c3d2859d1e0e173c2e68e090a7a00ec0d8845b25663b14754813710323b940ff952c9033015407e85cb0b9a0d6c40c81551916168c649481980aa172c5ba86c52a8d0a7e07e846d0a36204c435859d00aa093c12b81f50b520a7c704822b036206bc7628d9d06b600f428fc8191c9d0a7e02a85cd0a6e3d142ba94f31e590036236851b101a20fc92f80550b9a0a7c29b8f4529e63cb42ba851f0a3a00342f184a49adf015407e81a304ba1d741aa83610d923b141ca88a68a373c1c02a880b1c12393c1b4828e88db3c1c26184cb2a890a7e2e6859d0a7a173c02a869f0a62008c704845b25663aa409b82851e0e00ec227825d0b961d742e88d3f1a2e354c24693371c2239d41cc85f1196e1304796849f0ef20a7c5ea43a380b2187423642a18d32148202acf0700aa130ca8a95391e5901567838f5100aa393c01d8e09007237547af860d0e9e1d74382845d102621dca9f8ec50dee0a8419c83a31c190a8635c811d0d260d4475440559ebe1834232881310ee015434882a12ab21ae2150cf5f00aa146c15047fb89b6545228dc0fd0d221834232880d107e04e428d852085433d7c07e85cb0b9e38243fd8d6f1ea21bdc2b48ec5054232226b7c7fb1ebe1ad407e85cb0b9e3d44638c5691abd1fee7048f5f00aa1a44638860d08ca204c43b88170f2a1adc35c87fb1add383619480fd03460cbca954d6f9c123d5c70680fd0e9e172c3ae8d6f04ce077421182030e0a1ebc400944319f138363a785cb0eba38326b7c32909c2136c6ea8f2d0146034c2108ee510c3088c21947fb8b9a17442ba85a31e5a5594a8a84df0c7e13047468dd5013a556c069405598e23d7c3068465102621dc40692bb102e03f46b7874f0b96173c2e1875d0b9a3d1422d92b31d521a4c02a8e09028614d42988f510e0a3d5c2f587fb0d6e1ae42d1832916ea558472747fb9eae3d7c34980fd0ad21fec19493e48ff7172c2e786bb1912168c0bf8b7280ab1a4c3d2860d089e0cd444381370d761ae413381dd2a1a0c3418585a30af210440c3886110ce1fac3fd87b7289e01549ed4c7181fa1d3c2e5875d0b9a3d443828d610b96173c2e685691aa5146e2b48f508977018495f43a3843e3b9207ecf071ea20e8c28d8dd509763cb407e952704ba173c12785cd18e238240e7803b1e76116c95985331d523d5c09b84cb1016205c3d2954102b93cee3078f450a7a15242708f1900c2535495f4c718a36375479d80fc8747146c6ea85cb0b9a31c47ab84e1074608842e0477f8efe204a1d1cf5f1e0e183428d8dd50b9e173470495410a82116c1d155418652552a638cf070b3a146c6ea84bb1e5a03f42658c711e7705e4aa54c719e0e3d7c2e785cd1c12150c01d927908b64acc40b8ea90f4a04dc19a815c8a37146c783803909763cb479d8f57099e173c2e68c711e8a116c95985371d52382409b954098e303f479d8f07007212ec7968f57099e549c12e85cf0eba17442ba8c7102f23d442a48f19266e117c406883f172e3aa491786a1072e0f249694f3b9e0e55a419485391c1200dc79d85331e8a04e422f88170f4a05640fa81fb08663b92ab4c5391c1200dc79d85331e8a04e4aa8d4a502b9146eaa8851b1ead152e26684648a37152c7af84bb1e5a028c07e95270e9e172c3ae85cd02f205dc29a8f071e8a3d4438284cd00721834232880d2ad2146cab58d610b96173435a8d62aad7172c2e68c8aaad317442e795270a923c6499b8e75050212ec79684530ef2012c95f85e72492393a2a5cf5f0b9e173470480371e7655a422d92b30a963aa478381371c5a49e2ab4cf5f1c123cec01b8f4502723c1c93c88170f4a0574aacc3292602393a79dc4bb1e5a132479d5551aaa200e478355519ebe03f42e785cd2aa255647a2814302f214c42f593e5a7ca393aaacc59d0e1d55467048f0703fa12ec79684cf114249e475488172aae1e947a2813902b112ee2e585cf0b9a1744ab28e8d2aa23d1425d95591c12050c29885f30bf2130400d80b1257e3754aad848d184112ee2e785cd0ba212ec25c80232acf17e42985559aab237542e785cd08b255447a292b31d52174431f84db0982) (ReplayFast.packedGroup 6 0x108435b4d698de6390a5cbc1c9012115de11184a386b210ca007c307001a03cc007818b8c16182471392b71e1903ce017803910fe389a007c30714f6003c26984cd1e3d003e02a83071bca205c251880d14f6204c43b883f001a1c6c3ca8539089e14d42ce85c31c2e395471e8d691c620a1409d8699172e028c2bb800f0a42034c06780f3031609a43c28e430f5a1bcc10183330d71379e32082d69bcb359c3688ef109923bd26b3c46514f7389c38dc04710fd1b462a5846509a63c7a2f1c5cf0ba2389c72a8e3d1c62384c227860b00721a442a582830c7220343df84e98c32185c252ce0f266e38aa251c539001a1d3c2e5875d0e0a128ca8d8e551c861bcc61e44a3aaae0ca41a883471c4e395471e8dd50c1600e43489342860f00346fc80a3060e37c43058039099a1194406877b24be37fc27383a30946379431c8de705d650ac009845390fe3782183cdf11bf2133401c800d0c1611946f985d10b9e4cdc6f28307101e1df440b8795101a497c0518e4f094a18cc33c8453094618dc32986111bc1129615e8de12a3a35ca229cdff1bda02fc13085cb049e142406680cf084a37846938a7b10fe022c09743079bf2133401c800d0c161194406925f102a37cc02a83070ba2173c99b8de50502028c2298e4f094a1eec251871b07fa203c3be88170f2a133401c860b0146393c6b3859d0b96173c2e18dff09d2178c31a86330ed61b44284887310e203343fe88a503ba15e439985191abd178e15d8e06894b133401c800d0c1611944078835060e37cc2e585d10c7212746f384a51bfe143c5b780c3186512962e785d10b7e530c2f38e10860f37c40068e050ba2173c6f993371bca028c727860b00721334232880d101e497c41f877d094a54142f186371bd60c1c705860f0a663804291813b1c2237a42f983490d9a39ae3769532860f0034702874f0b961d742e686af0de61c146b0405580aa0c1c2a24e4f8b9e174430c86171bca4cdc6f94e079bd654846f04dd59baa1bd43798ec09bab3d5437c8ec8917701d406648798b9e174430c86170e1f399c99b8eea860f1c3c02a800d0e9e1d7438288bb1de23c3477e86f3060e393c73388790c320a04379860908a615d477c8daf1baa1a342f58e069c9f3c3477e86f30c12114c2e785cd0ba24cdc775861710f215d477c845b256636bc74b8dd50d1a17ac1428e078f7e223435c832926f6389a43cc5cb0b9a3582183c00d1e1a3bf437980a308a61d743a787050b96173c2e88d8b00620c1c733933709263492183cefd1e1a1bcc30485cf0b9a0a0430c82bd00a218d443c887d24961de443b8e390a76116c9598daf1d2e1a3418386b891770154387800d0c1600e4aa9880d0ef6393c45d86f50de63b047038e6b1b320af402894e91cf7045c79a4e6b9c8600fc9284e07801a173c2e88e6f266e12347318e6f1e4a38346cc933909ce3cd245dc0390c16554c407877d1c0e22ea731c5cf0ba239bc99b8f149c9f003472786190c2e378a727c00d1eaa00e43059553101e1df445d86f91d9214ec6d785eb25723952706c03f0392382602f80969c0f182c2f086190c2e378c01c85cf0ba2554c40988770d6e1cac70393371da2545c7154e079cc6545c7074de38b9e174473c93371e3537562e585d1093a353a6d7c5cf0b9a36ba45dc53b0b9e17340a185310bf217ac30595328e1f015400685cf0b9a3d643048dd51e021c3c7a0845b2566050c7538f4d0a621a4c37985eb26860ca445d8e488e1f01543874dd580723c026cece71266e3c5a414c6410ca5015605f800d049e095c02a8e071bf208a426780a31b3a37546f8860b0072554c40688170f2a034c10088291bd937566f086c906ca0d7c6f68deb0402381437c8b229b3b01546ea8d9d0c1e0a446f04dd58c1e37b416d8de71bc20a44320860f0eae095c1a983f71bc60b5a6cec3651bc1363e2ba8b96905320fc92f84cf086220a4700857529d62e5c31c8de907be379a414c60f0eae173c12b85cd08b64acc34f83fb1be24b4c14586410c1600e423286ed0c0a194c40786150cf2147e3be863088db184c038c36524910156006853700aa01c4050828308da3d347a08f291e02115431c860b00721334232880d102e20fc28f80fd1d4e04ec34c8521001e1efc2a4804b0c2a4afc78b451f8eae095c1fc95171c9111b6006853700aa01c40508283017e095c13080bd0eae11b47908f251de2182c01c84d708ca203440b883f1052178c6c78e9d0a3e03f26c7c5371e42115479285cb0b9e174409d8b970a42003c2a4804b1e1e4afc22b93370bee39ac0288d8f007e00b4271816b16c6168c69d4829907e11540508283105203f474e813b0d32148400787bf0a92012c30a92bf1e1d20a63ab82570a3f0fe4a8b8e3088db1d5c12b863908da3be42ba94eb105221145cb8e9701fa0fe4a8b8e2688db18e4267860b00721194406925f29d64adc71e40fd8d4205041aa832480e31d5c12b8e831d0a3a1c745860b007215d42a5880d107e2e5c73d86a102820d5419283f92a2e384a02ac0bf0c1e138ca61400d9c9e015407e86130a3e00347048f51036206bc7628d9d06be4dea006c0711e0e00346ea803900aa14e47ab846d08be204c43585a88a3f01c4783800d1baa00e402a80fd034607d428f8e090a6e14e41b492e51e8a3d5c0a0846d1d52)) (q (ReplayFast.packedGroup 6 0x22cc406883f25760cd46eb8ba9034a1b5a789c4a50316173c2e6845b2566393c7a78e628f0f3a1c5d48159065207f496a87869e1f17746b184a50316054412e85cb049e398c428c1cf092606bc56e44a58b9e1744252470f8b9e174438746d78d320c2c29094570dae2142743c139026e3a1c6ee86ab1c9d3b961bf83ce9cd316fc11445dd9cd21772768c5e70be2194a743c5cf0b9a04c409c85311bb939a62e785d1266e54747074e5f82a20a9a72cc18b1c1d17762ee8e2a9c1b0dfc91c45dd8bba179c3dec0412499177625d85dd1c9e555c3de8ddd104238ac0c595431bc60cec37a8eeb0d22182c9a24e018272523a2eec4bb1cd2017c12e875d060617741ca82b690f34aec14287bf061a18dca7845dd897639a497085dd1c5636346f183351b1a378c30488789b1b0d7ca4548799cd21a4c43c92bb111a39647314865807a04a404a45dd9cd2003c7428e870f0d13a630a86190c2e21946b184bb1cd213a474285dd1c9e3b94410848d1c19177630a86190c2e21946b185dd06521ef44108d8d1c02378a3dec4bb0f7913a630c861710ca358c2ee83290c2a13a49bd948b0bd6378c19d833510423c3c72748658bba0ca430b86190c2a1d5c12b8865057e13a4410818b1e264afc72f8e691d324a8419882eb1da20fec2154f13831605442e785cd0022007492485eb0c263aa6298854090cb185430c86171d5221947344ea99d5213a42e885cf266e01bc12e824f031605440d781cf09262a42772c5dd065a3b92787ce691e0f0dfc191801d1c893aa630b86191cc5397e95f8e451cd1393e2e785d11d5136362ee833b1dc9177630b86190bba398a43cc37706fe3a6409b830a8c5700ec231880d257604dc185944f1751177630b86190c56378c43c85dd1dc91ef6734805f1c89177637985dd0bc24d12315c6170c3217742f086150b9e17343158ddd08b64acc29b869f1c9e21e4298803b026200742318ba9257e20340d78e691b1a3a6495d87bc930b1e2c3cf47bdaa464b82315ce5f0bba178443c87bd0a72393c09c803b1752118c4068817107e1e94290815f0ad207d4315835f09d118ae30a85cb0b9a26144c3811d0d8a1afc30285c11e0e18ac3268c8e9e0f172c5ce47bd8a2e14f40a887bc9cbf397c772c18b09d13aa674c93371cb5397e12e824f02a2074430b86191cc620840d8875d0e9e1c3437c85cb15e937762e785d11cda4cdc7894dbf86a64dea6b1c5cf0ba2363499b8d7c90cb173c2e884831bba4afa410c5cf0ba23acc99b8e5e8f7b062c274800c8f0f173c2e88dbe8747492c3c442a39d0a0d1c0a09557054e062c007800d0b9617346d48e551c7a010ca798e3109d20e8c32080af285a0b5c17183df1c42219470782a30306088472485750e56358a151c4e90c1207247218d790de60af402886350f820a8a274c5cf0ba213a21d1c5cd29e638c4709863905061824aab8e3d0d221154021834702821efc3dd87bd101a20843c383a3043e060c0e48d791166389a1d1c5cd29e638c4021834702821d5c12b83f928260c941bb837f0be6383c75482a5057a35e40e481290122018471583a31c6d3aa60258059257e38aa153ce850316003c00685cd0a6e38f46d494f30a7238c47138e490c16132c22e880d249620fc6c78e1701fa48bc772837f1c1e1864153875704ae50b476c83f886ab02bc16a42a7a45e0dfc707837706aa0a3417192ef054e35e402581c902524c1c7544ee59d0a0d54700c6a10e9e1d747004ee3801e114a76cc21f09453b162e785d12a213ad609480909d53010c3ab825d04ae1d740a080fd245e00b41cb80af03920fe410f81829d3b172c2e78e8daa622ada743c1c902524c6a742c18b1bc13a0e19492d29b4717342e880b1098135c62ba8eb49acf0ecc0dd87ab088d28ee0228d7a88a735c46de418b801e1c6c9858da281e704ec34c931681a7011c926400f8b9a174400795650c7e1304009845301e6034c43f8e1281a7034c2e685d10c7e130400d809d0026545426187fb001a062c183881710261e5442c8d672982033416d81f510fe545426183071026216430585cd0ba218fc2608023002635e47108a3b0946060c70d8329069a0d9c70b8e550d261bd49a14d67822621fc6bc80911477068c72181c90ae21be470d418b8986389c78095171d9e0b6c10094a70f2a205c261800d0316359a069d51509861fec05f800d04c2093c12b806f025e034c3ca8817060e389c7808ef52a2e045c767822d05b6080451940d38b9a174431f84c1013a545426187fb1476045c71b8f372a2e3b6416d820101a528ee05f951504c2093c037812f0b9a174431f84c1013a004c26187fb001a173ca6080cd05b607d40c58a3b1c6e389c71084650946203440b880f1c361dec3c8877d057e53b403d8e2b00a24cdc7074a3b801a1d3c3ae85cd2a2e4974a8d8ee71dc60d743838ead0dea28ea703d22d25d9381691684649c031c349694df3891a02526f2c14103050e8e27383a29937102464d4d69a45a118a53dc4650da34b1c06946b78f2a033a28fc51f101d178e30c8051057a0a8a183c60b08c901561b1882a801f0c1c02a800f01e61c6c53d800d031614d471e86b70446128c29c8e1b1caa178c6ea869126860ca4197843107be385a35bca7b0a6a38f4006818b1c4214e43688e5510261a4443b8d690d72) (q (ReplayFast.packedGroup 6 0xf7c217558b8eda4efa569c3c315a5562603382b6a77f09bc9df556f815a55baac3d255073156160f883faab0701ac95052b1a5620202ab6c0672ad94db6aa9936d01d51f0630c85e30f8218caa3ec76d04de51f2ac0c26f088e0ab437f557f83e2079c218557d87c20c92abdc5b30a4a14eaabcc7650d6a1bf2abbc0130036025aabac6d5030e4b1230dc0110c3555ce40187e7068155c62b48c34aadf0834072556d870a0adaab5c1c30ac955a6056820d01d9556e40194578fd6515aa3ed44f28fa111aaacc3e505ad55560a08322aaa70894075554b827e060a06ac1470a6103460bc83748007035400180d0a53f00d494f5305a60a49e294fc07b2562118226ec4dd253d302e40a94129803300420b83ff18153006600840b182d0e8e01a80510bc60e8c03d5547807a03a2aa2c275044d550e01d95418d264a6aa9fc061090d54e63498137061954c6a838464aa5b2ef42128afeaa570d141fb4f15826e3c52a93c01b05a93cbe3b48f2e81e7115407952918c164a42a2fc27128bd4b5e19d92d6a7eb1b849fa54f58c1253d2a91c03b0a9501de15c80768e6f1d9c39b528984924a223cdc50b0f3524cea41893291bb0cd446e5239829248e2a8cc129284d54563078652aa1b00e42a555058c164d323c3c3350f0d53c630c9504a96710eca5953eb81fe4faa9e1c5bf27850a561438294a49b0d749264e39857a38e2a3dc6e128f50f6e20883daa9db16e42ea539d84d64e72459c44f116553ae0a8818aa9ab041c9614e759ac639d2a63d4c729aa26f42018926a9ab101420e890ea98f26ac4ec841112215316146828b294f10aca47c433291707941fd54138c161182a08c60d08c5500e2bf84bea7eb18042ff865b005a11e42b24c8d84ea32329f2c10b09f94f6e3749410a67316d499c53458daa0dea9a1c5b119214ce6292930383ce165a977c06909094b96128824904514b5630f8486a5670194131525da0fa0cc4881525b84ea040c1315251878e0aca926d2b7293148e612b82551ebf1a9419248f384de06ea478c8f111e61812514c26b04e209bc5144f598dda52e22d5c4cb0aea363c2d5886910853d5e2e38d5c867f0c1419f4f558cde181262fc5af18bd3d463aa87c49e9b02e42c384be9e8b02bc16b4f3b84f222d4a3085cd28053cbe2cf8717262250fc457823327e93cb613a80e103ad3c86364870a9e330ea41d38af49e2f3cbcab28e8e9e2b1a4c1854e5b866a385a6d6c35b08650a8615082a68a4320fc29048518a92524a150c851034a119c72d8dad1e2e123415095572a863c5409c8e3c9e2b182c01d8463102621640a88d6317520ca42b8825d0b96093c78a42a19b5a396c428860b1e322ea4194948b05413c660988dcd1cc50a860d284671e2e12346d68d631cb6017c428860b0076118c407883510262164406883f0b9638dc70b8137054214cc6e68e49002a134404a8571178a044c31785149e2f36b472d88510c163c5c752813717520ca4a458e429e2f396caa18e429e2b1bb477281d115b90a8671e85490541398e09c81371d411d0e2bc87430f0937362e785cd1b8f1a7c2984dad9ac6396c0d284670b9e17340d18dad0d3e14c400a805f1b6136b672d88510c1600ec231880f0efa371c6d684e90c6218cc1e18ec11b1a390a6d6cdc70346054429e8e5b10a2182c01d8463101a497c33c8d63034a36b46e68f3509a6183c3fd86531e4a18dca634dc78346396c42881a51ac6119c2e58f151e2e15247a08dad1b8e123479884d31cc634242df8b569e2f069423385cb0b9e123468b4f1582a2399e2ce853c9cb7054478a8e5b0b3a14f42e785cd0d3e14c400a8f171b3206b47608e671c853c5e2e6869f0b9e14c400a81b1035e36047338d789cb73c5472d85331e9a06bc6cd4e5b9e2a069423384930b96173c78b81af1cb6364a78bcd99035a3b0473c8e429e2b0544127825d039e069423384930b962b72428c1a508ce09742e5824f1dfa3c540a88f1710a2362a78bc6d71c4d3c560c58e269e271a843664f0fa59e057a75acda903fa3922743c61306ca0a4244bc60f1051212e42588969cf3184c1af82909cdf183c9698e6d8bf2194a6d6c03d1b59399e309835f249139661ad83d49c9f39240ff8e209baf385c1988e209b5b017c75a4d639cde399c72c8dd70c16393c0d285cb0b9e118c40988771ac639c46d68e6d1cb7152468b4dad8b9e173422d92b30a6636b26bec5330e09358e72785cb0b9e345c2ce8dd7034a182c23188170f4a054472785cb0b9e17342a48e6d08b64acc72d8545026e1a7c2988015003a358c6be8e6317520ca4aaf8e0e9cc748340aa86c918f135f609b8159034606bc04b8d7c9ac716740a885cb049e095c6b14e4f834a119c2464ddd804600540724dd7807639626d6ce5b1e9e39e26b1cdad045207f45ab4b538a922d4a3c3c1370d26496c7a746d78c261ef22eec033298906960d2860b0e1d06962ee8d63094a062c01985cf0ba21c3c22788b3102e1e947879337034a377436b86130a66398c73881af0f0d1b5e0d28ddd0e1e113c2ee8d631166204c43b8f131bc50696387844f0bba358c459881310ee12940c58e870dae393c6eb8de31e9e06926ebc70f0bba358c252818b1d0e398c0d78ba90652375a36bc4a50dae0d4c6ebd33d09491b5e28b84a5031605442a041a5889e) (ReplayFast.packedGroup 6 0x19dc33582fa995b5a3465683ad077e3272b57c1790a8932b665683a519c155c63178d2295cf452c15d90da959b55c45534a9395262b345738ce8959b0efc1e18accad5b156c29d50dd85764372b55c4d709a240cab54c55b0a612b9e1de8ae6ad4f005400e8096943b287447b85691419584eb099276ad4b005c00f8096a5ab018496a56a38386098ab50cbdd17aa15a454a5211a0c2485c2669210ad3f4bcc271569d837a1eae3d58442ad3709442cb505989964162b4cc58d03e55a5e80381fb20ed402e80684c520155a567ff82db219d5a4e306845c981318bc604569184f2073ab47c3bf15e959fe13e81d69f3b59fc7ce565bacb633e2b46cbb317920ea45d3568b97662f241e08a90a6eb4dd4b2e4f7580724a6a7b2cf7505763d92b44cb7f15120f045c34cbf9f8a456415e91ae96772cec65f568797662e0420c8b00acb34e149bad3752cb152ee05394baad0b3d8cb41c2db1f215a0680a82bd1ffd59fe8a782bd21b959f692093209f3f3e7c1e94bb58c1a4542549ca93179e0f045da567b877e0eb45fc5679806a5502b3bc3751f3f0dfc1b94f8facee3e7c7c782bb1f2559deb3b82bf0572437ab3bd0d3057a445a310c621254159d631082f3254159ce01a929a87470af41d14fbd8d221a4c7de56719f2a449c15e90d4acdf05e40e74f199e323422b36ccd9077a2b5a8add1cf22b60af47e3566b87a60d0cadd5669acc63e62b33d15d23a60af47e45665a1e20af48675663a2860af486c5661a0fa06b4889565fa4820752958c461006a4ac2b24c03b25352ce659c8b43181a103465d5629ac9258a259ccb390832100c6014b39962a100459c4c0784de0f04b2e4b3d980e2c842008b3cac13005c01280eca44f09bc56e4f19a44e348a65cc26f11ed2b0e78c8cb907822b0a4d2d609134959763b7844aacb733d42b48ad0ac4f1b4cb1356358aca4ba255fc3a907822afab04d63507825822b2cc76f0d09595e270812eacab06bc85156538ede1a04b28d3752709301e20c8403180d593e06c80df248559361248259025d47de0658c348aa31b4c2a851dda3ee134426391dca3ef47dc26291e4ac97115c247564984de09ac5434b3bac92101420e8b3aac9333542018b76ac8f05342a0562d8e2e07742d18578a75b4eb43994cd7a84a170265ccf1919712de60f5962c934b269447e4b3f96f2101420e8b3e96f32de42018cd6ac0309ec3a69272a4a7105c9299600a38713348e155ebabb257aab22c25104b202f492052538b4a494a9d7c0c5275d590e06285072085508e037942280b3016415253d982fe08ba962c17f047148ee2e386d32589102e91d93d8881310242058b4ca72b16c49ca56418f4a2202628c0f701ea3142b1fd22925d1512e156944aac7b09ec9c5521d84de099c51a51d1a39e1bcc8e8521ba396487437a921aac7705c497d559fab3e49cab1cc5b31d51575e3ad95d71ea958de0a1853aa18b3f8486291caab9b1d543ad95ccac6b58241d488e4934b275c1d389a4ac671dbc22356318eda111a65fcb47197e104467d562f8c3e122ab16c52d0b3558ae3508322abbb041c27e4cf78eda33da7fcc03100663fe2ac0c76d2b0143160d690c499ff4f6c9744cc18c3e120a5a4ccff169210446604ca78312061c6535229abce57724bcc979245204741e088e092f325e44eb83bb11d10ffe1ff8415082e2d02b14cad104ce2d1aaf2c6a12bc9589e36a8cb6a7bf09ac20a93df2c01589605680ab04c5588e0328486ac43191416a561f860a501aab5d53f2ad5587605b8262abff4904aff802cac37081c07656198a7a151434f86ccac2f116c29d56158022006c07655e5abca1502b09c19f2bca0e62b08c5b30b25583e2dd9476ac1b167c988560ba8aa48ee91d9368abd316d4af4560991d20ebc4c956078b3a150ab02ce110919580e9f58831100d58061358415088d57fe0b281cc8377055420a8267088e200c40387a90f6606eaafec3b3023957ee1248562a68b0e541c9819b25411e4e9a28792abf3149c2b140f3850a03caafbc52b0952164aafac043030557ce31d8652847316fc11741bb847206ea9f0c3db0822076c9f055f18c761952aebc4712bad3d563398f54abdf05443578540abdb2c8420e8c42abd7579c30255e98a564c0aa95c3572a55579e22d84570abd5796146845b0d5618124adc95912b61812af1c315072957860c983c925e9577e3558540abbb196c2b255db86061ab2aecc52725b9575e293855eabab149c93b55d384f6176aae8c1952849573e05982d4ab9b166c1288566ab971c5c0ee8731275b4eb410155c78eca106c13792532b8d4efe0c493beab931fcc3dc55c788360f04451473d9136220c35a873cab8b107458f55c391064c42ae0c74d0eb65662adfc0c5162956f6188927eab77067c1cc55b98392125aadbc74d0eb61c12adac4e10cad1cf6397873d0df956ce12385968f4f1e9c0de55b18b72174aad7c2510731155636985549133220c44c55ad8fd60df2ad5d3cd262156a61b88317085d569e09f81a0ab4b052413155a38f5606e2929d253100156860cf8396ab3f09242b2559d849249caab8d571187955f60a4957cab3709ac20e88a2ab331b14382485f90be2002acbc5bf272556560ee93e92621564e0aa81b8ab230f7c1b842398472080a9a2c7eb2689563e916845cab1b))))) (q (q (q (ReplayFast.packedGroup 6 0x341a6e0c24b0baa49cc3ba85b91b2f17242e28d971a22341c0838dbb8a16299a6cbc5c51a39350e2e28d1b0b8a285c2e48d470b8e354c22d80b11d9a575c27d850104b202d46a18d898c7e12fa6a1d6f525021d6c37084fb111f12ac302486989f613f43ad885784b2159a429c4fb09fa1d549de45958b2616543aa93fa908307c49dd48379e561314782481fab9a13ea2c3c71f0e461812253c66b0f891286083850088d71d6c27a8566827b00e4232412785d6560a04dc13d0986367c30485c90b8a11ac27084df0a8a010c04d8efb1e463d2c22e8f0b101a204c089925f10d612842d4809d29f5026e30485c926ca049c7778eff10a6215c92f883710d2129c28788411d02044c04d446b827a130c6cf8609111e161c40f846a911f04f42618d9f0c12223c77d8dcb1e16045c6cb951d1c81223e09e863f0986367c05885c9024e215c41b952f0a1911ae26186090b8a138c2d985b90b0e4d942358d1b1d9a3ba22c3cefb1b96161c791409b83ea026a412c5c90b8e350cb658d3e903f207c0934823883a4f4a31bc63f0c09144e1ab828e827b04f428945878072394c4118464827b367c058858709a6134426288250f9a3c9c32c8637111e04f4769488f8b92391caa94637907221640938636827b18244478d89027a3c8a6c4c03b1c5e50d46fb488f8c123a6c34983331e461bcc09386b910ab215444748258f9a370240dc6890ec118de31f8f228b0f367c30485c90cae19e42c345139c7618dc6dd80b10a2620cc92f8e291ca6377a289c0b10a26045c6c4951d1c49144e2e485130a1e19e426486550c7e3bba31bc0b11c9a18dc32c44a78b9217140538639094d18de2e485c50c6e18f431f86411dde3a0405384a7104a206c41a846b1dd239940758f5d8252125a732ce651ddd3b362e485c50b8e354c2388d469ccb172432b86790a1a144c26381131dfe554c766943b1cca11c46198d51081e333a732c5c719a630d42078d5e9c9b02c42e485c50cb218dc31f86411dde3a0405384a7104a20d438a85c901d6391e08994d30a2538ee7128e3b261636ea71dc0b11c7638a46844e3b8b92171432c863d0c7618fc77784c91a06341c27f939525cd38a62648ddf8f9a3bba6d3c33b29e935de41a88249ad71dc4b6b487d90b221f2420c5c50b51137623894d4824f171ca6740b18162184471240b19b3e39340588611024e1344723413d8b8e1bcc94c8462824f181c09340b19c9a367c30380b109a6049e9b286111c8102c67268d9f0c0e369c71d8f5d0a3a00bc01a803b1082211440d881308d6117426184c50c2217bc2f685e90b8635ac6bb8ddf1c5238bc030822101621374016813d024d38ee6cf8e4d1b4e17a430386111c76399471784c51c824d962e386f308ba4a66a9b856a9b4f18446d345878b0e1432729c5c90b8a394a726c6111c993d7623193650a393c2e2e4850f0b0f204422e4127807a4a6427b80b10b0e098c09380e68a3b1a442e285c70a39207e42c881e815702ac05887c488d717242e3846a9ca7028c2504d9f9b3e3c2a6ecc1430059367e7298dd92a3a367a6ecc5c92e0a4c2c6ec84d30a1e20d440794131eb95c1608b930b1bb15c0e34c830aae03020c97a407b806201eaa72c61900a22034a72924b28414be63b985d68f2719ac97c942a826b04d409981370f253b1e7638d08adff10fc36f8760a6a302ec9a856f780d65bdaa3ad4750ba95bf613d85d4adf71b7438356f9818e56fab7bc627090d5bd63728564ade7116c2949334a83b0f9ca0e56f1975a01d45634d339a6616942cf8b709a6734bc69985a316bd5bbe35386a30ec15bb637087610d4e159a531cad714c601d45df56eb8a2a204641b8810add31a7434d8760a89709c43b6944b08955b9e134842501860812afbc71f2bed5b9613896e3883611229b3c16b02fa4cd2760c0ff26cd3afe7608ebf04c55b8636d86d90c095b7e3208f44adbb19842848684823f09c408f56db8da615a437f56d987924e92b6bc6dd0e095b5623892812da70964280545d84e201d408fd45d023d15560c485690aa95b462389436ad9f3b0c08e4081804a12fa03fc6dd0ac90006040800100fd557e1b2955ead9b109ca1d56cb8ee6174ab64c17b01c608bab63cc0d077e3092b62c48319825b0e3118760ad8305bc0b18441266a098c0f193c8ad7f0a2417a4dc78a8a371c29e406580ca1212b5ec271089107360c981ccad7717ec2f68652855b0ab422256b9ad6e2fbc6068417184d5adeb5b8c63083631eab5bc4130842338a9d0c6612cb104869d0812080b7025402d80610a012fae16b82f486572fac1958bf4ad6b018404a558784d210940619594a85f105c3b4949728854e1632384b8911318f432942e7833e4f6c93b95832b0d08d60c983d484671004163876f0cc608cc1738235047650ba119c7d90fae1fcc3ff83dd04664e1233fc2a10019058613d945882b70584002815a89e3126c33087670b3e1c5c33f88890ffa20c42bd823b09e12ef62028afc97572bfc5de841117555ace13c817128c6089aa86c60b2a1901de0198076a43b09b490e55f98dc257e296cc35325b133de3b58cf6abc71b8caf144f38cca13cab58c035282157a638f95e8abb31b84aec55a18dd25682ac1c6272b0551ee0cc947aa4cb115c9325317850a4c5a1c5c44107154f1ea0593c6ad1b) (ReplayFast.packedGroup 6 0x142c27cc4711a3511ae285846b0a4a1652235c50b1b7611ac12984f9281a3502235c4a90966142c04086ad08d61a7433986818bde1962339c637010111ae28580810b8614942cb825104aa11acb74860f0a16140423886ad096611646dd8dc08a1736ec2e38d5f0d0236ec2e38a0d141e17146a980810e72356c339850b2bee12a43078f5527f61f32285cdbb0b8e1ce46ad8d310a1629d40838d111b76171c39c85c51aa60204429c4b30e8b183c32846738b8a171c6a986730e8a12a4698850b1a2e29d423984a08e8b17142e38d5317aa214a39cc6811b76171c5068a0f0b8a354c040860f0e722dccaf481e70f9a35b43a285f1010238ee30786589adb19ac2e3824b17aa14023e6c5870c0a12cc2cc4745a7864f1a39cc0810c1e1a046dd85c70f9a1ce43a285c7141a283c2e28d531dc2169469893530952094c42985990b0e2f562398d168e8b07d421747398b8e02046dd85c51aa619ac0fa87450c1e1a045068a0f0e724e2425994d70c091a066dd85c70b8a354c2da8d5f16e61a043e6c42518691a060408dbb0b8e17146a985b50d022dcc2d98d311abe16743578741047a1cec39888af0f6651e453a81070f991d162e38b731abe17146a985c30d861a6cb748c89251e108c2168d6c8d0336ec2e385c51aa616cc6988d5f0102167435787410e76356c285872d14ea22b408388851a222f543408f570d8a4a5a340c7450e7618bc3404dbb8ba636ec2d685b914e536ee71d81130ba6167493993570492092c34385ad0b7236ea71dc5d30102171429985ad0f5e4e0c2388a669c5f17142e38cf307822bba714c1f10e4e0fda712c8b110121122223d497088d1f3633587c50c1e136c3e64dd39a1229a42858d229b3f1d4c2ac8d549a83097c12c85c30ec2350422b847b08e202044f3860f0b0d35062b3858b09f534463e2809b0cd657c2356c67308f6140231bc4590c1e18da23ed6e90d3e1a6c12d85628137183c040c08108fa1ab404d847d01021d2c2d694250492175264bc74d0e965b5241bc5f30bee11ec6fb40b18b5a175204dc47d0102026c3a285c9046e171c0588ced0b5a174c4c58d450eea2dac6888d40816311f404080b118be16b42e994010e3f1dd494b46ad8b5a174a23ecdd308fa02040588d9f0b8e20dc38f845708e211d42398a0d0b0e14ec2a08d550b3a16d40a88d5f16e6325c25984b50c0a389435696e11aba1ad46448181289138962e38a0d02a21d0411e82370e76050401681811912108c9d64c978b8e283411b88410f8a334c3ad8f552bb64f8238fc8371ba6020438f84b527c91c7e04080b108fa374c24785c70f5e283c50685411c521c7c29d85b31a6200fc712850125861d6c6ad86ad0a16050464b8a749c4b00fc2e38a0d141e3892714c03f1eaa13ec28084b51c4b041c0879429012120de6e9847d010202c42e185c708b620dc2478525141a14b42958f5509f6140425a858d0afe092c12f8c7f0a8920de22d8dd308fa020404d80b10b8e11c42398a0d0b0e14ac7aa860509661f1412985990b6620dc6984ddf83d600b26e9c5c90b8e34fc040809b0a4a14ec2d98d2d1e0a20dc26994cb1ba511f62e4847d1a2512be257961088fb020423e85251bbd37de7aa84fb0a0212cc12c96f50c09377e2e38d16908b12cc32c447d8b8e11f468b451d84a209647a8859a88fb02043d7847d0eb61d5427a94730ac511f60408ddf04b21f1425a81990f5e11f422b809b1b3e3d0c28e88451026026c6cf8f0513ce1834231802f0059377e3d7847b08ae020405885630ea61b846aa87c51b9712cc6e0c9e70c09355612984f70b351ebe2b0855f04b21d6c28040818b8a020450b85c91a8e171c6a98a190f5e02c46aa8ecd2bae5b4c2b04d55810235262e28d1a9a6709d40eb408181021ebc53985b90a7529ce2e385c51ab233cc38a8d3314e5208ea2c86dd2bf502063d787410b92171411b873b0102158c96e82490baa51642ce85bb104633bc5b68aeb1a9635341e0841d1a874f3c22348238102208c3d78563049249cc3ba874d04b202c4697d2970f89208e3d78563049253b2040c74b0eb61b742e9938326ae49cc2ce824b04f602043e285b9104502063d7874b24e609242b084570ba61b9437080b10b7218fc04048238b92171411e82370e7633bc5b68a6f1a562bac6a58d4d07821074a3c929d088d020604086048f5f17142e388231ab2350c2e385c5104633cc04d8745046e1ebc3ba8d550e2a2dc4688c41d2ca529ce2e385c50e2a2dc420e8741046e4f4a3d7c5c70b8a33cc2e9938326ae16745398b71083a34443d78801273934462e285c7047a51e4ad88d2e9047344424684710b9217146a685c91a22026c6a1848d08e2171438a8b6d19de1d1411b841d104634acad887752ca63522411c5c91a22350c24684710b8a1c545b68cef083a208c13e8a6f047a1cec06285a51889208e2e484710b8a1c545b68cef0e8208dc2ea859d1046353268ec5c90b8a171c124824b262634f423986730a0134466a180b11b8234742dc85d30baa1d2c3a6824908b617242e285c71a2a34444f185270aca1f1423d888e9a3b350c6e0845b016217242e285c71b961d343ba8d1d1a2a34444f1852709fe140423d86369b97350c2e9938326ae16746ddc5c5047a1cec66e8d211a0e2d54533841d018a311268ecd1d1b76)) (q (ReplayFast.packedGroup 6 0x10fc0cb95a50e731b7c1ca450ba7de089a16cce2305b23a54587873b1d5e0de4285843d087e1ce45d18b7d058e20da39dd30b05b23a549268def0e760d5c765850b049a09546dc822703f620941ec8837a95e39fa412cb0f087a10fc57e829b1669207e19881fb164d1cee22082f924da0a3c95142d985b25274757450b8e76142ca4e8e948a17142c587843d0882209440f8b8c904b209439d8b0f08820c1478182bd171e2e245bd835708023b2a412cb0f087e11045c5881f857a3c0a39dcb0f087e110475782d91d2a0de45c58739961e0aec78142d9961e10f421f8dab05b236d46e88ef71dda3c246f78455027200dc19d84f90a1754746c344f9850201440d6937889eb09bc1388a2e87df064c21f86e92b421d841cc83c507de48e2060ce49018254746cd40c189ea3c040608e49031600cc285800d1e6e0af494a81a50bd213e46d18f2889eb0034780873b2826203c3be860b0a1613a494f863302264d72060cf371b9e045c127806f04c204bc12b8e4929d608a40c580330a1613d400685cf0ba23c04227873b0c16504c94f880d102e0af43ca8e710e724cdc24888cb146e03043bc473b9e6e134c39d8dce8f9b547409747af850602843bc4741930a01f239ec5cb0b9e174469f473b8b9a174426184c525563ca239cc0cf2982028c74595651e511cb66d7853a8bab139c2a48d0e8b634d1c230450b8b9e174402880531b3913e626284e7060e4a1c44a44f5827204dc75395571e8111ae3b483b51146200c39e8800847b00ec83842378dba157a0f5c6c50d7e1812058c36706b6074204dc34f24fd020604d846b01021abc3a085c90b8a08f411b873b0b8e02c469e8cef03d6353427a927328b21d2c6a5859d19de1abc38a853324ee2db496e84f90e7113d613b8b6d04fa29bc2ce841d096616e40628d2a83d7172423585c5013633bc04086af0e8208dc39d96fd1316174c5758b6d0ee6352c3e68d4c81630204307809b0a1611ac2e485c709ea02c40f5824904f616c45b5931316a116c6292809b08d6020435787410b9208dc39d85c719da3514574841d0b5a20941e087ae89eb026c04084f50d3a1a7c2d695b30ba9142e2d8898a89eb026c23585c90b8e07ac27a8525140113d6040809b03d6116c05882470b5a13d20f5c0b1048e16b42cb87490ba5026e04d846b0b9217146a38a07140a171c69f8837108a11dc2c384790102149424b81eb15da5764046872d048307bc6ef41eb8b8e17242358d3f108a17146a38525106e11e42858b6f140e281411b873b092e09040f781f103d6333c016803f011614f4538859d0b6634b49d78d508483171c2e4846b1a7e21142e28d47048257e4292809b140e281441b84770b0e0204396c6370b3509062e4846b0b8e34fc42285c51a8e149493b8cb3103e026c5038a05106e11dc2c3850b16de02043578741046e090439d82510b2e166c2ce84971aa201bc39688ab0f5206e40aa8c830d8618da422c5c908d6344a41bc5c908d61234689481f87562f423a2c1950b3309cc0e7450b88d617242e28d470b8e34fc2cc850b199d16662e4846b19e2354404086af0e8208dc39d84050b2b3894397450b8e4e4ce227ac5870c6e1662259d3e90e6111ae04d846b0e9612ccaf38595106e325c3a284f50e9a1d242928dcb0a1512ce2ca846b103e026c23584b30b2a2114a0044b38136171c3a28a0d141e165427a846b0e9a1d2404085330a1612cc3028d1708e6123240fc5b328091f361e0841d0f5f558cb1847458b2a317c2358775010216b442994008e731074339471f8b725bf22cac46b0b8a171c2ca8d53192e346a2cac5c50b8e165468a85950102183c2e385c51412282c23584f50e9a29cca7685b91a3a223ca3a45958102183c2358c970b8a278c3a595e709ea1d342ca85b928ea1754255824b0d5a18122cac46b192e1dd43a68d971a5d14762dc93b489f313e41e083a9158113e656783af193d13d623584f50ee6147404086a10e961abc3a085c5046e1cec2e384f91ab233cc6ab85952dfa167438f867307360ea49db8cb48e3f17142e383fd083a10145b8923119a119ce39893cd2c6116562e385c51aae33cc5778e2f0b2a171c2e28d59010208dc12086c30e2a321c5b89443092e0554a1188028b2b171c2e28d1489f311ac27a877501021a7c3a58563049217542fc80810b721d1227ac51d0b8a11ac3a5874d01021a7c2e38d5309f213d228ec0810d3e11ac3a687490a1612a428e946b0b2e4c0c12885eb0e3e020436185c72bf2357c6988b7319121694211842d1dc1147623587490e9a020434f850b095216742d685b50d861afc28e93a92bb2325c6848d2701021abc39d8ab919be2d5c9298c788a3b1d0411e82370b8e357c6988b731912357421192f1115e1ecc8fb82048a1713ec6aa87c489eb215c280446b810236ec285846b0d3e1a6c27a886908e2352428e856289eb0204235869f0a16170c23e84f50f5d11ae040860f0a1611ac3398dbb0b86165429287af08e2279a339c45b08b2115c40f45959eaa20dc6fb85870c0a12cc3e2825f1b3e1d82235c46b0a1636ec04085c50a6613e43d7446b8a1636ec04085c50b8611ac50b85950ce611ec27a847d0c6d19ce6dd846b0b8a123468d45959b7617142358a171432142c040809b0b2a21a427d869f1ea916566dd846b0b8a) (q (ReplayFast.packedGroup 6 0x1ec41a086cd13d2519c1e4891502aa23aa1a0c341126e1f9c4898803119a54a44f48a5313d5244e22b845b1c2a278403a88eb0792512c4f648e98bda006492448c98cc619844b58ddf13e121d63a987490e11016630e805890c726a470a8a148fe7115c22c95dc8f63276c4e887b1122637443d889130b761ec44898c9110d11ec64ea89c112ce10ec3d8886313ae264c3b289c313a2232447488750fe651544a848e98b8a17244e68c5f138d232646482650f6253b44e848c993aa116c22c89ad108227340ee886313ae1d944c989c112ce10ec3d889c30b8a1d1c4e888c90f6e37bc4e481890e3e23a26f7c1851cfd275622c845b0e3237ba4e1c9c112ce115c22c865d0cca13ec4e3486390c62742464c9c112ce115c22c80f501fe3a2446448638f6207d4417c7730b7258f472347b190d2274474589c7105e1ec446485ad28ed1ec622d845913a221a474589c7105e21044d689c112ce03fc4e185a504d2031428387b0905f27344e185a51382259c24d889d10c620bc9f585070a0a232452989d49d17115c22c8dd89d1357744e349c1ad760bdc4e04b8997122892740c387056d39fe22b845b0ac126be22c845b135e21044f24e7388ae116c0c381891ce32684732ce15141d394e0b9853c9c9b138c32a4e2f8bfe17b422d853d1c5e14ea724d3072c95391e015801908b614f429d86c90305390650c89b90822572a5c4c9210b4628623d8c7b1018a2e224c9c45708b61b5436989931c2a272271fd3f3004e006422c80e509c538be0bf86cc9c47115c22d8e07832a1582701c6dd2bcd270622b8e0309222702701c021003202546fbc4570919377e33b8dde9bdf26b438b88411399377e22b84590222140a6ecc66b09f537469f996ba9b9f04449334dcb86221ce26e4c3c927f93706ac883749b7709cca1e4db9883a10221ffc40907fe52a26dac015002608440f94da39b46420419990709b470cc419e91049b3f136c3e24d9d902214426cdd57f07d24b326cbc31107a9365631186e91cc1361e31186dd1cc135b62c087289ab7162c2a14d598cd64b525d2c3b307422e9231dc63b0c7a1d826abc3bb1731355623b86e92c2528f620c8a3c971718fc6a6860f0d3e2e2c29e4d51a3ba47ec8ef84d7208535365b58d4b89b615125a4d26910a52cf659e8b489a93079c3944d47986235160a692769a831d6c3a6870c896f042c25b4d3da2961bd48a64d2f84e65b040e84d2b8882042405c82629a3b188c36e848a9a2b134c09e4d11843e57d2687c48b0be2130267ec6df073133ce2e0857f0a812de65bc85c099e3137ca654cef8a0e33c2676c45708ee57543024bd18a0e2f42668c03b08c914be22b8477033214ba667c60d0c164762297c5630a5e1812666d00309a6443a65ac0390c161864a984c6fa22e1bcc88c4c6ba3f213148fa47e198d61f8234fc69f0c6d31ae26284cd20c11f8690b84d320b90b2e1ec87e1059512de25b87c498d304dc78747a78ad206243d3855498cf19acb1744f1820e129a160c08f15622e6417b8c6f058232d408e83d50c5e0f0c8e9856918da31a413e94ed27525b446328c7318d6319c28284f085830a6417b8c550582047465ad4f918d90b060478ab117320eac0378c6f0c5e0b02659c3ad18a9327e0f596d6990f064cac44c83a696056a623cb81149201d45514c318dd256ea602ce0728252fde23884a097ab0d7c1a9927e976b01445da485390a64cda5dac2b91ce52e8eb7c8a488c97191c2c284be85ab02ec32582d4971f16149c24b8d8dbe5b62090c2710832030c0904b8983b610441024b118b46565240fd2db0d991026a5183ff08122cda27cc2d9161e096c12f824d04aa113c71f94af1d122e3401c80a11712380c40f832917463a8c09b8b1106ae3afc27c8b8e96232e8c7518b891c062e3405f94af1d1210f412682551dba089c16d81fb07b22c425d1cb89174638fa40fcb891c7e207c7518ba39b6a395c2a0481fa9423b74a578e8907b22e247018b8d017e10f412682551dba089c40f4b899c7e546c5c68e3f295e3a24a8b8edd05b6374475183d9161e096c21e825f049a095421f835d17112e3ea8e8d94971b38fc9858dc89717136c32c4b8997ee0de475f4885900a2214b6e4b7b8cfe5ba25b8c5cf27d92dbe352832696db1424b2c4b6b8a8a500c2a04b51899a117a59ac2f125412c9e2ae848a95fb0f841934af9807e3762577c24d04b6073a575c25107ed1fb63b481dd0b4631123edc6e3072e0e6418a83d48fb30ae415e86fe8f931d9c9b443dd8c1653a211fc29b047d0b9615982b10be2549a11fc40f0e320b1c172823b047e0f74a29837c85a30b44059961c85cb103c163871905ca1f6c3ec87eb0fe6506c1be42c1a89e0b043e487ec91df1b7c38648ed91de23b40164ae984de311a569c13b2e052b3e567936122792b3e26484d322552b06ad382629573134c2668f1c8d0317f43404a7394e640bc81984c5206129ce53991b7099246d2539c4d3238529c6269803908ca29be96380cc9403146c27149e393c630c42028c0493c7106c2008ccc8287579c2b18263028651a24c5c60b176926161df8ad291972be41de8cfc912b126c797488fa3da47e427391f48ca317f42f7865090d317ec2f6865090af0a2cb5f4853a4ee48fa422d3db2b06568241bc4410eea209633687608e77) (ReplayFast.packedGroup 6 0x209641287ef0b721ec420e89ff144e1dcc4b09383018a235a412c7ef030a08f40158021004e00641bd8917128213342dc85ad13fa27fc4fa897b0d5e14e4364897d12c60554476827b0f6237244cc839d1049258e22b845b12c525ee2d685b90a471ec40fa852292c742b42a490b092c3116c4b08549201d258622b90089283115c22d894092a3115c22c845b143221042d989b913f22894208837b122e13344a0d1e10a92476a497c08f2c95245e22b845b207e1524822490d9cee5af2462d307091d1fbe22b848d13d11fa60fa85c086f7115c22c845b23d215248f94185830a380c22b845b0ac2579c124874b24e628820c2c23d11c2579c367845708b638547018e230ac209244d2818511520dec3f487ff0fde096422c875b0a0609443a9859b11f62864503890d1242099c0ee88c5296625ca486c5ff005611642df944713f20c8c24d90fc921316e42dd891691c3579c3a5845708b656742b048c59e8e2702461c49b113922a622b845b0ac20924af3874b1c2a26842ed938326ae16e44d188c5121a26644d493c10f3627044b1487984f6176c434485d88b2116c99388431366210450548498ed21112421c26b03ba080a412c59d0f5a22ac45887eb1012501cacd87e5941e1f7e2dd891a8f5b1c5c3b487308e8716ec512454f8bfe17b42fd85f511e2282c50a8717285d08f611e8329086615362df896a847b08f43f282230b3a15342a783590e860ff40a885fb0bea05e42f685ff11e2246c3d6870b14251eb6133859d141e16b45058a1503ba1c5c3b293ac8e871f9411e82230b3a15342a7817906b20d34701845708b638543a187df134a4644811869100724a6c379918e8e87380c22b845b1c2a26948c5454f805600640c18e23130115361fe85ff0056006422c845b104a0d346f28909064a21044c1884303ba171c0a8897b2c96023c461826912a2080c3d6854f0f0a15343a14843886a10ec4e089608e87115c22d91388a9f21742e385490a9e1d0a412c4570fbe152487d47e5847a4c52223c0c3188908f61fe859d0bfe00ac2f6845908b61abc29c88250d9a263411e8323064a21044c187170fca0e6c1e488e10f621da413784468fcb1b7c2f685fb2a16194a11ec7e5047920961ad834f04791f962ff85ed08b60d6c3668e0313021f942a49100847b43e43ef823d20e2116487a900121fa38049678b508fcb115c87d47df88b64402301d01105b643ba2d5c4e101d9148e2ce845b122e27d44ff854104d607749ce81511ced0a1699984572276116489f82850bda17ec32986590b72450474584e7140d13e612b8760889b17fc2f686cc850b0a1437685ff1d06271c99980270bf6116422d913f228e4524265813b0d3215d4291884910861f94413830d1cba0f5c16b90ee850b4ccc30184f9050a1134889834108b616ac1b0853c8b57116c08e853d039222a4723444dac2e0a1627c828526660d04013844d0bea115c22c845b0b562094898913f228e44ec8a6813b0c1a1f7c35c8377111a4b8486d861d0f7e21e431c90ee904b1a6434992208b5716ac41248e988ae12344f648258c064ccc88945ab925e14e42d588e9104924be99991310c16452a474d333007644c2412c4f90b5604dc412835b023a10cc454d467130d20969998459226244fc8918825202207ec7879522904b0d0409494e7260d16ae999907c89f30c0c999893708b2116c898913f228e13e4891841f08420ccc92e85ab229a14e48a444f9a666180c8898329068200ac00c84f9104a453419a907d0392088c0c14825a666115c89d91310bda17ec29c907d2296182c30b9505101e1df4a9944f9a666116c8a38459227e390c89885ff0bda009c2fd84f9229223a42658d8f108614ec4138e5d25a643bc38087030ca650aca0e88248c074ccc3018ae7004217d415b83030682006422b89cd004217d415b839b0682006422b88a9276e1d2c6f98279011e49cc692460386060d04010801908ae24bc4e18603128227369978db0925f24bc4a049c986ce10ca4e3d33322611f7e30686930fbe2b4a4e1d33321b524be1cd830305320de449789af8dbe0e4a49bd333126d26b60bc854092ff07941f9495181ee25444bf8ddf12c1265e3f09211241613248294993898625ae2f685fb0cb10ffe6dc83fe92cf116c2dd853a92a716fc29d495181ea03fc46187f312fd24de2ff85ed0bf617d422b8459227e44ec8a084e712a613ec27e874d049649cc4ad491386b60d642a048e988b2116c89f8575228d2186188839307221d4c57546fd822e42221a0c3412c961bf4301891311d224dc8b582b910c2452a474c937057e0af48ae88e921b5244eb2589371f4a3f9c15d8f9b11d23f2237ec6fd26663e6a37ed64b08ae116c70a89e106824ccc4898951078a0f1c3d888eb13da09bc0c4876d0da6112c40187a9113623ccaf786fc92a3592c8898913926e0afc8a548e98bda4ae41af931490c317b422d91d325720d7c2a04341ac9623a44bd85ff0056116422d913f228e0d044cb832322060c144d785752292218489189e90b7610ca430d1030666497429c914c8683592c4748f9b12f60d043d883b1126d0d0622d88e906821abc2a0853b10c2254449b486192262184891434191d20d0449b891312a3270499890db057a452a489c97b082e27ba1a0c8e9229a444c4bd85ff0bda)))) (q (q (ReplayFast.packedGroup 6 0x3fc332837a88b303d446a876508ae116422d8ddf1382281c20e848f0b921ffc400888305ee286c24d84b3143221042d985931372502c3a9947f04a2159c3698a0e8967168c98840f59ce6039c22b80f506f6126c50d8e8b140e19944b989c1083a0f04ac5806f092227a2247c3c12b350dee3b282671ce6140c22b845908b60dec50c85b32816164c0ec82510ea61c442b3923b141d0dee3b282671ce6140c22b845b0b8a1c5c0ee82452aea21cc4d086d31cc903d607b80f506f50da60fa802700320da407680e50b721136a3b96ba86d317b42fd84590cb216e4271433f8c5e5b6a11ec45708b606240c3886281cf115c22d823d0ac2092407395e70e96176451280e708b608f471184570ac20924af3874b0bb223ec7018a210a76385429e922f02a21abc22c87530b2609442ff85ed0eca38bc5c486cd12420d9c13383f71c8108f6073845b047a0da422692f9124214ec29e86630d5e05444c38a2508460cfc5c48a190e2e123c3d988af0e69123e42187b0867f039c11e844d25f228941b489210cc6261c211845b0a7a054429d86af0bfe00ac22c884113720c9499789a1060a0f6c3fa87e7067e0e7c49e444d847a116c073853d02f2113429d436986d208f2202c66116d90da6073845b1ca508f6073823d141e0da4a328e2e86d3039c11e87b10bf617d42f685ff11e200ac00c845b123614ec29e8e470306284c1b4836106ce0f0450a841d220d08f6073823d1c8e10142b488e8880b37dc475423d81ce38bc07394650fdd039e07387ee830b574c11e40e7830a10145298027003216e40734405880a123a073c5bb01cd123e24785bb0b720614013801929f2039a247c5bb091e16e44fe448f891e12cc0c285690b72148a2a7c41d0fd9148e0158021004e006407388ed125e2772247c5230b7627a422b848f0a9e061401392848a9f148c0fa85bd0f69148e22b845b0ac20924af3874b030a009c93989e92a32123a259c7b1030a12cc29187df0442167443c85b5262a2604357854e8fbf2854507891b083a1da42fd85f50bda17fc25988f104de061448d80bf0b5a2c4450545238966283c2dd8523142912ce50784b3130205845098185017e167450a87df082e1ad41da876d08b2116c13593df0ce607640ee87110b36282a259c185017e167450781790cc616b498a85bb1426285450586af12361db40ee871704d6107425947e584e6089c3cdc25103a1061699981848a4717fc2f685fb0bea23c448d85231425198e22d879a830b06143f74503886a10ec4e0897289371984331837b940e377c4b941859bee06142dc89dc830b061420295d306f51016261886886f7140c11e85b913ba16b45298e8b13ca10144ef88cd093603141bd45038b7221a21bdc45708b2116c82b854920b508f622b8a531189061611e81850a0624241bd47b58b7e2482281c7ef1c4600ac01080270032140c2dc88ec8a0722a42dc826708ae579c3ad845908b6158412c850304a21d4c2cd843904921d2c70189fd13ea27c44ff85c503ba1d9438b85db270627ec46788c901ee55d20c2c457047a579c22c845b0ac209443a9859b030a130c3f287e90f691f96470823c8f6b388c47d845708b6158412895e70ea622a470183030b3a17fc2f687b5124228943f286cd130e1504182822307ee26e23f2c5ff0bda17ec2fa817f262a256c3d886af2b8d1ed67018a20880b16ec48a423d847a10145098a0f142a1d941fe85bb0b7216b448d89f3141625544688269018a2c42202c23d142a0ff42ce8a0f0b761dcc41785ad123627cc505897b03ba280c24d93b1113a28444338a530f6a51e4468423d8f62101448d823d142628540c2859d0fca282c2d68a0e8fcb1074135876d06061f94acd839b0dee0ed4ae5898102a20daa3f2c41d2b55148e20e876d0b3a0f04507959b0b5a2004ae18a0a847b101448d81850b3a1ec450a83030bfe17b42fd85f5083a08f44c0852313364cbc478815528864a7442e45238ed2107422c845b060a0e744d9959b1082201c4008a0b0f66220c38b8843066a1cc211ec41d08b61b242a0836d02a20e6c42e929d2b3506160c28523047a1f92202c5bb141d08f62918825047a0dee49085bf13f108f611e8523104a0dec49084050bfe17b42fd85f51442289443c89870842256a43cc17f0d924c52202c56911f628940b98273044e07944dc84050f6120962dc85bb10f223642b48925122a53e4724479b8d9226b2291c8d7104a1e6c11e8917128200e41bd845f102e1e944a885690dda16742dc85ad13fe27d43b281dd12c614e429148d792a220943cd856912c225b446b88fe92db130c43c49618b72235c4ff4951904a1e6c11e895112c217fc2f685fb0bea032c4ad437b86f6245c266894092a325440ee856911f61bb42ce845708b628943b2896d122e250401c845f102e1e944b1853902f2261c35a91ff0a9247ba4b1c7170bfe17b498a89630d5e1b343988329115e05743fe81390af125b62ff85ed0bf617d4212895a8f37061411e8a0f142a16e44f9879b11a2255652988688f372554508879b278227044b6495592aa25f42dc89f292ab10944aa497d9d16590c5014825830a08f422c87ef104a284c3b985b90b5a27cc50a8a0b11ae25ec501849b2762410450880c514a623424bdcddf27063a2c4b688d10f36284246bc41d0f61) (q (ReplayFast.packedGroup 6 0x3d41f987e703ca2314458899d1096242a464c8c9123d22c646288c10ed20a3414583f3048e0fd43a4871103ca03d43da88cd27a61ccc13588b1120620241d28848919b1da42ce85d90ec62004441891f0e6623262d18a16918b1f9c4c887b500420a1c1448931053643523dac8c10e620a34145841b084a1ed44bf891091831cc4146828b13b223042008419137a25fc49348c18e620084143828b1286230414d89a70fce1e5c4de48c1850e0a2486a48bf8b8e171450448bd8ed25af49ce88bc9153020476b489d8eea4e32413c8272975226665c89ce90f3008417182f890e70a1c806486989422802398c9590e620084171890505f20084171960f05f5215e79686808ec70a341448449088a09bc1cd893b0ec623da398c95912ba215c0fa94c700420b8c1468287129e25343b4939d0e32201c3ff88010f661fc444183db0fe60be4a3b859d264e1cc40a883350d5e0dcc4a448638eea56c242bc95d051a0a2c1f981e510ae241242ec5db0b81215e42b841d129d215e146828b07e6079407a894f12ae2414425c5a3108309ac9e847e7851a0a2414583f507e61d4cad74797858e439a3b1c3a5263a267a328cae7222517d6146828918624c744d78a1c80430084328893a804319442fa876300421f9c5028959139e09c43cb82870512598c93747e78bea1fcc17b865111a500862fa87f305ee1944469865112b2273c42585f50ec61fcc144866d05160bd40788253049609643288a050a0e27dc01089cf04e225641468287100e20043cc88830fce23dc03a8857023602fc5118f8f2d0a59c4420859d04520d641e68cfd07a91f9e2fa87630fe60bdc3288a050a0e27dc0108959004a005c42e80e5123e030c3f3485d8bea1d8c3f982890cda0a2c17a82590ca2281428389f7251a00863f985f505120a2c32889cf04e219b417a82590496094c07882f7003e005c037809110ae16fc0b995970456074405f83fd0736008408d48578bea0a241458651139e256433682f501e2247c45b87978f2e2014425ca2310871da4b7248418ed24da49e889b701ea285a412c825105f0a1c8a14825850e0a2488782bb21b11fd687f910f065a41ea3f9c5ef0bfa194a3f7c17f04511fb6298853e8e8f0a34145948a8ca317d43288747020a215c3a6938c823f03dc08f47e984e259723dac94f13b2103c4d547478bea19443da83008cf719ec3a347b585120a2c336877505ea092c9c546518bea0a2414587b50ca11f9e14382890fbf5a047b1440584e210123dac66d05ea092c2ed47b1877a51723b1c1110cee215a2fac68112e217d42f785fd27e6194a39ac5bf02fe1512358c5a327a117d648389750bea10bc07a896f12ca1cd42d193d112ca09ac4b88b9f120d17d601280170ec61ac407285f52c111ac63b189070e6a251c3588763120e1cd44a382870bea25a406590048beb25c44b28763120e09ac39a85ef0bfa17d44ba865327a251dc2d7896e8ec717bc2fe86530d024fcc4b8474383ce280239ac94712ca106c4ba46d58b461eb2359c0971f1d1ac60fa8287004a005c46080e501864012331c28d050e05e41b845ff8b7214fa07ac1f101e917ee38c93d28beb09f43b145ed8ce20bd208fc76d023d05be00c827902de4f24a3480d7025d1726013870b0dbe0f322dec31b07f5159e00c81292d65001e34980070d71153601d860d25ad0d561fb83f30c920d52291c2bd21b5140eb6d884b0aa912ce17582fa8937349c5ab85a31a35116601d845888d71b6c314445b807604e422cd53b08c5115e12582532831113620b8b6886d317046e343419f7a3f0c34c8fe4855b410c8fd81fd215d03d6146828b0e4e0fea073ca29088500863cb8020804f1dc43824021900a110a00cc02701ce008400c8df7012a0d02013c02729f227a449788fb01ea068c01080191bee025a142c43503ba312a11ec6df072d06ee35986b12609024e8e39036805709bcb2e40278056257c013802b131a289c04988ff077608f42ff85ed0d9a039c22d87b10eda06ec13784131252359c0a887430a85024e013802b131a289c2ff85ed0d9a024c1dc89448127039c1a09333050a444a015c5ff0bda009c366802b0032024c156898712ce1132156c02701261ec43b4897906d217b42ff86cd055a23f40dd8457144106ee073802b0032116c0fa81bb0306581a22bc96712490ab63b480e708b2115c156957888af17fc2f685fb0bea115c22d86d30daa23c470a88e488b3039c137846a889b060c98a437b876e0f0c08e4093804e024c1b4c7b1082e106c4a5428588b607242a0409381261ec207ac0e70681024e01385ff0bda1b3404980f52c2e16cc4c989f881eb17fc2f680270d9a116c07a859d171205cc2a140f581ce28844c38a1906f60ed435a87ad113255e2049c5ed0bf6116c07a853a804f17b42fd845b012605e4013853d01eb16e432c4027812605e4073845b144a03d44908341126e15042128027011e27a2013c0e7050a24dc49080270032235407280c3208e0d3c81440f58a9a38ba049c96b012603d41b4892086f7115c22d86d30daa39c21b4c5bf1c5d024e07a80932d750616213940881271dd40498a5326ae22fa049c1850226039c010801901260d0207ac0f5144a0da44c989fe86d316e42268e3f2d7503d64c9836911f628844fc80f511aa11644b987f3140e) (ReplayFast.packedGroup 6 0xe49b9401f851a0a241e2931c802f21e401082e304660a7417d823f004a005c00f815506b60d642d58544803f0084171829d05f6007c0aa83c510f20b2414d8a53133d0b26119829d02aa0d6c1ac801f03460084146828705120a2c86790d120da3ffc87082c7006e542214ec879003e00841438289053a0a6c86983a51f1e023c4df429d803e0a34144931d02aa0a1c145829d04660ff401082c7131e269c21380f512162674425899082ab0084171823305f60be411f843281f35454385409f80420b8c14682890bee0a2c2fe401f803e008417182f901f20bea00fc01f00420b8c04f82f8803f008430082c7003e0b240aa88e3076e25da0aac3ab073e237a00fc017003e0a241438f8f0122008417182fb00420a1c14490d30536444c0148017047e294c0c185f520e6238c4bb81551215180600f82870516005c34380910d32027c14ec29d21c9027e01082e30c020bec04f83d48d3308cc010828d050e0a2414590cf21e2438c877829d053643941ac835b20de1e1c879468785120a2c14396651f211806219823289cb09bcb4e42c980420b8c14682890bee0a2c4d78391268a09443a983fb13760f0c473429d850e0a2414590cf057643c207cc0f9047e08cc21780f507ae0ca452984e50b8218044898289051a30c4010828705161264453911121ea439486991172212115409d869905920a7430593168c03007c14382890bee005c3008f8f012e1a2446996048c0308cc300802906b20d6c3f845fd87224d14128875307f517be1ac87f089cb14f41b3853a81f31a0411f8233085e03d430080290a6203e413c812d05120a346188233050e3e3c1ad85ee81f308fc119842f01ea180401485310b9e145c21e8a53051a0a1c272859d0a6a14cc1b885fd032a51c4092826303b2273c51180f9100e1ff49b18a168bfb0a241468601005214c461885ef9ad60f4a272c233085e03d42f784e50ee21b2436e854509461c22272c289051a30c41e9801f050e0094144801709ca1aca2f7d6af032a02c2272c497091a04a42388a00847f1804014801f004a17f400b82750f6a08fc04b809f0d0203842df84e3024a1234272817f0a7a08a4972858d0a621a1c26044e58bee007c95f82330c0200a42f7842b0d9a03d4a1e96a90a75027e3da81290fda1ed411f809f0f2e09d433c8113046618041468029004a0a24470822906b210ac1e683d701ea0ddc61885310d02280426184e50a2220cc41a92bb101e0a1c474845d11ca182c80a48e9851a0a1c89790f902761a6418748e58072117a470c5bf0d0123665878e7504c51fb63da823f0f2e08cc30080290bfa08240f2821103ce1ca4466835b1ad61fb23cbc01f04ea08cc1468029051226bc092849903421e5ca1e8f210855235e5878e4b057638623cbc2870512386c73a87478576003224cc6dd2a1508fe11f87b50f2e126411981c3079610ac4668757024a36ea24cc28d265e023c01084990536265224cc021050e0a2414590d3219e0b1c24c92e30e8d126624c89aa847f1ed4047828d051208fc98e8021050e0a2465689950536434a11fc68104661ed40e1843b084e0f14529839b0c0217f4070959703ce08fc39488578d121a2c27c423f8f2e1b3c4db8021144608fc4cf44f984aa13e221dc28d05120f3c21d88cc8f6b1ed442b964d2519215e119801f050e0a242fb88d71f1e238442b868101c2593447283cd06b635ac46c48e5851a0a2467e48e191ae215c144828d050e3e3c1e98c310bee007c46cc48b0921235e34093f313cd1f762f587dc91ab09c422546d5883a1b52424c41b1091230e2cf88c291a7041c6cf48d1961e2dea467c2b929c911f62e7847c919b531411948c98ee656c22dec1e90b79231e1e38dca918b188c59348c182922bf20c8c1912e0120de2e58836917f1384aa940af815e507225bc66f096d22f60408dfc9163020477948a58102364244cc0811e7121ce0408eb69083020471a48318102370a417c0811e7920960408f328ff30064171802126691fde21c95748fe358e42a247e78ed2494a3eec5f32bc91f261e095808ec70f04ac544f3874e51f221dc753073103e611983fd0ed21d8a04fc23307fa20941cd868127e6288c4e78849100e20bc9f98289050e59a441889e7011e23dc44c84c30d1204a4439811303ea008421d912d091a00e4305846708ca13cc40b8a050f2a2fdc9bb80cd117e283407c809f28291ed607086808f2f4fdc4ac4731820e1f122bdc28d0512061c0c4892d186224e224cc28d05120e6c1d289af131d08ce01082e305f208cc2ce849928ee1fca24cc7e70e6200844e789b7058e1fcc46084990466232434087e70f6a1cc401087690ec61ffc3eb87f127ce4ddc4d89455123112663da873100420a1c14587970d021f9c2f785fd0af6194a119c7e7093208cc2f785fd0ca61a042bdd3f3136d12663da873100420a1c1458796846708cc3da8287224908ce11985b30d0108ce39888c10f6a1f9c3e48021122224744878717058e4eac0ef82330ff21fdc3f889230ffa1f743ff857b27ce22f424c84f112311f263f387b511821cc401087c9139626d43b4960a8f931f9c3da88c10e62008438b81dd108226ac16394550ff21fdc3f887b30ffa1f7445296e70af61f24463849913a613c49f389c490831ed442088c08fcf1ed4460828d0516))) (q (ReplayFast.packedGroup 6 0xc02237cec51c560914261860b08ba20343bd89a11c7a373401181310a6e3784237859d0b96483422c81f52a323ad240fc98d1c4e26347218d791c1e1cac0068245098613a42be8c05246651ba395c9a5043e207c36486ed001a13a473a8245131a130c2ce825d0eba389c305845d101e1df431a86310afa19e439581510a7a555c1cc93f107991cae742800f0e55269610f881f0dda00342748e75048a26342618e271c86182c22e880d101e1dec3be86350afa2694742800f0a6e072401f8da91c7a04a44d0809100c238aa4d2c59d02a2269429e95571bad207e4d88e85103e26b4006821f131a183c4d989a5934a555c4d549b39e26375a4d8ce5f043d26b6006821f131a0ca41b083491d0a26ae12284c30b3a389c70b8e4f0c16117401d8c68935300ec641481f843e0d6c2ce860f054e054440f49a78b3a173c2e685d1092e371c03080231a1d269612284c30b3a37847138e3d1c9e04e44d1c03b294a057a4d0c54908dd16c608b85b0933b17342e789772a4a38f24b8c5cb0b9a126a395ced91b5110a63488693133a38f210fc98d133e00344b88e551c4e26847428429043e38843958e85134e0914261845d0546204c70b887706661aea214c98d001a39d44cf89a11d0a389c72a8971048a130c4d189a51c4226a40e48e430afa10a24d4c359008609743ae8de507320f324d2ce5513460ff44d249a78d1a1a446d78e3c934b167429d8e210eae172c12b95571b5e385c1fb85f919aa3d141ec8e1293471cac2518e209343389c72a8245098616740a885431326555c40688171c2e25dc95d87a5026e1a4c443830d03ea393c1eb842e933f167472a8e271b52003c0a888a10a862676aab8e169337008c298446d9402004c23649999b0a06bc76f49958c261a84a4d8322931b39e44c649938c1633424c7cd7f28263a5a4c6c59d130f53ac2a24979a4f200ec7164975835e06c46c0457d857a35e22bac00d0cfe154e4679412848b172c4ba857518fa263c1fe898d2aae145c2e68d350ba234b461585cf1a62195c12e824f0b8625e469d817f084e1c5c6738ccb0ed2077c4c9824515ca521c69c86d30aa6261c1e28cb11092063440188070ffe213c3fe947f0aae13b42be498784ba093c0e8455384ba172c3ae839b0752154a122c4350b96173469a87170ba234b42e78d3104ba170c3ae8189130e09bc12288a307360e9c2a9c395196109164018807109e1ff4122855309de15f24c9d55704c209742e585cf049e095c3ae86c906b634e41ca80b11eb22afc75f498f8b3a093c12b954f12f126362e589750aea31f42e68d350b3a097412782570eba17444bc817f045608a467392ab0a7e0d3c364835b1a720e5465883a91ae23aea2bac32912ea16744c6860f0aea25e4ab089950b96264c4c78cb0932b1d5c12b94c307f5264e12e875d0732264614c867e931f172c66583051c2d15d64bc85cd0b9e54942e895130652172c4ba8d350b3a558471885751c7926362e685d12a2625e419485cb0b9a25d469a86570b3a558471885751c7a555c4bb817315ca390c4c3c1a30b9e172c3ae80272971260e02881a49303006c04a497d877e2c0a4bcc9750b96173469d8d350b462d8a4bbcde11cb63952396c72d0a8923760d788dc92eb25e42e885cd12ee12e44ba497b80a2014c0d2497792ee25e626384cb1de925de31f89759e3e13447784973802254024b8c6091ca925be34886931df2555c74b496d8b0a356a4b5d69521a9230e0ee85c501ee49d4461409b86b6026a40dc68b103525a6326864f0c091b1e009801b016e02440e596a28bcb00f42f246c18d8e1b043024967ab064f6a4b2c10b021e237a4b1c1411a2125861938323069e543a4afc32706460d0ca8744298de61174409880f10ee1df456242a588520a924aec7752c7908d611a839892b715a49df49598ee64e3a4abc273272605cc3cd485f8b46217a4aac7730f8a25461259272929f30c4245492b81ea24aa49ec48b091916de2db81e71279253603492b29297168cac3494981864eca4a3c7970451251613a80e10b7e25064888228927b09d49924937a2520cd487b492f821e00b2494c3c527f9249e1398251044e249606b80dd0d0d219e0ee841d26c6217c43381b12645217e0ee936310be566a491d58324d25bda490c0f512610fbe12b83ee815b02b4b0d491f8ece4c4248ec5ad0bb20924a12416f82c605ba48dc0d9025d211e01988468c3f187cb614019803234ba48cc019193d245e00c8af883d700640f545878032161a120c0190481142e00c850a922b00649b3491380324a9a488c01927dd243e00c96e092170064b6049098032597a483c0192d65240e00c967c91ff0064b2748fd8032591247dc0192bfd23de00c8f5491e3006479d48ed80323232475c01928c123a600c946291cf0064a34431380320c4a471c019269d238600c93c891bf0064a14484b803250e23f6c01925d51ed600c92888f2f006463f478780324c7a359c019246d1a6600c92428d0f0064920465b8032196a016c0190059181600c86048c033a3408e45fd8b9a12947218e311c6e38f427392568beb136ca8945ab8d4e160429842c98072118c26b8a6e82ab15a427240f590f2005c0aa80f500420b8c16482fa81eb08cc1fe842701ea24144ae89571096253a164c233047e10ba14ec44f1a2a) (q (ReplayFast.packedGroup 6 0x4cf42ba82c506523c5c6ed845b24da368222dc1fb12f600dc0518f4902721154786860b099a22cc406881708b61de43ca88bb1201056ea758edb1bda115409c85fd0aea36dcab28ed501460164a758ded052a3b9c6c68d8500661a84194800d0cfe13a44bd82bd05021e043e1942106ee056a2fec2951dce184c194875704ae0fe4252429583160cf414a8db70aeb0ca414742958b9a173ca7585752a4a062c19e8edb02721a4422a800d0c1213a41948037052a39f414180a10d9a1eec3c0897b0bf91b3601480c10b9a174431c85f51da90a560c5833d1d9e062c19e95651daa028c01b800d0c120ca4a9182950bfb49b46c24295801a25ec40685cd0b9e0164a7585752a4a062c19e8edb027211541948779050239d41bf82eb052915d60388e93067a37a202cc059065215d41488e1a8bbb008c16b45758c22016470d456f90b215aa252d49b2ab901c6038833306620a9c70594eb1ca901c6181805900e20cd42528ead1bae3b9c6c68d850066003433f82bd00a2266403e8791102e22cc76744a580e2129400680590052030419a8ec90a663aec70d826104ba093c12b82a10ade3acc3968ebe8adf0164aaf8db3006e184c15080590652098412e874f0b9e093c12b875d0ba23afc38686cd0be63ac425d848b0c16118c6c089750096205c15e94e2894b01c40a88303065209743ae800d2a4225dc33f8299073200a406085331c7a389c30583cd034635bc22d446d8c26547a038c07102b23a1222cc051135601e20acc05929d6056470d429780520a7c0604159805215dc06040718316388202cc05906520034a75818b067601c433f8f0d2a0a205c3c8926d073626942ee8da080e301640c5833b001a0ca40ac8f0d24da01c46d0415987361d7402c818b065a0034194874f0e1a49b496c8d7f1d2e01c646788b280b3390c01480c100b214cc0ac80710e8e057a0acc071076e0e6c12e85cb0b9e093c0ac81d115e1056672f805980e20ee41cd874f0b96173c3ae87091aba056419480290182390c29a897100b2057e71e8549094901c60af81590052030472a8071094a14d471e839b0e9e173c3ae8e430e12152437b8bd6848b3754006415f8cfe01c6038839b0eba0974721824f03a21d3c2e585cf0e1a5a820acce5506763782038ce431cbe25c41948059801a1be40a8800f0052030429a839b0eba097414c8397049e38f46d48e17008608840a08de50646068c0ea85f31c4e12eca788e2b10fa15ba014c02929d605444c18e26805316742a28029001a3a1402c81b1048a130c2ce85cf0b9a390c77e8dc7136e264c01d8131065a205c3d2815f03fe11b476f40299d0a00a42ce85cf0b9a15146e380150262386c309807100521d7412e867f05320e5c12284c3001a3ac44c988170f4a00ec75681ff02be0ca419889951d21016622c85751b1626c40c594eb0aea00a4122859d04ba1d742fe867f05320e5c4d980bf03fa00dc0ac879d2496263c02c89a709c5016633f800d00523ac415d80411dd601641bc82971d2d263e2fe867f001a00a42ba89b1031626cc0fe8eb105761d7412e8299072e00dc0ac879d24963b144c78eeb133e3a5a4d9c5fd1362184c2ba92951b7917f64d8818b29d615d400680290b3a09743ae8eb10a863c34aab833b072a3a5c3498da7111a4aec78a83790bf926c671385758aea00ec4c1c18b001a182c12284c3130611724c7c0290eba09741cb83531329056e1918015052d05660ac815b026204dc09c83291b9a58ac7504575801a182c12284c308ca203c3be857529d6263c4d889b3136a53c44dbc59d0a7a555c75249b58c2611640148d811b7e3a424d9c18b001a182c12284c308ca205c3d28029026e2ea40ac832d066207f4756955f1b6526c62ce8544935b0cd499f499f86f201624c7d4eb0b3a19fc2a245fda656358a2bac00d0c16091426184650bfa19fc2ba899e8bfb00a470d800d0c1609142618465101e1df42fe49838052386c407877d001a003c6d485750bfb53c472145758052386c4098877001a173c2e685d10cfe395421494f512e2385c67895250bf9116622c818b1c4e00d4006898f057e13a412284c30aea22cc602946f102e1bd44c1498f88b2062c0148e1a9307378c3c894c888b305444d689b12aae003401489831d623a44305813708b22ea40fe81ff066a36cc7568ec92abe386a4c1c24502a226b44d89557006601bc00684c30bba1e343c887a1102e263c09b832d02b9177615f803300fa17744c149b18052091426196071d7615d477c49ad82a2145c73349a59d92269470549ab822e38da4bcd279101a4aec09b8978934b06b46d049798d263c54306927912f2204c1d794889323264401d80351ae526466f880331b15263671e94ef1bc111b6122859d0b9a1744aaf846c800f18341bc8006930f00ecaa84971865e395240fc83f10a11cb62a489a1296e524a395c72b076e0ec4565472b95220ecc5d94183807e060a30ec011056d11be2f58e6c843f1d3c3ae8f52805300a410f859d130e389a10fc59d00521cb42f585f90ca60914261859d0052151439685eb2572390c72a860d08ba203c3be8679001a13a4a26402993222634707872b103e3b14715861d043e09142618e431c4e0034305845d101a203c3bd877d134238f429b8dcd002a00a400e846f0dda18c44b88679128a) (ReplayFast.packedGroup 6 0x59220acc029018214cc71e400f9e22003c01984bb0bce371494a8e36801f00340d280a90c1600cc01c800f08c6204c40788770efa53c40ac84bb0bce3ae471b937b1b1a0d1479f8f4f1d3d0566715800d034a02a4305803908c6203c3be94f11d66204c43b800f006601643a7875d1b1a1c1478d86f31e9e04741a28e98823f1cf408f802901821fec78f411f805203042e585cf09de13b4a9a815902b6047ca5c85bf005209742e585cf0b861d742e68d5d15e2354c6af8b730e2e1d940ee82670fee32dc0af8395073633d421a848f083a19cc3ff86ef10e1057e13385cf0b9a172c6a981dd0052170c181831119a610dc9f083db034e572208fc15b006609742e585cf049e357468b808f14ea5214019806f0b96173c1cd811f19e9056e02c85cb0b9e32220acc0590b96173c10f8c888277510469c40a981523bf207dd51d006502a60548f0d12de016407d81a3001a182437986b910aa15c207dc0a90e9e172c2e7875d0ba203ec69f8aed0ad21c146a740fb9dea02a4786896f0066016401480c10e9e172c2e6813b0e1e3bac14084bb0c2a21bc00686090de6287c35c8d61111a1efc24e80fa827700a406084e701f71fec77840a981f602a401480c104ba093c29c81d081f703ec01940a9806602a407dcd8d1c4d02a677e8eb10b96173c054800d0cfe0aecb5040a98d9201643a7875d1d3a1c3408e403382b200a406080331bc214e40ac8d791c8602a402c8e5508521bdcb398e26806705646bc8e43005203040a880330a66555c1e88e54806705646bc80a91c8606dc713803302a2016471e898d02724d24150879d0bbe057c29040a98152056472140a9815205646bc40a982b6062c09d826102b202a422a818b04c20a9c0ac85cb1bc206bc57a40a982b604ec0c5826108b615a423685cb054e23d42e68af30ba22bb447c86d302b2016401480c10eae095c4c88e551bc2389c299835b0692398c0af898d15ee38841fb8e17175201443ce879f0eca2b241ec860b0ef203ec3c581df0df6127c22c80a9113d11b60ac845488b7062c13082a702b2172c2e78af1035e378422ac3611ca90a9e12e824f2cdd09860ac80590052030412e85cb0b9e093c08e8e8d039e14e472a413b80b2062c09d811d0de6003209dc45502f2056c22a834706b20544153815900b2172c0bf82611c2e389c710813b006a5ac494d860d101a204c37986f1257620fc43b830d10a2524c64d8503150d11560ac82a708aa01646f08033035e26343d1889329fa003222ac1590052030429a955707a3385c6f08e27035e0912153c15908510a8e357870484c300a40608e3d0a6a37820eac5bf0cad062e0ac874f0eba1c1415381af00520304299800d00b2389c71e82a70c164d220adce1b02b307540ac815b03163b2401480c104c2097412782570a6a555c6f58e911d7e3ac44ba82458c1a26b20eac159031636040ea815b04c209743a785cb0b9e093c12b875d0e123afcb5082450546208415e800c85471d740ac874f02b6062c3848059023a0a8c6c0424582b2056c12242a384ae098412e824f1d7e3aec7648eb10a8200d4a088351101a207c748418b854607540ad81590eba1d3c384800d03160afc6ea81ad15310a8e0ea815b02b21d3c2e585cf0eba00343838d9925d25a8415d849308ce06920eac15904ba093c0ea415b82b60032150c2b900b200a406085cd0ba206dc5da946f0f1a1e847008dff0bea13146fc415b80520304299815900b20a840c594eb02b63bf475889911b163be40d88e01057625ec3a0415b854200a4060853304c20974127825702b625ec45982bd102e233c3c888471d7d056e01d80591b02364c6cc94f12c8238020acc18b29d609741278257039e54849858453044e05647678efd1b1607ec0d78497150505660ad94eb04ba093c0e7874f0eba05642e585cf052b125c974415b801a182c98594eb2a42114c2e885cd005203042fa899103163b7c6cc8f2503f613340518465102e1e5473d80cc82b339e4382407d826e268a02cc05906524c02038c7fb1c6101660ad805900fa01c419481511c2e258c14a405980b209741278159039d0a560078da882b3056403e405980fa01640388329005203040ad8223007e07246f28e1682b7056c2a083290052030429982a7052a003433f84e9054638f47218e270076182c231880d102e203c3bd87910efa268471583d10afa35e44bd884685470164236807c852b01c403e805908da385a03ec29505460034274867f00fa056c03883291c2e38f41538e431c4e00ec3058463101a203c3bd877d134238ac1e8c4bb0bce17c47358f12854701f46bc807d1c86003414a867f057a25ec03e8029018214e474288470f22205c4598e26852b0a5403e8e54852b0a5403e8e20852b01f402c8071067a0a8c70b415b8052030428b85330a6a267203ec0710052030414a807d0a66555c755407d852a0164038815b1d5636346bf800d0cfe3a5c3ae825d05320e6415e897b09d20164a7580711bd200cc194860b1166205c40787910efa01f431a81a30dda0f420adc75704ae056c1fc8295094a062c01b8575001a116c7a48e8f1b423c3422a8139050602844bd9373116515d6194926c894b1d5c12b815b07f20a54194845b051e376a22dc3290c2612920adc15b052a53ac194824f04ae15d4113800d0316)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2836262905e9417183c4bd4a0981ae244a4fac64913e9281e0388a05828a1cf2501c7272b0927fe22a8728894b00f4ab784a493fb231424640ed854e03b24d0c29f25a5199e33389a09327006c4c949fb80e227e61c480a893ef003424549f587ce0b4a4f9c3fb085d27c62ae84f700e127be2db872893db003424449eb88160ac24f4c2750451279e3a983e30731279637180a893c31d4c1f1839493bf0f1c360870693bb446487a833520e5276e1cb839913b30d0c1ea498d85c6008410680dd1319275eadb8d410d820f324eac6c10e0923d64158291002223d24e9c66d05c600842208771121e02a24e8c3c5276d273e09c82b6939b02a409c86e3056d272e1c380a8938f09fc1e9838500e1026e91f809b266d27160a7802c93871d4cacc89c18c7a26fe3908604937b2dc43728604937716fc21749b988ee18a24dbc87323aa46348df90a51d7a015c8dd43af99420ebc67c49b58ab601c24d9c441093e4aba4d8d0891ec206c47b849ada1123da24d5c49f090d1b8e37386e30c09269e171802108820b3c1f2868700e1269653c8a2e8ce30b8c01086750ce226860f595b68c8f191c054499f80e22dc40d0499d8e021c0c05449998dd602a24cac6410c09264e01181a08e9f245c3a748d191a24b4a4c8c3e5016e379a4c7c6a90e511d5e3ab8070931b11043438634875f0ebc568498384ae1fda45dc1b711751576034855c92f711543294937926e25ec90386f7240125ee37a86f9240525de139822692eb00e43f749718a52053a4b7c0cb018e28da4b1c0c3168525360b488e6928f46848d284c5234d24de8d891af0de646aa438cfa322be455c841887122cd24ce22a865892173e8c84181af22c124067f8902300fa40ba47cc611105123d62f382b6919f1894740484786720472410c847104122ee0d690b2911b3f14b2a91aa871b0a64587824f071a21f622a860486271ba40cf82a706251fee8ee87fb23bd21c601a852090ab0adc488869900e121466ce84608fef21443fb8b4290a3106c20c8b5a908f106c51e4821946a109453047478e8e41ea40fcf9f07a92046a96841908362c22287c50f1022117a40dc1a100e11fee8ee91fb099647c23fbc42519c51fbe30595308f7f072c0e182a68f77072c0e180708f73182ca838d148f5f55b495081a72c291e3e02886190f1d1e8e820903f09ce410a3cfc33b22511e7615380e88f2f542c385860f121d1e3648880708f1704ac09180708df7442c37d911316a644423c0c0e10ef11dee13a81e504511de636484328ecf161c38c47618d0e4a0a3aec4332b1a0dc22cbc2410b2d1d5e0a281a08e9f36ac1b84747867645123a0c0b9016a097239ec24f06451cee21587ef085d1a4634891928e5b164438cc64709811c4ea6e82628e1f16442604709848212c405e46fba00644540fe90728de307b4377c1e9005915762ae8b308d9b02e425f46c784ae5852352c41918e519fe21f819300e119cea4783f48cdf09d40d3463b82ca05d43fc463584f20414038461f926e41d2309c4a100b517f61e2963a895f149425745f588ee12322f2c5250b6651aa2efc1dd0ece10942d185d1a6221c4c9b145cf839200fc06a835908b600b40fa809d019911463fc82f48817019c0318070861b094c95482170cde14020fbc4d300af183401c869308a204dc93c8245066a1484406881304ce4a6c0fb92bb10ee3c5418686bb030e1c643b287330816220c3d780570f7116c601a84d30b61173630492468b97516c0cb85308b871414619457d8c1a4d322bac3351e29148644392cf2821116e01f845a8a1b02dc038450384d60eccac944ef80e2244422d44ed8eb6188c3988486897712ec274c4e9036e06bc83944e99f2606c47bc44bbacc23e6a1d4d235172a04741d48b98801b00344a644a5801a179224fc00d0c3d127600686c6891f00344a3446d801a206a22dc00d2a9511660068d2a88ab003431d4453801a36ea00cc00d003110a60068ac085a300341684143801a050a1edc00d16dd0f46006873a87170034b764307801a3d7a181c00d12150a9e006962485430034b77429f801a5ba214bc00d2d89098e006936a84c30034b7f425d801a49ea12bc00d24b5093e00686a4843f003493241df801a50ca0d3c00d2879051e0068146834b00343cb418b801a0e2a0acc00d190904fe00692d08273003497e411f801a24ca07dc00d25250356006813e8183003485040a9801a1d82038c00d04c5016600696ef01a900ce01f8b968053243c384400fa4d22fca006c00f005200347424029805203041108296801f3b8c006c02901821fec01980fb2a3a02a40068071023e016401480c1001e0aec70d8e43031639540ac8139134607d414f845303f636b4710418b815200ec0068071060e204c43b8059085253f2007c00f015200ec0068071060e203c41a811f00b2069433f84e71caa10a4b24862f0a1903ee07d8e3080e300cca8e8070823f02a401d811f001a057e305846280e3003c05484c5005201c4060415b97a2291208fc15b0dda047c0548059005203042e585cf001a182c07d8e550a6638f49a481a32d42390a0adc80f0efa02a400684e925d9047e407877d0152003427492ed0de600cca8e8e42801f3cd4007811f0a923cc4007811f0152016401480c10a6614d4aab8f3f1d3e37fc34982450ad2) (ReplayFast.packedGroup 6 0x3ce02e812909c60bdc344868b025a049401284f10c9e193407986e313b6066c34c819f0116121431489bf137503ce22f80850116017417b86890d1604b40948125004a00b44f988a707a6138ca1584f10c9e193424681990916185488485bf086610bc194831707ae10f40a3910d21ea439488b91110c72182c0794199833214bc3af807088bf04a41e9805d114e44242718c8500c2025c017868b025a049402e84f1090a151c26185bf085e10f44d583e907c601c42ad845f101a20fc87a94932221321645383d305ee1a24345812d0252049402e8025285619e40898a530e9e4ba48e291bf22ee32148e5474f8c9e267c0088d4512d21b844df855f08fa1d3c2154d458dca18a24cfc65b24525bd43708968804b193c32680130036008c01287e1295e28f44fa8a1501521b8c4cf89930dca25a269ac01712753216642903483431b944dc405d80ba022c0428125025a01bc1fe81a1087e055469f8d35017201c40cf863f0cb2183c2f5802329ae0214529848d091612d4298853b12731704111854082ab0a3449080171a7230c446d857b127e055449c4d3f887e00b434c8d3b93e601c269cc921002e236c1e0893e9a6b13c40d0805d011602140928129025a1a2c34482f7004a535c3f08b6da7aa2db449e4d0b8576435a682c3c3077e2ac256bcacf2015068602e808b010a04a434586890d02535c56b863f0cb217ac0d094ad097e2fdc12086eb251e10bc21585b502fe27a20d0c129025a017404288a707a62b5c31f86590c1e44240928d05199a294c05c8023114e068423894cd2a2622d429288c50a7616142364d05891a01725a6d6ab239a134c81b4ad7825a0174042876329ae1a040458125025213c43f0802d13e61234245819913fb533403849f3922207a421747e1817a24440f6842e8ec70bdc4fa876283430684a5c8ebe8ec71a2c34482f70f2652bc50a838f93fa02a202ed577025201bc1fe805d007e2b5ca6b838f07aa0d0c6188e6129aa52b43f0438f80ba00fc56b843f2d4e0494096868b0d121d8c1c7846d13b62b241f18251085e4b2c2da9244871f10fc127838f1a6a01c23b1d57700ba00fc56b94d72b423984a6a94ad05ee50ac094806f07fa0e4c1c887630ea60944b0789f295af0bdcabb942b2d4e04b4345868907fa0f4c56b94d5295a34c256bd4d72a7e13c431f84bf0cb217ac3078ad7064e230421e89f1251d2b5e1b88a0308550176abb96a52d4e04a4096806f07fa025c030805d29aa52b4698843f169a1f6c09f86e91a6a1f86529876396a21d8c3f091308ec734146858ad719b206243b14d358dd255f41f0834d085e08440f38dc69a6304a417b83d3114e32965398c4d194a342c56b8bbf09e6336211fc23f127534be5078174875348d41d448719a2234ac15e88709a5b344469582bd22be420c8ab954322cd34ae8f39207232a550c85a4d119fb23f2c7c095431f6d343e841824522ad33f67eb8fa31fb23f2c15d8fc526aa0d147c082451f6d33d60ca8ed9039d33560348195091532868ac8ca12341334e1ad83cc99970a1c99081752a3513ce14d84f2999303540a38540997b10bc2198cbb86220fea65cc3971b2e0e6265bcd1509a65baa659c6190c6248b468a4ca1806a1e3a646c251070a323264fc34b13e5326e3fb81e515d9324634c868707a51e3e15e878e991b0f4c13c89ea99130d3c7894c8589921442168c28b0106070c03882d1016e1bba5a6ce09169931fe04188e918d31bc421748a1881a2bb4042850a83ef22840fb4c4b885610cc1ea81c308a53116ac78630980b32b404788a697e759ac1ea4a25944a2422288c4e70a2235dca5d421f843e14f25e8c3c3077a33825dac433085e0d0c5014b4daaee1a644ed4b3785363292496c3a7125924d600b893495e31a1c01680d503a110362068af1166e103c5a640579142015a5d0c03528da01e25ccc43f0c0a1b8c1279344972f5a3c5684b95a44e4f4c6934a07887a0fac5034b89816e00b25bdd67117892dbe374819f072e0d1461849fb890612142f394e093f3011c0bc882a87cb27e421f89f507ca27ea5b6c43f033e1ba403883f101512d4e61896f727b52d469748cff2dee30c24fcc43f05a60b4432489f895172a2c54783b515312a6e5d08a9b07762f8a5a0d14b057e3e6a1d4c3a9023a0efc6594b31831e0f6c1b84a1f943e0b4c16885f9032a1baa593cf8f11ae04e41594afd86960d5c1ca4409881a102257cc19f0dd20c441cc4af38b5615020bac27902ea4c82578c40108362d024f1c9e3197a103c675440d883210942068cc495db2bb4671840f19752bb620d840119912bae66f841b1a4d1a9621286a495cf0a7c127837295cb104c20f842116992b2631e8658844b08945074ac5ac52553456593d115c52b062ac853c957f1b8c1ca4a838dc64eda53cc3c5085526c612c824b03a126b64d889ac94eb05cc530c179086528f605b9558941f10cc507842e946b02dc16b4a2fa7ea14bca3d4a2787321d4c4f94a258086074a50eca1d08651bfe3b586fe9207037c06c890291f727041fd417582ea23ea511c29f14430a842a04a1f87ca496437540ad808602b250ec311085d286e080884a94330d0c1ac814e942f351493f49bf887a02a407dc0fb137d2856a158991295e04040384a13921e1c12508c3e90b1236d2507c34307f5)) (q (ReplayFast.packedGroup 6 0x55e69a8686815f017413c80172c9a29d40e740ad80ba005c05680af032610fca6b82790ea60bdc41f89e714f24e92057c05d015a1a0413c8017015e055c106872682af005c02e8681015a02bc0c9843f0f1502be0c9843f04f2262409782f708da04040818a15015e05bc97d85fd0706529a057cd2f086502b600b849702ea535c05687490eaa1d6456480af05ee183c159831d041a055a18ec1230d02017413c878b24b2249452980170246017413c8bc51f1e3b647c78bb500b217042a140ad82ea53dca6b805d04f2005c18e80ad10ae4c2467a86ea863b05d405f80a502ea53dca6b805d0f160654375846c82eb53dca6b868100ba09e400b86892c9a04bc0eb82f70d1604040818a15295a0c7431e817504f204bc08189892c9a05bc97d89e900920f3c1a188e7288a35b40a74175802e1a0402e8279086605d41ac81ce863b4a8c05486eb13120c741e78a0f06b21d12393c433015a4982373c38b189a3b04681431d964e32b40aaca73177d01760aa889d00b9027e24a8cfe80bb005c02e8155013e193421f83d506b20c742f985f70dce23644ed8627092211b42dbc3fd0e2216dc21387270e7516de4f7842e863b34d400b805d02aa193c326843f0dc6236430289db063a0384217872108d90c76344898905ee1a2c95089bf04ae10ba04fc64f0c9a10fc04f86e311b20c7455f846d07c64b34217842b069a16da04fc289051a027c1c8842f01c2593218ec60511b20c7455f48d991fe593218ed5e3063a10aa0aaca5302a920fe9508011004a102a297d5830929055602e80170a5e124417b95830d02535ca7b883f07aa39641ac834318621d3c0aa848b020e13c431f8921176a170425f899b0a85055621f80110336055241fd4d70d020bdcac195a10e9e20fc245810709e22364490c2751a66035c06e8d3e91b310cc217831114060e44a79964c907f10fc008819b004a0e4412b8a1c8e9f1e4ca15801b091514be02e843f002e0ff45e282f729ae14bc67f87190a460e1c1c292a108da004438889f5004a095c5da873b99be126c5ca4523a296148c7cd4719a9ae10fc7c792a10022006c03380252856095c387c433085e278465d452f85ee017400b95830a5e27647c7452fa9ae0bdc21f958318621224241801103361e4c0aac02504ae289a02ec0170cf2229c29784c302aa51dc13e82f709c24a8c4c489eb07a63e3c88b805d2211055600b849707a6229c00b852f0d160bdc33c8113126a2f14a668f8f164e560c158875313ea5354008801b00ce58fc0aa870f01c2055c3c5470f8036262450082570e4e10ba0aac4c309b60552297ca530a5d1bee5488bbf17662f2c137943f0b5a2f0a297c01707a6535c17b82b308fb3e3c21dc4971789055e1f4842e80bb11f430c90d2804b55a44c44017825a04940128089002e064c33f8c7f05120a3400f843b2639005e02e801714a624ea02ec05d004a022463f812902ae10f4acb842e82af055c02e8025011231fc041808f024a04a4096868b0d12044c038825d03861a1c2978485195a1c3c27189e90962016437d470f995a443c801911309b6130c33c85b300b21c3c8d991b90baa46d2387d6eb11c917be64e8caf27a232a2297c4ad09e1055e02e8025011231fc261808303460494094812d05ee044c0ca9259142a10f4a5094df05b210bc19481f502e2250405284db00721f84016813108ca205c3d2879502ae03340518df480bb1a04012808f0112020c094812d0d161a2402e863f29ae19642f5852f1cc21baca6a9513251e10bc21581710b6a2502297c025011e017431f86590c0e022463f82f701060ac40d18125025a065492c88d9087a528416c842f065207d40b880a500720e2c2698c831bf50e2e5df8b371899017617b8025011e02240928129025a1a2c344805d11fa31fc03882d9014a2ae45298d0882db0e2cb7a860480bb52bc32089f50152535c32c85eb143d0096096868b0d120bdc02e82892906560c9d194d50bce17c4312813915920094246816c88fb25d480143178c163112164c03b1fd5087e1bd819703330ec41dc8ad4832f341408e416daaee5a9c38c870f034a16dc079d28f085d009617b805d290604b4092868b274604e402f82b105121a2409485e71592009469f84e3142201c464695830116130c4fa83fd0cf2044c5298cff01e605568bb91c5237e14448e540f38b7e16cc5e28bd1158a2b6a02ec125025204b4345868905ee01bc1fe805d0c9a193c07984db02da10fc0aa86e313b611b4128819b032e067c0cc85f30c52087c0458d3f09624b341f1839307aa39642f7421f93b6067c0cb8251087e55dc97781a526a6371a0ccc6e3173226fc1ea842f06b227a20b6c05d01e6136ca3b8d350252017407983d3114e442426d8125025a1a2c3448113062e01840cc808b059211f401689f3282e1cec219843d02da087a23ec0b9132627f2164c64f0c9a11dc4b486e108fa28bc4df898b013a10bc0fa82c88333017407983d3114e136ca3b8199062e018404b803f2aee017407981290a5d15ee3278969137e1b0c215452f89b62e2c29e847b08bf1494500431781e6017426d9477114e123418b42c9a0060b2488a431787a61a2c34495770e9e0666974911281e704a402e806f07fa138c2ce80f31242005c69c815511b615ec4a1893f07a61394ae386f3222d) (q (ReplayFast.packedGroup 6 0x174094812d000a08ccabb96a7285625ac0cc8227299a06920ccd57707aa0bdca6b93a30d161a2412881e52472079c1c88d8906f9061e18682f729ae4e8c02e812d000a023c1ea81872b42176c331863103325a8454d8421224506661bd81988c63001417b94d7274604a4246874f12d63844278808f07aa53dc9698679222e44243188619199a0c5a331d4d7091a3844278808f07aa53dc969811d0c623a3469e4187800a04a4119812d010a022c2858151061a017404783d529ee4b4c092806f0d161a2445385ef023a18c45398c6518b22ad46408849030e09bcad146318c7e196488b91190de649f22f7d431245610f450281a6861b05fc186437d85ee0f4c2b5430d800a08cc0948907061a55dcb5394f729ae01740969545288a079c1be8d8909e2173ea9f85a9800a294c67f8aed22450df61e9832706d50c360028233025204b4042808b047f05fc285420b959e2b5c803405d824a04a4096868b000a01741198083011223a4285822d039206fc105870c80bb1a2c02e843f0dbe02be22a95990cb1017602e800505ee535c9d18129047e55dca15896b2d4e53dc092812d0d1608cc1e68323015e183c31b865924c615aa057d6a70e0e21d4b7d875f1b0e0fd400f830d0ad50176a6b868b000a08cc02e800505ee535c9d18129047e55dca15896b29ee1a24119837d0c6e1b04278863d2a7e5b34057899d0ad72bb41c592f7128d0df60028129047e5a9ca7b812d02fe0df2247cc9b1aa20e2a057c2f7015e36921bec373288a0c9a11fd4d7024a04a4096868b000a08cc04780850116142c4889447047e10fc36f837c847f0f3424c84290ebe542a02ec43f002f1b7c22a89de800b005c002805d14a6123c1e5823f0ef2198a247c23f08650176002805d0c9a005c24787968a33240cb269320891f0f2c219842b01c20794acb400594a6123c002851905123e3c49d4519891e001402e864f0c9a005c3b8802909921de2247c005002e123c02e44c981c209d4951964d131204bc12b8a1a891f193c3268a53091e0d6c219842b0f0209d40f285bf025e4f0ca0b8d3511cd131e3058e050c610c3e219842b01c209d40f2843d033704fc4254005802e0174002864d0f2e4b8c79088cc800b04a402e864f0c9a005c3b8812d024a0014b52957714260d6c219842b079a07940d3819b10950016092812d0d12294c00b877100ba0bdc327864d09861bb4089808501161234ac1848f0e020d6c219842b079a4a3c6aa8d3518a6267414f83e300b225142df83cd06ee19e43028615000a452c18b9130800b10ac1eb843303ea13240029007062e4052002c4c70a2a20cc41e8839106a4aec3ca885910d6203c2e7856b0b522394002912f21f2146418744c9a25a0c5c8a144c7a2660c5c8a7448f8ee234d450942258c1e314c247405d802e1dc417b84c914a6125c344805d25c609842f7405d802e1a2402e80bf014a131c00b805d1db21dc417b8a530e0a1d4c056942d044a1512264c12900bb017413c868109925934097810304f24bd40e7816f0945132600b805d29ee535c340808918fe077e04482790ee204940ef870b0f2e1c3431b86410ebe23f403841df8796070ca50807083af0c8ca53415588aa1b0202ec01702aa092413a8433085e231c13e824704ca1c9c02e94d705ee0acc97b86e7002e1dc417b842f29ae1a0433c8113094648940eb89c3141d075e1fe82c505aa530c6848bc50c0e59a466f844310021f4416f84c909a645a47ed878f241d05560ef872700ba535c00b82f72546593409781d7107e08f40808f8f295a4bdc0aa46e78e4e017434480170ee2294c971826105ee17be5938bc483bf294c393805d29ae1a0400b877105ee4a8cb268989025e075c41f8a150202588ca56807f19be489c5e28add03be0df622a81eb0e09077eb3483fd0736110c3ff87d710061fac36787530dbe283c65386e703be0c742da85ef1a360df4a1f829b189d1c9e02e849683bf59a47ce84d509a2401a02ec0170dda19e402e8b0f05b2537c0528e4b196638ca02ec1df0d12005c02e84c78c1e123e564899c80bb005c2e480170ee201743a98704863b135426384d1209d017602e8085025a077c00b83c71ad61dc434094d70d12049418e808b08da123468e84f1091e02e42fec9f30059123e31f80711326353218ec35908560f344e1826083bf01740458085024a04b4a7b94d70d02005c24c81df063a18dc1f4c4f112790c7600b849929ee1dc438388750ebe1b7c3b1829706e2529a14bc8c10ead077ea7b94d70d021c2c307863706ce272429c94c30fc2528410481df091d017600b877100ba1d4cacc8ac882eb0fa421781e72595017600b877105ee1a24130805d08da2c3c16c80a51c66055e269838a815f0b6458794d5295a2ae41c5405d802e1dc4344826105ee55dca1596a7024a04b4a7b875f0dba007c46094a700ba0d644ce8a53015b15142a082110b06170202ec0170ee20bdcabb942b29ee1a24130812d024a5a9c3af86dd003e2304a5386c90e16005a00fc13f1035005e056864f0c9a017400b80af01c210cc036801f0dc501b6219842f0622274200bc017092e02b4327864d00ba005c05784df01c2036406f84e109e210bca3b843d02ae05d412983e910ae07a417b86890d1634d44de802d052e01b431282b282eb0384217843d0f15) (ReplayFast.packedGroup 6 0x535c1c5843f05ee00147c795832542535400d8257081652b43fb8279220e082cb3643e9830e0e2c02e82f7000a0e6c1f480bf285a0fbc1aa967117962ecc5c88bbf0ed2111440087d111060b7c1638bad2a1e58345e1435599365adc576831106a90fbe091812b29ee535c21f868b05ee0e1cab692a10f5e11b422a878b1a9258521f4c18729ae0e2c02e82f7000a26241f482790cfe4ad40808103285652b4950838f04162efa1f4c05d1312061c1c582f7000a0fa41f7881104ea04bc080942b15da5adc2d4c31107e50fbe1f48187178a1beca3b43e980ba59344c4818729ae0e2c21f82f707d20fbc4c192a087df061c02e82f7000a0e3c32082d52b9e082c097827d1a110fa602e8989030e535c1c5868b05ee0014b3883872b064a841bf801b28560fcc2d4843f015d0e3eb3896852cca0b6cb40438b85ee535c159818700ba00145298bc515d659c2168cbcb08362eca02cc3730a8205344af805882ab1c040aa418780ba125a0abcc050d8101760c3815700ba0494096868b0d120bdc002823329ae53dc31893a305a219fc1f7838b263a052447581ed247205e4494438b824a1a24096868b000a08cc0c988f100b20f140e492d30a810b460ab808f0716001402e818705a2294c3fb8d09180a251a168d4d702ae023c1c582f727460014094805d0c620224092812d04660b421c5c2f729ae0014094805d0c6253dc0ab808f0112020c092812d046618fc0cc863700e2496412e81c31cc20dd4a6a838a830f055c0478089010601740928129025a0bdc002823329ae53dc31893a3171a061c1c7848f11fa0fa447886cc891f19043cb43e9846625ac47e848f00e10e3ea6b8157011e0014119812d024a020c04494f702520174318818705ee4e8c5c682d183860b4403888f112d61b3424741878c7e066431b807103861c2a0abc187000a198c1ea82f7071e55dca1581570252535c9d195a11cc25354a5686e6871f055c0c3866307aa0bdca6b93a32b4202141c783e88dcf0f54360820b15250e3e0ab80050466022c092812d087e18fc042819900e21a6417b81870cc60f54a6b93a32b4253dc969805d0d161a24529838e8cc7055c345843f0dbe11540c386590c1e17220f7c1ef03da1ca22c7c43f0d3200b4038814907310e2ea7b94ad0b1e008c20683251152446c83a90f71c3a44a488e900503ee44820abc2f70cc655dca159481000a061c1e681290716229c0ab438baaee50aca4082330f2e18fc1c546c1a006439416d91068cc700140c383cd024a04a4096868b0d120bdc5298663114e1b0416a942b27aa02dc503815925a648ac5398c7c8d83061c02e80050252198c45383cd0c06445ca7b92d322321bcc08e8ae5220d198e0428005030e0f34119950b0e161b6436d863709e2347424646038c06448a0abd109114e00141e982f712d6443c0ab90028b9f46ac81a82db22ed0df64c98070830f017434580050466535c3188187007e0df400b85cf012e01843fb800514a633fc89145cf800a08cc34594d702520174318837d002e061c092812d01aa00fc17b93a30d1202142ed802d0b9e13c45b680bd03de07b42e0840d22461b9c42283471861173e02e8005030e0494096863101aa00fc2ed8233010a00b434594d706fa53dc344863f0c6e0664038819f071f123470884b500b2170429d437d830e0014094803f05ee535c9d1837d2aee025ca15806129aa52b41c5c96b04160e2a1bec05d030e04940968005025218c406a803f05ee535ca7b868b0d1208cc042802d06fa229c1e9838f06da183c31b865914e6190493189e3220d0e3e04294f7064e07b4038801f17ee163c05e83ed071d163e16a950f2a250df60c3803f024a04b4002805d0c6203541198085005a535c34586c91ad610a405c8662830f001402e863105ee535c9d1868b0466061c1be80170b1e2184ad08e610b51163e00282330d16535c02e863106fa005c17b81872aee50aca7b858f0c1e18dc1a4865909e2498c2e7458f800a0174318837d030e5a9cabb8125025a0dcc1c08383062201c423681f30b1e16242a1437d85ee061cabb942b2d4e53dca6b805d000a0df436087f71a611b06a6b8187000a53dcabb96a705ee50ac1be93a3025225ac02e82330e4e0dd41b586c1064e258431e86cd091e0fe2393c00500ba18c4a6b868904661c9c360863d13391c9ea6b8187000a53dcabb96a705ee50ac1be93a3025225ac02e8631024a04b41b9895f0d9a5a9c6b5848f003d1b3652985c086fb08cc31b8d8906ea257c1b94187800a017431882f729ae4e8ca7b8125025a0214045818706fa13c436695a112791b36a6b94f70c6208cc9d186cd186224f2373d4b9200a448426a91248d9b1a2c1c08383062201c422a846d04821ca21bec2330c7e18dc0cc837506e60e040384187800a017431894f729ae04b43458233030e0f4c1ba836b0c1e18dc32c85db0c8218f422a86eb06fa2b04246437d8b822de44b0418781160214002805d0c62535c092812d0d1608cca7c818706fa198e27885ee8c6310f42068e1e8bdf123468e845513a90df6a7b94d704660c3631b85448333090436641878466170479086c9296209046b5875706e5017602e8125025204b43458689000a08cca7b830d25a6061c041808911d2142c33f81c904ba17bcb674187830e0c3417b94d72746)))) (q (q (ReplayFast.packedGroup 6 0x196e2468085011638443f0802d0cb627cc4b844f397ce303c6178bfb09e62a921f2c663002e001434594f729ae547433486670b1210bc092812d14a60014495848d011e02140458c0507ca01c493589bf251e49f442e96ad159919a646b8ec3170d199ea8e868b024a04b452980051256199c4538681091a0214045891100e219a40548ac924fa2b342ad817f0a8119a633486ea8d03109cabb96a707b60dc410481a48cd31234042808b08e223143c643a796fe2a241d38b7c8ccf109c0b88b3103a1198e00b8f2082732c3c09c46318e0a1934327890e8bfb309c6068b150a9e307a2dbca53184116ae1ad85448b13294c288401794a6005c288c005184112d64b38c3087d300145298acc87cb07b42fe412b954a30a40c4812a847b02e4016412b954a139460740298cd2199a00bc497002e1a2c3448005024a023c62583cd29f2098438885c90d5e2fc461f8aa718221da439793cd2885005e24b80170c9e19340458085011e0494094812d06b60d643458689000a24ac17b8a1307a634fc1f28d4b0fc1005e17b94d7274653dc340834306b60d643458689011602140478125025204b4246801707a634fc1f28c3100461f8470884b51d51005ea6b868106b60d640458085011e049409680271ad60f1c3af8d1d09e218fc0cc801f00462e2a002c12b000a5474985964d1312005c1fe83e8802f04ac002930b2a3a593434582f70c220a4443f8047002600441438511002e4a8415885f1047a332c55f8353005224dc2c4423d85ee001443f8011002e1844148835f2616547495094d70be6560c023964d002a5bd43f84017800a21fc008951d26165934009823d1996005c288812b008e294c2c4893725b20e444538cbf178916265e48ce115c20ef4446456b97a22b2c1df8ae0847b00143088287047a19342b58605000a547443f804726164a8c3458689144515ae002861105220d1400b951d10fe011c985964d28b65a441e94515a3ce42d49038245232908f600b812b000a21fc00886110cb218fc345930b2a3a4a8c22a84ed09e218f4a7b94d705220d7c1a28511008e2624aa286790226294c2a285c127721bac1e28b5123c648048fc8fd3111e182c6358850802f0014a8e851102564c2cb26887f005e004c00886790226005c665823d25ee45648d78fc52342182c3c74017802e1934002868b0c220a44143835f1425005e002951d0a2204ac98592a32c9a262443f801305ee50ac345861105220054008828729ae53dc32c80170c7a18fc1fc83270a2a332c97b856b22b1145637680052a3a21fc023930b02561844148832906be294c6848bc51a56344443882bd01964062288c0052a3a4c2cb2682f70c220a4443f80110a224a84158862515f91446002930b2a3a4a8c28886890d1621fc0238a228a230014985861105ee04ac148835710fe0044a8e964d0026332c288834b0722229c28a84c31d0e2624a158329008e1a2414389690b1218a46a28753193e07d49f9924512024ba42ce89b68b130014143930b0c220bdc095829106ae21fc008951d2c9a004c665851106960e4428a89690c9a4a8c3458047093e4e342db4515914e196431f8ca48a230014308829106ae3a1c3854243a42629dc82a413f9f960af48af412b800a0176a8e8496800b001433c811305ee0174261812b027e137c07084e1285a04a4a3b87f716f6560c8739121223a144488f413f82560014121813f131259341f4c2330fee2bb4b5b82752a8a069c0bd894c827f00140958243025a08cc64d87f715da5adcaa2843d120e05ec09f809686fb09f409742d189364492095cf5d092e0bdc0959583091907be2f981ef0b1200b40f492cc82af094405e86988257022c042808f024a04b402e864f0c9a0bdc00282330cf2044c121812b06ee10fc371858f08da027401182d100e2067c0ab82d527aa138c1f685ab0726294c1be83d50652130c1f483ef0a2a405480790010c163d6c5694515807229bc47243ef8832109467d43e9a1f244bc8968ad30fc620ec28a437d878e16fc57282d98d4a065e5728b2908362cca0abc12b087e0494096805d0c9a193c00282330dc611b4042808b0b1e0b440388243011e02f426d88ed081a2b9440883f307020c443608797032d04ae121808b010a023c092812d00ba130c00282330cf204ac12a843d161e52bc16c8631114223b426d80bd005a05a41e688d71b4a32d4725412b811e0494096805d0c9e1934345868905ee0014119837d0256055a1bec125025a08cc3a989bd121e30141e986c1285602dc1be438b8de60c5a1aac317224d090e00286790226090a168c25103de1aa41cc4243a236449c8029121030f182c65b415782ae0014119868b00ba023c326949f0f2d055e1e98156825750ac9ea802303da26fc4dc801e80bb0e2c21f805d05ee0014a6b818707d20b44a16812b06aa0fbc7c795a117962ecc5c88bbf0ed2198ca6a8cf117821fec33288950b3a2f0c121950f1759198e4f684890906585427881e729e50fbe17b95832542535403386c72c2a33c410794770ff63422168c18707de0b441f7805d2c9a26241f4818729ae0e2c21f82f7000a2ecc5df86632b064a84a6a801b04ae2f04a568b0101961e8a331cbbf2c9a262411e8bc90cc62a4413c867f256a0404a56820a8cc70f0488343ef80ba59344c483e9030e) (q (ReplayFast.packedGroup 6 0xc002801700f105c61d883bf0239005e002801700060ff4495817083bf100c64c417184f2159c0b88927039d073620e8b0c81ff0f2c790401794a6144452980051822073400b80050cd20bdc61e8be9154e077c3b6826f09ba112c61987ff0cca03fc3eb82e905320a6cad08bfc839b00146088017000a07341de83b11e422a720e6c0170ee223bc00b849905ee00145f48aa7186a30fc5fe826f0ed20a6caad844a802f00140e680170b1105eeae28c3e802f294c00b820f02f60f4c1ea800305ee12d41888b3a82f70f4c0cf843f07aa000c1fe8005125609d411f817b11da048c06b891308f2125211fc275024a0214045878c841f294c11f417b841e59344c4812f044e095c080816982d205ec016420f81ae03741078c910f1508fe00b839b03bf0fa417b8005187a2fa45538c3503be1db413786d30896200c3ff884f11361f5c2aa87d908ce3b04a6a8c3283bf30f45538c350eda09bc0c48c94839b294c608416f84aa13e40f289fe82ab09d4070812e827b309c20e8b148257105c20a8b24802f005c2c44079987e105c5f84017802e125a033c3c70dbe01642e4401781160214094812d000a53e4608800307fa24ac61f8417083a2fc411f8b1e8007198c0338279027a04ac00b8003000a04fc03c866713f2073203cc003002e04f403381a305ee044c7e291af23420af401a91592b06468c02980790f22205c4594067827a005c00182f70cf2044c0aa8066827b05bc047812b000a5b1c09480170006001409e416f8252000c00b8005025619a409ed02d234e0bdc08991af2342134c01c860b1a2a205c3ca80cf2982028c8b882d5234904ae0b7812b00ce000c00b813f1e42077a033c003002e001433c8113181a04f455183bd00cd05be00b800305ee19e4089812b02ab14bc09e413fa20e449c15f8f94827b04f409f8fd70572459209fc2bf05763e8a09ed1af23423f143058ca08257005c3b8800305ee547401293a30db61c32012d10721aa0aec893401782de005c1cd82f7000a009414c958329aa04f2012c025034604ac001967102aa4c02012c01707aa0ca41e9816f02560e6c001800500ce59c49aa8b6f068a0d7c1f48c1d004a303455186d303121db422287c909ca200c09f862d057a1fac8b3908322ae1a4c31542978eda11120b7c12b092d0556b389355068a0d7c28a8cfd027e0af46879166827b30946068be518361db476092a5088904ae0028a531842123400b800514a604ac1ea808f184104ae2c4951d002e023c1e9843f0116018417b9583024a04a40968003000a24ac33c912322360fa425a86e9033e0d242c78071225202e486a9127041618641c5401794a60f940958016816307a4475406785ee001414c958329aa306c5518c0d091e2f92012c3292ce24d541a28d2c802f1dc4001800512560bdc00b8497004a0f1c36f870500ce4cf4b38406785ee001414c958329aa1a92012c4970ee21bb41e6806724a2179c2f8802480cf0ca4b389355068a0d7c6888d2b15460af44854017802e0f1c21f86df24da019c00180051256130c3b886df0e0a10fc37686790d120a7c4b48615015f0d5488d40678ee202ba02cc4551c75005e3b8800512560f3400b864f0c9a00963648a12802f00145298c21010a0f343b88003000a24aca8e8e1f29ee535c0aa8d6b0bde5474344808b010a0f34092812d000a24ac17b84f10f2618fc0cc842900b1000e33180b1002e00144958003027a077c46b8f8f004a019c28c8193086610ac0b7810308a500960ef8f8f11ae09e4002892b05ee009441f81cd055e05bc21941df84f20a3c415964d27b904f6001812b800a023c2db40038162000c14b812a80cf0bdc1588067086610ac0f28256825702c498082f7002e02c40018719004a09d421940038162005c0ef812b02260014261812924da19a4801843303ea000c3ca881711ae1a2434589a12212333c09e412b802e02c49368125025204b4037800503be19a417b84330856069c264819f07d20c3c09544c9a4da19a4279830fa006443c2699108852f001449584c90865077e0588017052e077caf0830e83bf001449581290112077c63f95970865077e0448129000a24aca7b8c7f29ae077a14bc01701621dc414b88ef061d1a966068be517de2a8c60d83b1091f09bc76092a508850c3e9808f8f11ae1dc417b8b2705620acc43a80671b36095c3bc4297852e005c058930111ae55dcb53848f061e005c3b886df0e0e001449594f708aa183ca6b8604891f0014247830f800a24ac187448f9256123ca7b842b03ae1c9471d8874852f005c058930105ee0a5c2978f8e852f005c24c877101620014495812d024a49b404288d70e1a1d4c36c86df0f2e0a5c32094a68cc7001433146818cfe02e44754667acf630541d28bfe8163294c05885108cc7294c5c240b1892e54745298005170a02c433180170ccd19a63348c15077a2aaa334c3bf07862a82333c08f05ee211424683e92b061942012cf8f11ae0ac44f58011004915ee4888c688163294c3318017000a02c42bd865b892e30822bdc5890d12294c002808f180a24ac345864d0c9e54748898acd0bea1814370857b0cd21cd4217872116e102c63448a5301620f9624b851081630f941a78367024a04a40968663000a24aca7b94d70c1e18dca6184f10cb634c404488fd0161) (ReplayFast.packedGroup 6 0x32e435b860322462e148a58c0918751ade3958b3b2236117416488170d6e4012395c40d224e446c22e881310b2533c89446a9905201f4307837289bb0bec171802106021f741a18c3101e60bd405d8ed10e6258121c0c0ad00b20bec180808b025a049409483d507a6018446783850d520e14038838109b91aa6171802101aa00b422c84e30a6a1fea26ed6770c1e0e263bb897a87030b8c010857a82f74d4493440f3ad1a58ba056c0590cad01f61c08145171201c202cc05910c601f202cc0ad0bb6099413b87750f0601840018091007a00cc40c851907aa0f4c02c8e59068653dc0798c310d8d03ce00182f90cda10bc1fe859d0736233c23680f3251e1c443fd8517041605ea195c4d720b101662ed824b048e018400180330a320f541e9868900060be402c8753070e0e0c1fb883280b31a243ba883700b20cacb3b82f4843b1d94588417b800605ec10e8a5d19d633a467287651296303a10ec0e727a6201c26e8d3682f72da49e98b4480fb02b4030800300660f541e9839b043a0d241ad80030a320184048803d07120ca4962800309860184048803d08ce01bc354912302f620848089131220601f483e46a9ac522b344d285f507de2dd45b987a7150d17d688d900521ee41d403ec0c300f90e26238819f0dd21caa1b4c64d0e5211b210ec0ad00c2000c0198541103208743f882f70d4611b210ec3d30bea57542e241f384a21aa2056c061000600cc40c851907aa0f4c17c80ad06920d6c1c481f318621b2c1b48e2929ae19646f392af0bd907ce1c480ad00060be417889c70c4e0be417583d506b60d2403080331032146443c83d30d961b0c10e86050a7a498c0f99699275249a499b438987aa02b41ad834900060be40308091007a00cc28c83d3045e0e2461885b51b12535c9349604871301840018091007a00cc1ea80ad06b608bc10ec62700c200cc28c88790a662e2c3fd40f38d1603cc6c44211843a084403840ad80060be43368061012200f401988190a320f4c05688350712067c17b846c906b000c2a0854505f2018440c85190fb6191c93494d709151f6e2ac8cd6815b0be41ea83d3015a092412c8385033e511417a94d909e102b62a082f907aa0f4c05688350fb613c241ac3d507a615645f98cb9106a511c1258832906b094c419cde705e902b62a282f12cee02b410e807090371fdc61048118dbe163a3fdcb492b0505260168145828a05223f1c55b09191f7621f8c911a7600b23ecc0030cad13be144838509dd1d463af87510e191f5e3b988ee8eaf0f541e687730e0b1b7c382439d951a0e7454744cb83ce1f5a049d1c701261d5c26590308faf16d44f447c997360eec54847c1970230943178c228f5f0edc5d2446b855611aa323c5410a8a2dac2bf956687630edc1d8839f15750f0e08e8b9d07862ada321c6430c8d1e8e2c5853c8f2716cca0f472ba4ee509426ac5331401133e82884cf241112d625a872b09aa318a10fc21f15161e4c1e095fc8f27355c5dd478f84c2273a3c5c75b0e6234723c0d3472a1905060a096468ec758d467f874b0ea6273a322c6490c8a26723acc43f0dbe1152360c7030d811d5e8e3902e8e7f1cfc9e9413d827a30323a7c43f13c90e9e8fd906303f6431a002c005074d1c1e3a78a970e0e2ee23a7c98511951d1eaef87f0800b00145fc83ab15410cae324941d06560b5a164c03905911d163a987490e091cee213827e8e4f093411347258c6e138a390c4e30a66214a38cc8f70a0116062c5858109c51c1e1e08be08df715acb4546e796ca18bc5b346e186220fdc3a98cb88cdf1db433746cd85561812363c5450a8216b4298451f8c16147c23146c18e0211540f540678ee210fc03346a98492089a352c33512f1106620c89488d4314149d0466f8782256a142c26b0509142e119850a860709cc181401795ca005a08fc74b023d19a606b898c8ccf000caf9452180761482332c59f123d198e35089608c6b08cc493462d8202246a212c42526dd18ae2fc87dc86331c8418c42af8d520aba257c723095d172622086348b8b17144b4406980d223122e2c00310f104e614c81388b6f000c17c458984d22432142c5c50509160e31f8d4c826b10e409a44478832111a173c6e905cd159e15e87c08aab49a4ac1452f8f0e18a228cc013257901b6643801900d914563349688893b02cc24e4511816602dc12e44f3878a4e92278c5410a8a16d429844e58e8e443a24ac0131301123e2478495082e107459744d5877a2aca264c4d509910c76121921920c613349094243863a090a26ec1dd279513565cb83bd078633e2264cbb717ba0f0454a44b58e562e6a24acc6d08462d1a247cb7719f6105464944458b82160c2a04403969a111426a902e875f2b0c1d74149829201c218cc31907e905b60ca940f0ebe05b21f4c40307d111165a691bc88072eac20e840317610fa65848bbd15fd0f96135838b8ed2350a1aac7692ac6228a195c3ed06e50c8629e81471b8d0bde579854485d32cac631841d18f5090e1218a7714190b564de80a8839b2fd40e68bec8257300419540178256005a0bdc17b1821047e14487530dc6047a157c3e30641095e6798544841f0f8c1a1830682df079c0b74079886619bc2154005877a0e9454f40038cc6294c00280031821005e5898423182d000e001800502f6))) (q (ReplayFast.packedGroup 6 0x346c2ef8d2689d310ec7c783ab036a05fc24b92e91a4a348c15885250c5e14d424d91d6899f204c379856e899731c46b24423ab1215921d2c3a518b50ede884969322310ec62aa933687573c840da43a585b622321d0cc2b1496141c61940c1824603021cec7af07390e7e177962086f70ec41bd8ab1074a2aba1bdc3bd07563152182c155086506d624b81b484c348fcac4807e836b30845e28c7904c206d4265857e836b09841bd8305036a2b8498091190d6a2b8a0dac261036a4ba498084e91f1e14d4158437b978a0984182933d04c206d42bf92e90a660ac47c742b398ae0e841cf83b71579098663c8bc5099e15fc38581b50b3a4cf429c82610d5e12ec56f8acb2d6e2b8c9139633279a1cda0dac1b505660c162bc837b15c20ee455942b388464cf40da857f25d22f147c782b10a6e12ec56e42b1a4ee48fc2af85610c4a56220dacc210562108c99e81b522260986a8586cf25c635043b8826100062f1463c8f8f0532337c7c982b309ea104c22180750352200cad68a54836b0ac4211933d222606d456e42b395661d449718d410e1a0a7c130878f02721b7455e82b3247e007456c82eb221658ac2a490f522220c142988a03158d06d6211933d05623e4c35781b5035e348c63c8cdf08261dbcab9844a85630ac463c84cf876e2b72158cb9d152a0ecc5db419d908a0ac4ac182b3033a5bd2211c4cf084615fe93e82912225108e38584cf084631bc69245798f922f221d0ca9107422e9a277c1052b9d133e38583c3178a132e1bd83b915c111360a2832488474a2c41544179ee23f4c16d8fb28807100c5a691b688235a5c88d43f591ee13ea1f4c3f507ee0b3c377432baa3a007a17cc3e9167a0cac31782f885f715042bf854485f32d2c66184111a01083e20b8ce308462d0a00fc01f00fb110403cc07905f1009e381829f00f9007e01380992d4a55dc001812505f6007c1e9820f0dd2067c9ed856300c2113448b92690d5a2e2a107c01f07aa009c1078e5906b2026400196a70cae11bc3f8420f804e026400186570a3a009c04c8003003e0f540948657258a4ba4277401f803e009c04c800305f60f1c04c80032aee5a9476886c1041e0184a9f809724d20fbe01f8582841f0264001846f0cae04b409281292d4e55dcb52943727b61fc422d81a50b7e1d0a00fc3cd0d92009c04c8003025a0494b5396a5041e0d6400f8541099e0fba00fc3cd041e0d640139577003e1b742af85170a4a026400182fb286e53e4094839b0cae132c1ff8cde803f009c04c8003041e04b409296a72d4a007c267c2fb1da2264426743ef936a007a107c3cd004e0e6c04c800305f61b2419494f90dda049409495772d4a3b4432b84c3258a58a426788291bce181c1f785e5093630843fb820f19be44a435c86bd0d1e0e2a277c81b22450fbe04c80032aee379c09681252d4e007c1f58c210fee0fba267d2e1047e275c17a43ef8cae130c23788291bce181c0f8820f225214c41f744cb899616fc500444d889a365404c800305f60494abb953f2dee17c465c8bea889b5a3496a442983ca379a20bc417082a2d6a1ffcb571a36217c69343338cda000c43c864d0b8a1b8c155862886570fa459e862f167d0c766778a5e85834aec2ba424384860c7419584ce847b0fec2de823c847f17c40cbd2e10bd9050e1f3842a813b0f9c2174027804e1232019c03318ca2cb420e8c8080fb1ca44ce407980060bea02cc3470c55009e02c8027000602741e686df00f21c0c505407980b202741e6802729f2022c0968125000601e41198061073656dc3a282fb1da201f41c2837f096613bc11f80710ce6019cb1481d904820b041ff8443100e1ff41ff85410a8a145c2ce8c8b27a215e438e8c6080fb204417a80bb00fa49a44a740ada26e0ccc87c409d80b21b2402c83c7004e53e404580792b6e48fc092800305f60bd44148061024a04b491f95b700060bec17a87d909861d14094811304661bb430385eb032e0dcc06a802d013a02ec16780b70f1610a40a1855b089a0dcc0bf8b3b015911361b9832902fe1034107912907df1ae4a4a8690841f224c40a845d2235065e0a286b280cf368c30f4033806633ac2118b4480671054226402780c2024401e802f0066206428c807900b20c0417c87710d12009c1e686c90b065b5c43792690915009e3b8867904661bb436f83c700ce09843ac80270986193c34e8605119233b430a858f1bce4a3c1f68dc70b7e065c00b820e832f17d45f883ef032d17d65f885f514a1163e3138615078e1bb417a82530496089c2c745ef802e02ba2c7c48f041f449c28f911a80f30164030820f00060494096808b05f601e41e6923f06b20d6cadb82f5132201c466485410fc6007a03cc00305f60b8c01083c70a8e204400182fb085601e4167819f01e60bd22a3c38500f1083e02c88790a320c0440c82f90ee21a242a3864f0c9a284c4e9835b283a083c1e692c90d81151e030830100b21dc443c82f900661464a6b8067079a17bc5c59268815b401488f9127223600e43c04059815a016426ec301070314743ec40ad80b201841808129024a04b404580ad07020bec171802107aa0f4c26e8ed10a8e03541a3802d1862581425692688a8f142c26182fb05c60084180811307aa0f4c35482f50eb657cc079858f0c0e183c2a3819f013a) (q (ReplayFast.packedGroup 6 0x54c5d98b9b076a2f22022c37b073a5232002c0050602074c32b4005892e01cc0228171000621e43cb864d0c7e1f5c09f95d3000a29cc60c4171808a1dd4001849700e6574c2e993570a2a311c9ad8f690b722924adf817080e70114039870b0ee61c3424b86db0d36183c3eb94f928ce4cec09f88790c6e243c97b8a7302e219341804171a5ce05c209fd4f928ce4d6cb654123a9f20c02074c77500064db2039c045024601cc09f95d306fa0c02039c12301d2011403c82e505620c043ba935724e6091c124870f114e0114074812300f20ac4172831322263f24a8b8ff900e50c4e0748045024601e415883010f060b943ba9273048e4d5c124870f0d12092c17a923f08660ca424b83131d0e0d2c64f85610ea615945324313808a03a403c812305620c043c182e50eea49cc123935704921c3c344824b05ea48fca1b84970b7216b4a898a7325ce400a172c04501d201e409182eb05da125c1be83010eea4d5c939842f04920f7c1c888a706260114074807905de0bac16282e30042048c03e83fd092e0e5c32080451f1e0b9443f861100260a446f3941d084e23e400187750f060b54532439797662f2414b88010fa20b7c1cb84dc8747147432b439780064fdc0ceca4101862c02091c0e9008a0674180827d02464ed413dd6570cad067600188bf0f0503a60ce804504f604fc0748555008a574c0ce40e9846601140ce8397000603a432b4397aba60c02160c079056304141be421badee0e920cec19d0006195c022851d0339074e28e8044833b01140ce81b5a7ee0c020cec30100f21a24345819d092e1bec24b87f7126e4c3c7e2419d808a49cc12582470ba6183c29985b9092e196431e863f0c820fe43e282f5081a1fec15886fb234646ac8d291a70baa46a20c2c783060105c65318f6881d309e40744045808a10ea09fc24b26b1011602281d313f2125c610804503a605cc24b804503a61fdc530813e82a705c467083b918c503a63168a24808b011432d40478dc60e5a022c18502a606d402280470cae130c10d8497178a03a41b283630696067415f8fdf1f0e3fa42a68fbe8437195c2618fc923a646ec889941306ca0d8c1a5858f101a4754852918d06ee0b02023c185021a086c0228603082e21fc02385cf07560afc1d1849715210e8e2e783a3082d0eae835920105b646221d2d5a109064bbc3118396830b01140c2843a874726b445d81ad05b6424a1b4c0cb018e28c214ec5e307461f0c0638c0a8507130c32b419da42a432c91186a523390616b3383b706d23e9204fc677013d054e1d58003008a067410d83a5021a21fc24b802f008e1bec039c4971f92474c81a91bb214a45dc8e581850c16134c66882830142045c40b8a2d0f2a01cc066815305390e9610d819d008a21fc017804707490ede15d82b91fcd0e960018497062619e41d28fe71fc23f7c7b88fa50c320aec26987ee874b0c4c1b48a9114821bf48624369857e0ae48b543139f9245748e982bd0309086e985819d808a03a421d41859f92472c81a8181822e2902074cb412225027e08882f4808b0eac24b8bc50ad606d41d28003013e01f40c283ab092e4ba40ce804519be0bc433682b10a2e1494074868b10fe004400980470b06248c67f8763056e273c12492cd288a0ffa074c5251af62f542998011002648fc15b85011402535a022c87914764a5402285e701d20adc0c083130a8a086c13f40e98036186c39a80e8830b0eac24b92e92b42229c0c283ab092e2f1417292e900fa027c1d28003036a1a2443f915b0026011c1b4856f05b632fc1b285830a82145c292807919be0bd4934825304963b1c73483fe86d31a243458a230c22000c43c86411bce0b5430283ed283a535c1b4836e875b29a40618b5686d30d9496287f7197d0b962af8f65057e0ae480f42958a821f6c2a24185a616027e1d5809f052904361758078813f027c0da847d056204340c2927f2b7a0d342fa4185875606d4172923f09262f1429b8535030a177c6924185865213a488b911908060d3437983b6821b06d41d2847d056201f40018879021a211493f95bd0dd24f6c155866d0d160e3423684971246162c965410d813e01240da83a5075611f4158923f09262f142928527021a12ec1d6410d85ca1a2c91f807d000621e4274910f00f20bc4a1b8ec70b8a267c0c28139021a136c3f0409f80fa0eac1d28003036a11f415886890d16125c150852529e6248c27d809f114e443c76384e1030a05fc30e41858006443c76385c50c4a5bd41b48249030a187624d91148beb125c5e28aed027d060643c817f030209fc18945e5892e248a2efc6f70df24542172c2eb05c90eb655e83ad15c116f6054849f0dd5163e768861d10fd15fe37183928af301e4180810505e915be8bc8fa9057a454a2b0d03920763da481790230de659e22afd0391ed20af480b4555825e0c022a4c25305e913a609f900305b64392257c145064d0ede88c83b7221218344098877292a43d21d2c3ab09920e9424b8adc874b06d4274930b10fe011c4d684af06ca23e41d244af89d221fc02380150c22195c23786530fe2195c2a08545095e145c2df84970a9113a61d5843b1f1e03d4274860f08de3b4431b8497221e349469189230c5e0fd48e094d1239113a627486570a82151424b85170b7e16cc2a4cd2316ae) (ReplayFast.packedGroup 6 0x29629e83610a75007e18080a501ca123424b832b079248fc0b0808d0386072c0d1951d003e018403785f50e021c0c35786ed073621e433c802900fa01e423686c108aa0b8c2fb87110c2a11cca6b802d098604c43c9802709820f5c0f4807125fe053c1fe8433109602fc0538bdf176e29141388354814f078417087d30f8e0b0c18b9131225643a405386390ade15c20f0ca4b182209c41aa8c3e829f130c1f985550b7e13842f78b2f08220c5c4c3907e81cb02940728497091a023404381c30792105cadc94910e8a0f2c43c85450a8208c418080790ee235ac0f089b307d2084421940e58656125a052c3010d12039403e868b134203941ad836100fa1a2c14f8497090602942e2848d00c248fc23b8473093e053c29981ef0396023403c86290bee509c2c08a0083df2064048803d0a19053e34580e500fa0a7c05285c5091a127c2398497090648fc030834906c221e429e84e10656070c04680790bee07bc0a740a5892e120c072868b00fa183c1ad834906c20d7c14f887929ae19643478637092618f422a848d08e2156429e83d32ba60292115c07d05a907860308c6700fa01e411589b305e904267b582bd2031039643c84970bea039419595d30396070c043808d0af601f4345868900f237cc03887f905e20a54326864f03c226cc084842b079e0c6c11a4109865602340438df3039621e42bd81c300fa01c403c81111c221fe409882ed02120b8ca8e81a307fa0e6c1a18a19059a22fcb5742cd86521c4426185811402146c966859d0e6a0f5c1cb82cd16ee2d1c4248769279d0b362ca82cd20ee43e4803913701925422166c45d175220343e5906f1fd641e4050863905990e5e58f8c3f07ca304214ac079092e0cac0e58879011a0394043857b038601f403882f10ff237cca6b92af1a8e0f3cb798a18845712746f340e5892e17d443c86d100fa123403083d50396070c04680e5092e17d436883d5011a070cae98079091a1a24345807d10f208ac326864f03c2166c1ea81c3039608d41d884590b0508ae1ea81cb00c2142c0e18079079e535c2a28295088a4abc33f41e18c9e193499683970a99039630f84e1054e00b407281e104551b4624b8483082e547443c837307a6021c046807d0d1201e42fb8141005917de011849d08a1124e57386eb10f9029643c85330926021c04680a50bed124e24992df04e653fa052c1cb017e029430f42018022007410046cf94522a0235cc6b907750e5636f83948d7b05e42f145f7848217040f985f7122227122fad5b90bc517762ee85f502391ae61c68a828a23144446f461b9a2a134c30d46b78496096431d81d08d671dcc38646a9a21e3e6415f91428bef0f842c741ef8bee07ba324c5a30c911a9626e95ea8ceb50c419b433d85760cf2235c67508d505f60be8c008a9318f42a4469b8ed25b8a348c0b90e591a3e14589948d03006c3f0444f851221520fbc08103ed06ee22781ba83df17c40f7450f84f21a02268c4d10a1d0e36146838c8cb709a4461464984de219a316c75f13e118ae23788890eee266223ac3372aaa48aa100c475087907fe0fe820103fe3fc2203d6831f2908b6488822c853b41247ea91e522c60a74902439f873e02a20bec413080e1084662416b82fa05ac01643a79bba57d2156c2ad074d18a611581e103ce14c20fed0a3235a07f4816449395de124a1cac157072918860628b8282f705ec04f4493a5be124ca3889f68c3f070c046879c8b9b403487682db22410cf637a85cc866f0cf419b879f20e90cde19c833721010cf68839119067a41ca30ec08d010e00b226ec74b09b9186e01c86d08beb443c8a283392241178e246849700c24c622eed21b23a21bdc37c921e8bab24dc08e45cfa092045c7ea458f83c602f2087d2692b06043a156c58f0559172e4b287c48b3705043a34235846a0f3a2cac98b226e182489a456b87060f8c054443d8216140218fc43d063d090612083f8862714ec2b585308427084c189458f83fe08047fb456f859a216c3e7456bac6e15122b0c2a9079d157e2dc8544868f0d1c71444fd8be654942e542358dc608d2087c4fd09f6043c310455b9aea38e21f0c2530496089a1ccc25107c20e6205ac0b529590cc6198907a8aab48bc118853c87bf08cc254871907be4b32085c10b125d08d611a83ce8a9b13742b145498d4e35b215ad23f056a1d3a29bc699073114560ca85630e961452293c23306320fcc3f685488a2b1d4c3ad82d489ab3e848a882bd21c1053e046802d0f2613540a7450d89c614f42c58dc6803f0f2c00f44e98072403226ec7530eb61d7c16a44bba86e48fc04f4483878a0caa23ec09f247e373a21dd12520ea07f48024423a95a090a20bd23f0919100e32483ed0bba0f6a1fcc5870b350f7e12983f2833b06745c043c385b653021ddc6e3274902ce059850c87730a9c9e243b7876e4b9a09ec7f702790ede4b78ba2876b258c52d43b38f8a0fd4087848887571da42ca436986d22c0c0618a4285d31a947dd420f841e0ba21d2c0b5097d055e12c8156873b092c48a8228858f0b1c5c943978542171218ec3c3072e0c74568439787760ecc67c437b8c5226fa18ec3b515e90c4e0b58207001a00b2172c00310f226fc3a9943a82b7056c5e641d38a82156c14a4171935e01120a9c31d19cd04fe9ed842280e7))))) (q (q (q (ReplayFast.packedGroup 6 0x20246038b1285fb00a453f8b1f05fe2c643a680030cda28cc58595b10f062c5c59285ad1626141c3b28b1d0782580c46a4029920a2c8c0148b2305fa2c845918a7f163e53e451982ff16321424136875b0d660e6c32e937516250bf6013867105f90bfe3a682ff270628ca17fc66b0cee044c17f434788e20d1a1a7d601163d0d1e3a6875b2b3d0cd6037800486631f8c29d4327a83a0e7a0b8c171043d0c8644b85ed2a290c7ead08326863700e453d43198132001218bc5ad0a4a24742ec87532b650bee53580c316b107ce19a9538831b08cc308864126020d7c47c818d0ee2284a0c6d35526024c2c43f80131bce23e432092ff05d607cc34586110006007c1198659031a0bec123927285f719b41a286112a561d4c4e0837b05f6574c1e942fba8b62be412492ef27f217620f9c1f308a6079437083d2831b1904308865910fe004c6f388f905d64bfc34593552a3a4c041a28003003e19b471482c5073608cc17d875307e20dec09e818c853b04f458a8c2707ca30320c6d51d261611041718c2109360a7416e84db031a49a4132962924b227ea17dc2332a561d3c96f83d285ef0d641a342ed95de52c200ec015003a0252173cb15184e2a8c6068649183d0b6651186c685ab11ec2b242cd96b607345a742a79686337466d865b19c50a6e5338a37145a296c3248a6c84f310e421a8c9c84b711ec35242318a8a15242a04227880e3d8a060c0270181075668b8cab2c3e331a0e7c8031a2e515c65541cd8b4a167c5aa41938b2a064c86a80511f29064e88d929f1f29064613a8989044d063e2a78c38831b1f54402844319bd051e5ac8ce11a3e153c694414181da1502081d5ed182504066248c1681ff0bec9a840fd994e2b640c68abc81db156431186a30dd503662b0807881a328d417a40b7893e122205ac0b514e5023e05c808f09f102c65808bc1178e2eccb43829b177d023e2c884be81130d3c47d408385e6272a013c0890252000c01381d50112070c0138279024a01f40388079010623a2044c02702e60f5c20b928c80cf2f1409e9670804f009c094806680e7498c18c406780ce001200bc0170399019e24b802704f201cc0bc81c102ee03b428e8067083e31e2033c07300ce08cc0e08279004e01f415388df009605dc07684c326aa068c089911b17423e52039c279039e009c03382330fb2036406f868680cf009c09480050006009c219835b2b6a5aba013c02700ce08cc03982590202040c46f8125264101ce05b80670466009c13c8073032a07440bc8089087e0b32044c02704f201cc0ca81d1016e06440338233046201ccaec80b7011221fc0138279032a07440bc806708ea0e040478c7880e702dc044887f004e019c1198279000603440c9867f03a202c40bc807301fa4cbc737407384f208cc33f80b1011e1c2c0398b39220d03461c080b7011221fc033802704f2000c0a3817901fe03440e8825b0281051e05b8089011e009c0c88067046609e40018147031e08c6307853911be06fc13c800300fa01e42888459047e39320c7c0670466009c0018279016e02240478147070221fc03e825d016219d463c414790fe0744128818f05aa150417b823107ee1c2c0a342d58466183c73786bf1da220a431b88fc859b0b9c93b41cd85b207320a3c3a9222e441c20487c08283183c16a4067816e049403382790cfe009c0a080b7086610bc0bc81d10a3a022413c800300f24e0cb7e82e3134e1d342d68021097610442bc4141816e019c01382790006049403e825d0cfe4964038818f08663c843bb865708de0bb43f840b7804e0012052c3e91789019e01380a51312000c3f98066814b094413c948481070b8c010402787ae009c044887e80cf02c421840278702020c1eb81c30392009c1e28067078a0f240018e6e80cf10fc119808f0a820b9c18f805980ce31e2013c07d004e0f5c04180590466000c1e587770d961b0c1eb808f0386049403c88f10fda029429985c1059a0b52052c1c3024a23c413c80710392000c0528321028e0c6a02cc2330112070c0e4827906e6150402c8141064e0d8472b88e701624962013c07d016e0f5c04183cf0466070c13c812500f201c447886710162009c322823e816f0f5c04183cf0466070c0e494992b6e150418b82790006049405b8cc900e20c6e53e831b11d5020e1eb80890106070c00187f3066112769028fd5057a458a249d39b05ea027c660445d8c1a1dfa20fcb57083e30820eac1d512ad10b6a35842c888b01f403844178c6a19a403c44118d0e321c25985f109721a02076c07d01d90b5ea3592f305ae1c8c2c94319863218121ebc279025f0f5c09743e9aae234921ebc10500f10e5e61585c318750d8672b831e816f02240418279024a01e40a3807111d614c405b85f3056e11421aac57b00e10cc62bd85c900f10b9e047808904f214a447388eb24b2143c0f6925505ce49a45a9431f851a0c5ca92431b816e15e218bc2790a5a22d447542ed94163b4437542e1a1fe0cc489040b183da02c216ad5f31da218aa166d2dd1c0e1534372953f00c212ac276429b84d61a8211ac4f5046a09b452f4295a51e0e0c71441e994ae07a4527423589ea2b420f7d26900f107a614d8a468213042482541e180723d82056c0ad223505864cd84be829f106c1c540e588364f4a053c31f0e79) (ReplayFast.packedGroup 6 0xddc556886c836b547484041ad90da42da0c5cd270b4a2d5a0bed27f071a5682032d39b013e019424941718c9e14bc2e24157a66e0e4a0a5c22126b50526180814780f219b417a4145808a0254030968d0c2504ae647800314a103d6139802710f225dc0a5861d25bd03ce0be80f318e62fd42008c6081e704ac207841b18b903560138879034a242205ecd0b2211022e03e82a0810b125c022c02706560112038c02706550116a8e8045221e547402291172a3a011409490032a3a0114094830f004e54740388045025a0494042808b0226386487a91090072182c2329113102621dc05e90e5014229c40fa80d522320c0c3498f4f253641cc194845a81ab03d40928003064201e205ed51d025204b40928003112e0a2c88490f51c32009c001911906061a4c7a7929b20e60ca491580d508b6195c0168223272d01c6038848d051a03d4094812d024a0214045807d028a00b407986f1017a0b3c03c40f3824a04b40a2800302921904169926902ad01c6a8e848d051a03d4022812d024a021404580030c7e051c70c8145005a02e403887d909b654542bc833101e5055e768846f063e122a0a4c0030af203ccad084af0bd6199a0a3c28d297a02ec0a440f5800612cc0b8815701ea0114042808b000604b40a382ab02525474a418289024a195c883818b045a113c26d858e8317005c0c586f10b51062e17c911682af055c0b8c0850006056e76882b682af000c2598129010a04b4a418289024a022c0ad857b08de195c038869902ae067c38484db062503d60948085025a049404580030e161afc1448ed1056e07ac1e8802d096e195c31b872109190116013804509921f6409694ec808b009c07a807900fa0e6c0968125010a022c0c581ad05de3c8438586bf008a05c4408804b089906b60c5839b000635042bc418b804e0e6c0d68003096601e41cd82ab03163c84045802701ea04b4092839b00fa04a4001846f089a0e5431b870a8317022c01380f5010a04b4092839b07a200b403c82ab000612cc094967503da062c05e823d11f61b1443a40f587360a2414680f511b624c44d7892c835b3c84022415ba9060a24094812d024a000ca8a8ed10c7e4b840ab8354828f3b449d14137804e06d207ec74b0706029a073d2e31a821e3a03bc0030eea4d5c9ad813724e6093412382652ba616740a385170b5a14cc29a8d6b0e8a56dc382870b05b206b41cd80230bd212fc4aa83b7027a01dc173829b04f203f40ad82a7141e039c162937c828f1dd4ae9935724e6091c12681470e16000c9ad82650b3a16b40d686110a820edc09e84a3200906b6385874529ae53dc00186590d1e18fc507815b876e04f48209043207a131403b4147a9ee000c9ad88790c1e38ec56487870eb2267479083b7027a1de4159902c826f000c3ba9357076e16b40a3877526ae16b4939826500060edc09e81370eda4dfc2fe413799c6337410e8b4280ef343468393d119b1014609d8153077e056a025c02300260b3c228400180023ebca8e90ea8003012c875871b065243ac847800122e60d7c1a2918522da04dc8c088b90f42204cb58917c8003423c194800122aa01448758113057201dc3c4924b257606b48c2835322da0de409b82a4835b423c0009155022601dc3c888810002455419e918280974c048754001a3060fdc8bd90eb0002545c8474001a2fa0fdc8bd90eb0002144caaf828f22e646141a581ad048a45b2000d17d0c160fdc8bd803521d6009c08990211d0e4614231880d2576000415f91732a3e0d5c1e6834708110006305803508c6205c3c8880d25760f740298001009645fc0d68627247e45cc722840986ee15d48b643f787ee40848be90eb066a4d5484781fb1cf24614290916d080f0d141bf88f487ef4c2c8754309873600120edc48325c10206040830b0612178434a8697086e076c31987b70cfa19ea03dc3812209014e029807a874f017c43241638006194a060c0c1074d025e01381631bb9025604a8027012d0fc645f83e989c21f621c0c38107cb547400243d7802606321c0d19f26020d5c8cb83811f864c2c81591990c1621fc009818d22de0b6c05085b1233506360c6942a873f1efc28c4381aa3a4412131c03d2ade1254448826283c3119423081e084ab0954393420580060c6208ac23b022a08121bdc03f03a10d8688a90dd229d0c0e2ef8c6e83cb00fc181809081a3094c0f280d0860706fc181434f802e24da1a3c5eb0bce3c1a19fc347069d0bfe33695f285fb1b5c0024029805229fc0138301163e00a4ae98a7e805300a458f41bd84de15a436983c1249d00a658a82fd14662bec03a8b13077a09bc0148b1b03120bfc0de87a91006112c3b48b2485ff0bf4589826f00522c6c2b48b230ee656c458b935d16421e0c2d68b25163a50fc00b801f1e410bf658980291636000c590876f15f60ef40158803113653e419f8b22805300a459186dd0ee6174c6be882280530bf4590877500510bf617e8b1280534e0c5198b1516260bf4590876d00520d3c58c80f710c62c5c28387b115f50bf60148b15069e2c6417f82fd162d0d3e2388c9712a2140217ec3c104de0bf217fcb13078200ac3b58b152b62147464b8a33110a2c6217ec6610a0a4dd2014c34f14fe2c7c17f8b190e9a4e0c51995b1162e141c01482fd16421dac32e86851116)) (q (ReplayFast.packedGroup 6 0x248c59c8fd91b06015e7e58f6b1f6e015c7e640a580fa000c333812f0af209f446780a483233f647e585211f6d061e7dd8fdd1fc63f447d883d9110e4b040f9415b8656072c939412d86ba0d5c308812d030e4c2c43f8011034a09541f0815b0cae196431e846d119e05220c3d30b06ba0d5c11c812c82b74c2c096806f06ae0d740c8412d82b6007c09687d882b7056c1ab81a5025a4c2c308805d068a0d7c1948287000608741db8b39207a4134812904b0c16091434985212ce6068c0d582130eca061ca288a62825b04b40ad835f06ba1a24345807d144104b60c9815b0006007c1ab81a5068a0d7c1ae812d16720fcc129854509b6129a096d30b02b6000c0c985c5003e21fc00a8357034a0d141af835d025a11ec3f8412d8b8a0a1c3088787000601bc6ec85010372136c254824b04be4f5c236849b0c4a04b424e8a448327056c001801f027a056c2e28003003e193443f801106ae0694037834506be0d740c98623090a35ac2a288630a820bb4abd859d0a2e11b439483f303b24b7c5e2930d1a4e346c3b285d08327064c0ad85c5050e18443c3887f002a0d7c1ae8d450fe1064e0ad85c510fe0054008835f06ba4ca4467862708da16dc0d6874507a6503c3f8416388ba50420adc61106020d5c98581a510fe004403780790562199c2bc88cf254602960ad83c7071101761ab834506be0d74194800900ba0f2c195930b034a029485a8ffb213e3e2c84a816305b6430431c821b101a42ec018860d0a95029602e930b07960cac376835f06ba00241a28329014a3dfc7b086931eea3e0a052c05d26160d7c1ae8009068a02947f786930dda002419496731fe9061e00f96f114b102961af835d001218241ab805d034a4c2c30883cb06560f1c3768163014a21fc008807905c611f40ad801f0602311c33c8567030e064c266935f03c1064e30a8617056e121c8424187a1560b6c846415b8006199c0ad857882c700c4308805d078e1bb41af835d00120d5c1a2887f034a01e40b184bb00260ca4a56851b09b6543cb648b392132550485541638c7e058c00f40a586ba0d7c1a2805d00121bb419490b92cf2426a02ec05d06ae4c2ca8e835d014a064405281f506ba0d5ca8e930b034a0d7c00481871f023e2c7b08f831f0a3df430484d301420b6c18d418786ba0d5c98581a5068a02940fa818712fe088c0c9909d21220b6ca5f42239fde3fb41ec8aed1805064e1ae8357261606941a280a503ea061c4bf8117149229642008a5a830f3fcc84590ab216a42bc050860b022e29c2052c35d068a0d5ca8e86112616069405283010cf204f47c08ff3215642d48578117030d029600181930cce15e403c8b3905e242d41be80a4843b535c039421b8f964aec34982ca84271aec9a088b283ff011404a41fd872e000c1d041978e92065a07ec75b01f907ee73c82fc80c7018c59a41d58dca0b52007c003001d030603e80c08373179c1ef41b591ee0eca021c043042506ce14482b4835b193c199419f84ea28220cdc07d0771065e3aa84028327000c00792630ca5060e1b480290c4228fa0a2c26704d209ac515412d8b9e47ea007c3a31052064c013832b0c82003c51e86570c22064c02294af112e009c14595772d4e04a4096819b032d003e0c98897004e060c1958641004e0114308870b0bba01fc2779577028a0fbc00741838cae225c39a86110326225c02294af004e0cacabb96a7025a0dd40c18de68327190427786570986225c089819f1052184424b8155027a12ccb388192834b0f5c43f419f833e00141ac839b0cae19042778897092e055466f85450a8216cc28b83fe833f19042778657060a195c32088f9092e4bfc0aa813d00f20bac5bd418d814a473a0c1c28b031a060a0cbc28b147a06943ae418d86da0fac0d24181adbe5a7a092c1ff03fa40dc0fd90a680ff009c195812500fe063403c8027008a5a94001870b0c1e3b4423786050d1e065a03fc181031a01140cf821b00fd06360c08045031a086c9ed418d808a01bc0018d25004e2b7466f88a719ee09bc22588030f8e348c5e2862f058506060c08045004e2b7466f83bd17890606013832b02520114013800315ba337c1378d1703123c64037818d16ae09d40d68c790366200c3d487eb030206e40a8870b0b7e1dec97286bf282e0c9439c81d4835b009c0018add04de06b468b418d808a009c0018cdf00de2b741378d170312063463c81ad835a4e7c3d48803036700ac69141ad9e424ba20c6c26f082a1eac2814181a41a4e7a040d6691789013e692876d19bd01368a1860b22590026840800926163ff2004d0cd210254747c690c9022e060485e80350c22504c40b8795001242a4980887f2a3e49c4009818d036900260c090bd210254747c69413101e1df440b8791101a4aec30590c9022e0afc2a9929f2562014c84380090016013c02681b3217e04342d88a71247e4c0484b837706520b6c04081ac836b0f0c84b4181a102184485e81810986133432a863f218506060da8f8d0006060486690c9057e0af484090a9210e4c2c980810d1ffa49c400f9097022e0b6c524418183023ff498590808303433433c90c90302421c30c87b9217906060da8f8d2192045c8669081000619e40868181147e4c0484b90bd09220ca416d860b1a2a1ee4269929f247e42dc40685e10016) (q (ReplayFast.packedGroup 6 0xac1728a3885db2d144be8144851f2d3c5b18b69051e00a2172c027150905165b182e5005205145b442e596ce048c5b142bd857a2a140138a3904e2039401442bd84de0f040a78028851f0af45b281458006574c3c18145168a16742d6841b051d0af619f8b5d168a08ec542826f0836101451c93b50b3a16b4147d3d116c108ee5b195d30443009c18041f3848e1e6a0ebc1392ad906d60138547079903be0138879032a03bc96e81d100c2125448b40cf822600040674199884e4f620c5c00310f210ac07d94a682e305cc9744161800621e43c3415f83ca01e209ac3cd055615e207cc0f90269053607c878482830a3415b40ff81060f4a05bd5a90865007e31f80031c76125c00f848d016e13dc23880ff0a3220642f1864681ff1234030800310f202340cc824d0a8902de24b80030c7e1234030801f29ae21e425c84bd0916004c28c8195016e162c2ac8278816f4f8c2cb401f8c7e38eca7b848d003e18fc2dd85b51272544c2388160803f18fc71d8433003e574c0bc8cf2803f000c31f848d1c76007c38580b71e9a09e40a085e301fd0506217843307f632f41a68140816f000c24b863f29ee38ec3448585171e192c1d2850108e2058449c95d30a3102be09e80030316126c6938a6916ae337c6108d0901861da49d980f101ee4d4c68940a79a4e29a45ab8cdf18421da420c823b088d010e05b80af2a16000c43c87970c9a540c0af863f01d6190436f8d410ee21b2405386c9051e1b7436c92e328ce1b7c36d8d4103ae19cc07980432c0a084c890404381561f1427d804308ad02de057950b0dba000c43c87970c9a057c31f80eb28ce25cc32086db1a82183c3b883f104420b94364828f01e602dc24b960501564a1205bc00b2a161b7c36e86db0db24b8c3b886ed000621e433c81b5016e3b1c8ef81f323d647f401d8c7718ea11a428f40af8ee2057c38082630c1e19642708003003e21e435f80af007a058c176832b03960784b5a853d284e48a431440af82be1dc43808263000621e415c86150c1e1b2414786590986007c3768679029a238cb5c8779015d05360af87710e02098c307800310f21afc3c3829b0d920a3c32c84e10ba6007c15e817100f20f34b5c814d0ef22dea0a6c0e301b6010c29b853d24aa05341f68450857b000c43c815f0c1e1dc415c86c90e02098c32c84df003e248c03c846b0799057e3b8800310f218c43448771000625cc0af87450579057e3a2870b00a6000c00f897301d64c2c13c86db0dba519c2448079286e3b1c04040f9904a226407c830302be06bc45240f9860603e442088991b1a057c0d8887282bf0c0c458803b0b8e54f40af4303917a0c0c420421b862e1d2c3a4821a860f031c0144303a56e03e641780f9116220c401c8899104a171c18143058c1a504494d880f0bc221ea181c4cf2821067e00194f309be4d0c07540f9a6162102051c107033e34ca043c08d010e23843b040a18fb2009c0508b9f09910286184839b0252000c2df84e30c7e03e2000c0a10146000217ec275025d0b3e24484f7049d076613980270b32021c04682cf03b103d64bb81e301e90be6006848483ef065413981f706f603ba177c2ef200502f605e913485df405415d8ffe80fb01f43dd40d580fa0352176c07d073d0bae03e874081cf01f407342e780fa0c9a05bc07d016d020e03e808285b301f42b542d580fa1442021c07d00850b4e03e8514859f01f43ce419780fa065a165c07d0b79084603e8210833f01f40cf42c380fa190a15ec07d0f1d0ae603e86c0856b01f457342b380fa288a158c07d13410a9e03e89c6854b01f425242a180fa26aa14fc07d139d0a6e03e899c851b01f4205428980fa24ca143c07d089d003603e800c850301f424f427980fa11b2131c07d08a9097e03e83da84bb01f4183425580fa0a7a127c07d24b1093603e825c847b01f412740a980fa02a2116c03f1c12011498d42238eea16bc2eb421d80fa273210dd4250a4a5a6a0efc06110c90406206802903be040207dc75301f5084e78c80031d8d02ce03e80b315e107de03e82730f1907ce27294ab0fe9078603e826283b309cc2854089811210ba039c37300ae0dba005c00b1f02547483a405380fa01ca005c00b1fe64c2c83a400b80de42d411990750c2242ac30590af022e3454269880d102e4aec3c881ab2602428c19482bf0aa64a7c0299083001642b491f862706ee179431f86050d1a0c5418590988377021400f41b9808a007a0d5c057260106961818d3d2225064e13983cc83232ba44794145828a487436741879ad253c20b1c1c9065504c63558e0c825b015c93640a58262261a048d43700f101ce9428129073d0176022809080af04b4308805d06ae0d141af887f261654740d28011014a007c02b8187032201cc0b182db005225fc16d80a118060f641c08fc11f72182430d41639eda3d9c2908f7680e73eb47da85211f4d015e143835d06be0d141ab805d0c2204b4985951d034a21fc00880a5005e07d400f88a500fa0ca418080790d16064c4998163098601cc2938627055609e409e80571fb1064e03c807d0ea6233c04f89ab027a3f646c18fcb1fa23dac7db81f71f99058e1808f890d163dcc0fa807d08da24cc2a484c309b60d040c98f7b0502186459c8fd91f963eac6888fcf02c618e40dd4193914a) (ReplayFast.packedGroup 6 0x9cc0a8800d0c9a01e434480e3274e09cc127818905f1038e12981e301a2038c11d4189894e111426d84df25c9003603c94d7001a3354946400d84e649a431f8217001a0b3a0b1c5bf04524e6411c415182f24d54ae98173041e05442198b7a82a3045c01381730016130c26d892302e610cc107935522420434017414d86b6089414741218602195c28e8bda822b13ac0a64075984e01d43fb93f71a4d01d608a807517950456671876d184e5af440387b302a22b8c1e0866f1a4e34643ba93570416218c5ad809328be0454090407580ea2b8c0a8d5d31a4d048e2f485f90c7e0fd2081c4c30845015601f8054820304042d48016811308bc04440c58d5e1bdc0e34029987600a40fa810302a2293406280eb02c630dc0c78aa9024631042b48c2d1886169483485ad1872153c6094151988600a461193b5182616b461c854f017e0a32014c0290e2a30ea081cc3b1886062462089592d9600a40818c130b5e054461c41899826310c3b28163186e063c5548569031206f41e086af058206420a8c769031e2aa413384491002220c40387fd0f6607742d186d52c5a080c357851702a217fa0c7cc131876310c09b8029004e293438f96fd018a16b40c7416384862aa40138a4d187604dc01482690416310c61c81dd0b46304c08187690a9e058c2c480c50d5e0b060a8855e848730ec38a802904ce310c609810318761ac41058c38818b03140618c2c801300244ee4221898603ac12140098442002215dc17f0a7d080601f820085370b041f493b4851b01141604287914e0f4c10a421985e20a3414340978432025c14d8004855b0d641ad854281f71d2407d408f8586023a152c70b0bb902d626180b4822b09a408a41e590f2079214dc1290549078609481e085170a2c16a4285843e229c188839084bb10cc12e842e84d7125400e803d284e1c4c214845084bb0f8c1b84221865e0cec838407b821241fc15d906c8013002403d832d13b9081e88d84c7224d061e01383d28257095431b40db8256036c38a8bdc82572f740958b0717c64fcc5e78bbb0006291c1388b87083650fc9a18bd882572e1c5dd8be30006291c5ee812b10c62f3a095c2710d3620043e8842481b72f24180802717ba2f845f18bbb160e1074135812b0a3a036c5e7412b97764e7440387b315321074135812b148e4f042848bcf17a60cfc62f8bd717b206242d18115050904ae5dd841d273a200444193b50a3a2f3c33285ad17b1036e2d2873f270d035618e821480a725cc02988cf2cd100ae117802a818f19e40958c7d018e31b41388c9308361da49bf409781b61d841398207012e0352085c60b030d00d6274912c806300d47cb8031200d02e6085802d01721f12100c04510f2080402e81310b950336250807e806f0b24803803720ed02e605c844480570ab401540018226000406640e381c601220b1c7691c4a1eb2012c221178a547401281630a8908861108bc50dae0092110c221045e07240388098844301c46c68099039210ec5ab41ff92ca26c20e3c70b108d070637a8304812b156c459405d80ba02520bbc0411946017c0ff413185d6237a08bc17902e6009c0e081c70442066c345868910f206ec0bb8167022e0ac414d82b9001601e427187f908b2111446f869108fe50da08bc1bb2d72088434481bb2dfa05cc29d816702ee128c01381c1038e066c9808679224a126c2928bc50392165401388792dfa59c48908131273638a421e8c790426308480280ad0302089c08b8cb6805f449c873911d223e00bc7ca40c5818a0c1a10dc3b720c1085619a8fc924fa1ef4889420984120854222420b8b5a086a0b4c169045107360488212824b02a41f1825c8127024c16685a30b423432049cd07039a3482044c093024900ce0428879092e547404482ed0f06176cae987750d1209dc195848d0066018498d862701ce056412a85330c6e1fea019c03300f1056619b8375069e0472019c2ed0bb6091c34487750112021424b95d30a32092c17a8de702b20cac43c86410f2e09dc3c1951d0bc60c0c2e2868f1c76082c6e0833700661752181c5b929ad0bb60428300830b195c768846f0e49022624b80890656574c9f84089810a21e4176865729ae176c12382770866061430794c3011106160c2808505da195c2ed8277085e10cc00f824b094e574ca6b84972a3a1234b0283030613178c2a043038a6a15641b883e304f10bb62dc8185810a0612172c1a109ba26fa0d7c1af1fed0af6129839c841700142618519250a17a42618b6b04150426002951d20e500be72884e7104e2072005c00b076e03ac219813d24da4012005c0eb086604f41db904b208e19e47b5800507360424005903f0c2e401473c882b207a413401786f30a3d0426219813d00f20b8c07583b71ed6412c084901917662f2c5df8b9b1602159c30487e6801710cc09e83b701d648fc9568377204a40149aa8e791056002c826802f11b90a3ea7b92d2806b00e401a8f6284db003c2e6423b8c4e01ac1434157959209e2092c1250055051693f848b0c46055a015c14505da00ac0018a3904762a14136828f16be15a45818075273e1ea44018f47168900ae1478b5f028a00ac2b48a8516c62da45a296fd0b3a16b415e871716c100ae0a286ed16061b9c5b282ed051e2d7c36986ff113e20245a282ed0fd2)))) (q (q (ReplayFast.packedGroup 6 0x125403c92690222362403e81e70015004e0dd8079006e008466f8025046a3084018802f0146193c326839b05fe0194009801b004612c405d8451119e5bdc34582790e22349c053814f035a126c12a86a712a501960108037178a009404c8c21005e00c4051864f0c9a06ac260806700ca14ac2c585c513a60f4c97482ab0a45019601880a3005e3084012803700422f1432684c10c9e0bfc04c84db09be06ac43c82d70d16019443c80a70e9e0aac3b340678c9a130432782ff0042026426d84df035621e426e852505ae09e43b380652dee0aac11b83d280cb0bd41c782bd055a10b201bc02f006212b425480a30cd60084012809909b6137c327864d035621e43458079006e274c088943714261b2409583cd2d721ab4155847f00ca13f4a0e853d200a59c40b5819c806f1a2c0108099095a19ac26d84df0c9e19340d5887900f20f541e9874f00ea027c979941d0332019a012c0a3001a070c010801d092a00c401784db022e21e45c58025095207546e340258062028c01784db022e137c01b8021001a12542c1835b04720d2429e864d10f21304714858d0b162cec06c8024806f02b40d58031005e137c05184db022e00dc00681cb00421254327864d0cf2130c43c83cf0dda1dc4509816317161de4247809c815b028c0068031005e136c08b864f09060f24b0c4075a86e193c326866b0e9e4e6c15583850b8a1a9c2a6402f83de028c03a800d0d121a2c018864f0c9a130c0d5802110f2308469380ad12460434017807919be08d420d80a70556020c0d685870e22095435393d30b3a0aec24d40a79a4e337c20d823510f20f4c48789d30e22029a017c923184231e4210802f00f210ac1e682d90556062a056c0a31a4e2f1403a86890d1606ac0568d25015e31e415886b509a902be05680a31a4e308403a800d03562f1466f83d3083659c41a18b510a4502b601080310146349c6108075001a1a2c327864d10f2243c13c871119be08d420d80a785460eaa03acc2119be349c20d8021014607bc1cd8cdf184200c469388491002220c05680a700e902b63b4859d262216cc68d40a78086138a03accdf1a4a0a5c403879900de29a41388075014e344c07b811b017e138a053c59d0b664f4468d404f80fa013a051c021060100c610980211ba6535c018805b0d1619ac010887900f207bc088809f02f650dc97980bb251e07c42ae862d171609fc10482f7052a064a02dc68b29ae53dc33581ab004221e4087956d00c618fc31b85010cb201ac9cd9583119e24641ea80ff011e0a9c222817f103e25b439d92ca806319ac0108879001a125402d803f171607ba010c0270656000c03c8105004200c413e827a806300840578003001e02140538579014606ac013832b0cae130c46984e109b65bdc09e8c21005e1732010c085004e0cac0538003001e15e401883d300f202b4b7b80b1014606ac01040b1800613fc416967e815b000c0078085014e15e403c802700620f4c15480af014606ac19580ad053633fc59d9122815b0dfc119800f0006543c1f981ed0de2195c06f8868806300c40578003001e021405385790532009c1cd83c71da20984a5a813d2c52337c0e784428063000c00780a700f2028c119802707aa04d415c8545004e02bc0608003001e01e40538579079a0dfc05181ab06560e6c32b8757004e58a400b800f010a044c0189125093655ec032912119be2d5c6108add18f210d422182270c0606a480280ad0ffe134488e81f9022902be03c8105004e0cac0aa87d8814f01e408280270656000c05381550cad029e05381ab0146021403c82f3004e0cac057881b2ce102beb46874d00f20414013832b015d029e3a68079020a009c1958003014e195a057c003010a02c45e280a784fa595c9b840a38146003c00180af014e038406b827501ba0834a6d8079043215e2053c0af07e2029c21940af810a009c195812f001e09d413e826513120e6c057859d141e1c4414e8d2701ca337a057c027065604bc12580a30006003c2bc81b5014f0d642d540a3804e0cac00787550146029c4c48a0e814f028c013832b05f9028e00193ff0eb610bc051807905e60e640c395c10ccd028e3aa800f141d0086a1b800f013e01ac171802100ca028c93486572722137c4c4810105a100360a895d325be013ca6b94f7004e00340a88879274e016410984a70c6e095a027c027001a05444ae80590d1604f4327864d098606ac33c8879009e1bb41e58043006e284c21981eb013b18541034059815e029a027c1510d121a2c071895d001a04f4327864d0356009c43c804f0e9e03641e7967114d2308402c85b30b55016609e849b1f3a4d6c3ef82fb02320ed468d93d100e9013e0a893a7001a04f40d58027009e052404e9670809f1c4402786890d16003409e864f0c9a05441cd810d00b22ed424d8cdf1a4a0a5c40088830e66349a02cc13d035604dc1588ee500b104de02787110736009c43c83c5247e05b466f8d25052e200444181390d5e04da09cc72f1a4d04de2cd807281b30434344868b00f2193c32681ab043a04e44e98a0f01b20ad42e240e3801a009c5808bb3179606742a78bc304462f12006c273026e0034071818929ae07340d5807901020bc433f81408313054496f40e382a24b7c013827310f2038c3da844481c705449d3400d8356) (q (ReplayFast.packedGroup 6 0x2c00188790632547424a81e101de245c139803b0a66117a01dc00b04ba09e2016c00b0ab2000c43c8319000a547424a80ef00c254fc48b824b04e6129c21784330d3e37040a4401b8d161a24326864f000621e4005848d00760164148801b024e189c0d9923f071a03ec35c818b01e6087c883401b8c9a193c00188790076016434586890562002c00d823d0b8a06842cd85e30776555200dc48d0c9a193c00188790076016434586890562006c26e847705ca08ac30286a725ba178c118401b801600cc326864f000621e401d80590d161a2415882910986006c004811d005a3a345ce81a305661fc405e80a500f5006e00188790c9e1934005857f00761234002829100b21a2c34482b100660184261803f0bc607140b981bf0336006c30a8167051611440d280030cf2036c5ba8c3d017a0bbc06484c7018607a486f401b8016001424680030bc606fc0e2803f00c2581400d85b68077123434586890c9a193c00188790016001403087bd007617cc11e808b04aa0dc401f85e3038a0b4c0df81650172581201dc0030c9e1934344868b00c6002c002848d008e1ef403085c50502019435e803b032e010c3c986628087193c005864d0006123403180050d121a2c01980470b8a0684140803b032e1af4388898f2a4a14f42ce85b70016193400188790f2e1a2417a82590d6e0a141438043159a08d40a7965a8077000c246800b00c6001432688790f2e1a24345864f0f7a00cc02385c503420a0435e87110c4611cc1b583fd00764a3c1f3842700f2052402582590d6e54645008285050e010c11a859d0716596a01dc003091a002c03180050c9a1a2434585c505021af439485b3030214f42c0803d00761e4c228403b8016193c03180050f7a000c246864d10f21e5c344868b00c200cc02385c503420a0403286bd06d61ca42d9853d0b0202fc28b83fd0d5e1c44233803b0ca2036c5c28bdf0eca1cbc45588ad109e1f542a882df058e2eba01dc00b00c6001424680610d161714140864d000621e43cb86890c9e1ef40198047034201942d986bd0a7a160401e805d03460dac04b85170ae60ff4357871108e601bc1948467098600ec58280db148a2e145ef87650e5e22bc3cc8c51116d00ee00580bd06c201ec01d880b102e204c3d2885910d605742b8856d0b4e04ccb1385570eca552442640658d7a008a016c651034a036a011c87906e20dd41f1825f002a008c0168818808f21e400586e3008e13cc1c982590a320c446f3814880c7123434586890c9a193c00188790016189c03581b3247e181403180fb071a0514af1869d094e094412484db09be12b40b4842f06da034c039405b818e07f202cc00b0f2d014e469953e809f4ba410a4049aca21a0a021c4cb15ed00be01791a6806f40cc15f8f6e806300c48ba402d810e02dc0164031a30e0afc7d8402f9fa20afc8fe4025a25a002c1f240218a66158a00dc02710f20444059809e802705cc07a400d800a002e01083010026002c3ba81bb0042006ca90868900f2003493494370222067ca6b8025021a48fcab68387011e111413b8bb501260edc809807720210096005877502b6006ca908013037600842e98077004900360dd800b0eea056c006801b00261a240a69521004203a49ab92730ba601dc3ab8247068610bc012810d07f62e3c1db899714c63dc2012c77524e6092c9ab80e900f20b8c33c85230292060ca61901d1ee241ac30385668037006c009800b0eea06ec01081ab02b6174cae9935700ee4d6c0868603188e0edc7b8401b8356004c0058775037600840ad85d326ae01dc9ad852303065a1c8234013801616e43c1800b80420c0400980210356002c018801b004a59a200dc1bb0026043401781ab0086173403c801b0c9e193401b868900161a2c010887909c601640248a13004221e409582ab19a5012672c873507a9010e00981ab2282006c005804309be4ba449193db07a500be0dd8c20803701e400981ab006200bc024868b2cd2125c01b8689004250dc02780a901060a7c029801b02063422027c013035600c40179141009259a424b810d0d12002c3a9804f29ae04fa027cc2125d2010c3a2814d0b990126009802f006206acb3484970016016cb7b4037837630840098689006e15dc010800b037602640a581ab0b9a043404040378026008400581bb013206ac0408013021a06ec01b80430356008402785e700c655b4024404f8376004c01b868b0042013c14485bf00b1013e009810d0042010c34581ab0ea61b6c0eb80630093308402c82110b9900de0dd80210016026400981ab010200840058099006e06ac43c8385009e0fc403c804905e20aa4108857b054d013e3458037070e098c00581ab004221e41ea881f00f20ad430786cc806f002c1e9403183762f12017c00b065500960dc8098801706ec34580210016004c02c800d039600bc012800d039607241d38162805f0084005801300b21a2403c864f0c9a00340e5802503b6047c17885f302de013a012c0590d1201e4326826b01a2565a005c00d039200840d181ab0026002c194804d00b207d489689a920f5002e009800b001a072c0e181c900420074012875301fa004c0d5802100b200bc1708c78805f529c215864125fe069a012c68b001a072413194f729ae196402c956b0c1e13c2005c021001a) (ReplayFast.packedGroup 6 0x560228071002a54748874015804e4bda009c013002a01140948017170254741364017802e0ff424184c3002201145d9876f004e2a44137844910021f445c08025000604a400380392cb2012416e865d0cbe0b142bc929102ee0f04887401787fa01140948007004a009c5c08bbf1522032c26b8b01084e2ecc5d68bcb04de17ea00ac025002600540428b80802b00547e88f99001e3ec416d930b000d005600182831f32015c1b2836306963f1c7f182e91f09004e0098027010a12d40058fc680270114038926d004e12d488740118016004400181210d5204a4009800300520044385826d221e02843bc4011800600a4090800b001e1844a8e887f2616199c2bc8989025e004400382751da200c432982b705b618f465e802e80270054001802700f21c1c082800b010a004c13e910f252a1f3200ac003004e1c1c0058611221d004e01380030e0e00340c64007a01a001c1498014800f001ca8e8012802b07ec8338015000e40cc83281c120a10056003903306520ceca8d8ff6800f015c832800720a24d5499e812d052220ac7fb90671ede17ac00a8017048a0ddc1919026800f41940039061201a1bcc37c9067206636347b792b7035d005e828857d012a203480d92bb080e15d48134007a0c2005c003906703623fdc95b81b71ede06c47fb81a300324142003c1a320a2002c81981b1036e3fdc7b78007003300d4116901b02164192003c00b206606dc7b781b11fee068c0bb901b2066414402a90430672001c81383510189005e005903280131bec01380090601003600c8009800621e4005801d003e1e5c00482151a4a2f141df8cde8013000c43c86890d16007400f800b0f2e005c3278c211a4a349c3b2800909be136c010800d12ae29a4a8e8b571296346c011805f043a04c43d140098016000c18c801700060074693800b10f2007c3cb8d250eca0024344868b0c9e30840b6800d14d200ac0b88273003500ae5ab894b1a3616cc2718495284d008e6108319178a255c1d682ee802f005c00e821300121a24280800310f2002c0ff80218016081200fc0170012000c43c864d0246084a00ec00b0d164cec1024017802e002404840178012123400e80171a4d007634580030f0616e49ab807726b6086a00bc00d00de000c5348c2119be005c689401b8f6a074200cc0090919005e1388843270249ba009c03720c9002600e80090032000c00d8689003e0084011801329ae002c00b803310f21a2ca8e802b07c2129c31f812b0f2e0dd419b860101a900ae010801d0032000c00f84d910f2057a011c0ab2a8d008624b8018803f006400d94d70016005c00f401d802e006400d800b29ae007400fc48b00c2001200ec00b000a547400c86890012000c43c800b003a17a430787970402056200ec0190036011c32c4017803211c400584990066006c0048003003a005c0bf951b051e0a9409d81fd02a624dc209805a802f007400c801b08e200cc00480030bc6002c24c800302f2546c1478017126e04ec152401d803211c400584990066006c0048003003a544c00f819503b203ac2e0822101120144015401f8032006c00e8033003e17040e9853d0c1e15640ab401f803211c400580330036002400f86110c1e0dd419b805b0549007e004800b001a006400d94f708f211dca61865902c201743458079007a05f41f0823e803b006423c84770016126400d800900064ea4292800529ee00cc43c800b0a8214f4307828f0c6e16d4a618ac916f20904331804106d50066004800300160014a8e83192d6a077c00e803f0fca006424c81590c1e5764969836b003e4ea433195d10c461a3a00fc0030012002c00283190032077cb5a803f0fca1264a8e81591362125400f85f10c7e129ca9f401f8c1e0654001887909ba196412d802114010066005800306320014b5a803f136200746ac95111cc2535c0f7923d09b6371a004c003001600140218009003e12541f796b4801300ec345800b000a0184001800906325ad401f89b1094e0a84a888753005a4b72004c01b29ae00ec021868b0d12002c00280612a3a000c43c807903de122cad0800904f215640348309003210cc03c800510f2023400c86b70af610bc0a4824d1b81002603c800b0e160014a8e8ac902ea002401185e30c760932004c0790066002c002951d085610cc1d48143055e012c0f2814900124a1405a8c7c80771a2c344800b000a0184001862725c200ec00f87fb021e0ec402c81450ab2285c092403b800a189c97088790632365401d401f8036007a02cc62700160014970804300c21fec08783b1028a1564ade834d04f215242a240438d161a24005800500c2000c43c80430532189cac180e711a204ac934809a8087002c0028061000621e4021950b0f2e3474023c63f03dd010e345868904aa183c00580052a3a000c43c82b119120ca41b380430632146400d8033003e4a14a6b8e3b29862b24131814701e2094c12c8391059603b423883f90a7a17041d781f5046a29cc084910f221204ec65880f91345010e344868b05620d9c3078c8904aa002c0028061000621e4ae9931d136207cc021862301da1bac09585c507f214f40fb85c08087002c1b389b10d16183c002800304f22b2400d849505ce052201dc00500c2189cac1806d25c100b600580050ab200b4240847b29ae))) (q (ReplayFast.packedGroup 2 0x33c00085cd03ea1de2009c0090e16009c02296a50252000c0c24011a9f2002600487d9276a16e4004c045004e0024264804e8013002403f81070d5a009c03c943700c2017401f92692d1a0114b5280030cae11bc469830c80130114008806f002634943178009239d004e042800b0026005401392f71f8d) (q (ReplayFast.packedGroup 1 0x401396a50252000c3858d410cae061476880528003004c09480110012000c007951d0e16350432b80cd0986136c0128007009a00d423288170f2a) (ReplayFast.packedGroup 0 0x68301001600140388009008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37403 : (runProg 6 (evenMask 217) (s37403,get4 s37403 0) p37403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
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
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h18 h36 h48 h84 h86 h88 h96 h98 h104 h106 h108 h116 h118 h126
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37403 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R Z6904 u18 18),(R u1 Z3 1)⟩,⟨Z691,Z4626,(R (R Z7724 u108 108) u116 116),Z691⟩,⟨Z1502,(R (R Z5352 u86 86) u96 96),Z1502,Z1502⟩,⟨(R u113 Z2538 113),Z6148,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3800,(R Z7052 u18 18),(R Z167 u36 36)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4910 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1811,(R Z5558 u126 126),Z1811,Z1811⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z6311 u98 98),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4121 u84 84),(R Z7221 u18 18),(R u79 Z328 79)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5063 u36 36) u84 84),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2028 u104 104),(R (R Z5752 u96 96) u126 126),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3101,(R Z6556 u98 98),Z3101,Z3101⟩⟩,⟨⟨(R u106 Z505 106),Z4400,(R Z7463 u108 108),(R u106 Z505 106)⟩,⟨Z1370,(R (R (R Z5198 u36 36) u84 84) u86 86),Z1370,Z1370⟩,⟨Z2327,Z5984,Z2327,Z2327⟩,⟨Z3325,Z6737,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3649,Z6938,(R u65 Z27 65)⟩,⟨Z715,(R Z4716 u48 48),(R Z7836 u108 108),Z715⟩,⟨Z1518,(R (R (R Z5378 u36 36) u48 48) u86 86),Z1518,Z1518⟩,⟨(R u113 Z2633 113),(R Z6192 u18 18),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3866,Z7106,(R u1 Z200 1)⟩,⟨Z939,(R (R Z4941 u86 86) u96 96),Z939,Z939⟩,⟨Z1893,(R (R Z5604 u48 48) u96 96),Z1893,Z1893⟩,⟨(R u113 Z2947 113),Z6428,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4176 u48 48),(R (R Z7241 u18 18) u104 104),(R Z379 u24 24)⟩,⟨Z1283,(R Z5085 u86 86),Z1283,Z1283⟩,⟨(R Z2107 u42 42),(R (R Z5782 u36 36) u126 126),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3163 127),Z6608,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z562,(R Z4456 u48 48),(R Z7633 u98 98),Z562⟩,⟨Z1397,(R (R Z5234 u84 84) u126 126),Z1397,Z1397⟩,⟨Z2357,Z6028,Z2357,Z2357⟩,⟨Z3417,(R Z6763 u18 18),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3699,Z6984,(R u65 Z64 65)⟩,⟨(R u15 Z737 15),(R (R Z4774 u36 36) u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5415 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R Z6215 u18 18) u108 108),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z255,Z3990,(R Z7149 u116 116),Z255⟩,⟨(R Z995 u24 24),Z4986,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1923,(R Z5660 u96 96),Z1923,Z1923⟩,⟨Z2995,(R Z6476 u108 108),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z440 65),(R Z4248 u84 84),(R (R (R Z7273 u18 18) u104 104) u108 108),(R u65 Z440 65)⟩,⟨(R Z1314 u18 18),(R Z5137 u126 126),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z5825,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u63 Z3239 63),Z6660,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z594,(R (R Z4516 u36 36) u96 96),(R Z7657 u116 116),Z594⟩,⟨Z1413,(R (R Z5269 u36 36) u84 84),Z1413,Z1413⟩,⟨(R Z2398 u126 126),Z6071,(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨Z3498,(R Z6815 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3737,(R (R Z7017 u104 104) u108 108),(R u65 Z118 65)⟩,⟨(R u79 Z755 79),(R (R Z4858 u96 96) u126 126),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1735 u36 36),(R Z5531 u126 126),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u63 Z2814 63),Z6250,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z288,Z4068,(R Z7187 u18 18),Z288⟩,⟨(R (R (R Z1102 u18 18) u24 24) u54 54),(R Z5019 u36 36),(R (R (R Z1102 u18 18) u24 24) u54 54),(R (R (R Z1102 u18 18) u24 24) u54 54)⟩,⟨(R u118 Z1970 118),(R (R Z5715 u36 36) u96 96),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u127 Z3056 127),Z6519,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z485 u42 42),Z4316,(R Z7348 u108 108),(R Z485 u42 42)⟩,⟨Z1330,Z5160,Z1330,Z1330⟩,⟨(R Z2237 u108 108),(R Z5864 u48 48),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3263 127),Z6713,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4568 u36 36),(R Z7691 u98 98),(R u79 Z645 79)⟩,⟨Z1479,(R Z5310 u84 84),Z1479,Z1479⟩,⟨(R u49 Z2515 49),(R Z6104 u18 18),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3557,(R (R Z6864 u104 104) u108 108),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3619,(R Z6908 u18 18),(R u1 Z8 1)⟩,⟨Z703,Z4674,(R (R Z7741 u98 98) u104 104),Z703⟩,⟨Z1506,(R Z5361 u86 86),Z1506,Z1506⟩,⟨(R u49 Z2543 49),(R Z6160 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z178,Z3831,Z7070,Z178⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4921 u84 84) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1815,(R Z5573 u48 48),Z1815,Z1815⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z6330 u108 108),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u79 Z340 79),Z4136,(R (R Z7228 u18 18) u98 98),(R u79 Z340 79)⟩,⟨Z1256,(R (R Z5072 u84 84) u126 126),Z1256,Z1256⟩,⟨Z2040,(R (R Z5757 u36 36) u48 48),Z2040,Z2040⟩,⟨(R Z3120 u108 108),(R Z6566 u98 98),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z519 15),Z4413,(R (R Z7480 u108 108) u116 116),(R u15 Z519 15)⟩,⟨Z1377,(R Z5208 u84 84),Z1377,Z1377⟩,⟨Z2331,(R Z5991 u98 98),Z2331,Z2331⟩,⟨Z3351,Z6744,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3666,(R Z6966 u108 108),(R u65 Z31 65)⟩,⟨Z719,Z4733,Z719,Z719⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5384 u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R Z2645 u116 116),(R Z6199 u18 18),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z218,Z3875,Z7117,Z218⟩,⟨Z960,(R Z4949 u86 86),Z960,Z960⟩,⟨Z1899,(R Z5612 u36 36),Z1899,Z1899⟩,⟨(R u113 Z2956 113),(R Z6440 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4188 u126 126),(R Z7247 u18 18),(R u88 Z391 88)⟩,⟨Z1288,(R Z5104 u96 96),Z1288,Z1288⟩,⟨(R u106 Z2113 106),(R (R Z5788 u36 36) u126 126),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3175 u126 126),Z6616,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z574,(R Z4468 u126 126),Z7637,Z574⟩,⟨Z1401,(R Z5245 u84 84),Z1401,Z1401⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z6036 u18 18),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3434,Z6781,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3706,Z6988,(R Z87 u98 98)⟩,⟨(R u79 Z743 79),(R (R Z4789 u36 36) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1630 u24 24),(R Z5432 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2744 113),(R Z6220 u18 18),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z264,(R Z4008 u96 96),(R Z7157 u104 104),Z264⟩,⟨Z1027,(R Z4998 u48 48),Z1027,Z1027⟩,⟨Z1928,(R (R Z5671 u36 36) u126 126),Z1928,Z1928⟩,⟨(R u106 Z3007 106),Z6492,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4258 u86 86),(R (R Z7283 u18 18) u108 108),(R u65 Z449 65)⟩,⟨Z1318,(R Z5145 u96 96),Z1318,Z1318⟩,⟨Z2191,Z5829,Z2191,Z2191⟩,⟨(R u127 Z3248 127),Z6672,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z605,(R Z4532 u96 96),(R Z7664 u116 116),Z605⟩,⟨Z1430,(R (R Z5275 u36 36) u84 84),Z1430,Z1430⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6082 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3512,(R Z6824 u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3745,(R Z7027 u108 108),(R u65 Z129 65)⟩,⟨(R u15 Z760 15),(R (R Z4864 u36 36) u48 48),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1782,(R Z5536 u96 96),Z1782,Z1782⟩,⟨(R u127 Z2837 127),Z6260,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4080 u96 96),(R (R Z7192 u18 18) u98 98),(R Z296 u86 86)⟩,⟨(R Z1154 u24 24),Z5030,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1980,(R Z5723 u96 96),Z1980,Z1980⟩,⟨(R u127 Z3063 127),(R Z6535 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z491,Z4334,(R Z7354 u98 98),Z491⟩,⟨Z1334,(R Z5164 u126 126),Z1334,Z1334⟩,⟨Z2252,(R Z5886 u18 18),Z2252,Z2252⟩,⟨(R u63 Z3268 63),Z6719,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4576 u36 36) u48 48),Z7697,(R u79 Z656 79)⟩,⟨Z1483,(R (R Z5323 u48 48) u86 86),Z1483,Z1483⟩,⟨(R u113 Z2526 113),Z6120,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3572,(R Z6877 u108 108),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R (R Z6912 u18 18) u108 108),(R u65 Z19 65)⟩,⟨Z707,Z4684,(R (R (R Z7749 u98 98) u104 104) u108 108),Z707⟩,⟨Z1510,(R (R (R Z5369 u48 48) u86 86) u96 96),Z1510,Z1510⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z6174 u18 18),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨(R Z188 u84 84),Z3847,(R Z7075 u104 104),(R Z188 u84 84)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z4927 u36 36) u84 84),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R Z5582 u48 48),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u49 Z2920 49),Z6404,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4146 u96 96),(R Z7232 u18 18),(R u79 Z346 79)⟩,⟨Z1262,(R Z5076 u86 86),Z1262,Z1262⟩,⟨(R Z2053 u36 36),(R Z5763 u36 36),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3124,(R Z6576 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z543 79),(R Z4426 u96 96),Z7577,(R u79 Z543 79)⟩,⟨Z1388,(R (R Z5212 u36 36) u84 84),Z1388,Z1388⟩,⟨Z2341,(R Z6003 u104 104),Z2341,Z2341⟩,⟨Z3359,(R Z6749 u18 18),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3686,Z6974,(R u1 Z36 1)⟩,⟨Z723,(R Z4751 u84 84),Z723,Z723⟩,⟨(R (R Z1551 u86 86) u126 126),(R (R Z5389 u86 86) u126 126),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R Z2668 u36 36),(R Z6204 u18 18),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3879,Z7122,(R u65 Z227 65)⟩,⟨(R Z964 u84 84),(R Z4968 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1906,(R Z5621 u48 48),Z1906,Z1906⟩,⟨Z2966,(R Z6456 u98 98),Z2966,Z2966⟩⟩,⟨⟨Z406,(R (R Z4210 u84 84) u96 96),(R (R (R Z7252 u18 18) u98 98) u108 108),Z406⟩,⟨Z1294,Z5113,Z1294,Z1294⟩,⟨Z2135,(R Z5803 u48 48),Z2135,Z2135⟩,⟨Z3200,(R Z6632 u104 104),Z3200,Z3200⟩⟩,⟨⟨Z581,Z4482,Z7642,Z581⟩,⟨Z1405,(R (R Z5257 u84 84) u126 126),Z1405,Z1405⟩,⟨Z2378,Z6054,Z2378,Z2378⟩,⟨Z3455,(R Z6786 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3722,(R (R Z6994 u98 98) u104 104),(R u1 Z91 1)⟩,⟨(R u79 Z747 79),(R Z4822 u48 48),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5484 u48 48),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R u118 Z2800 118) u126 126),(R Z6230 u18 18),(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩⟩,⟨⟨Z271,Z4028,(R Z7175 u18 18),Z271⟩,⟨(R Z1070 u86 86),(R (R Z5008 u48 48) u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1935,Z5693,Z1935,Z1935⟩,⟨(R u63 Z3019 63),Z6500,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z459,(R (R Z4272 u86 86) u96 96),(R (R Z7291 u18 18) u116 116),Z459⟩,⟨Z1322,(R Z5149 u36 36),Z1322,Z1322⟩,⟨Z2210,(R (R Z5834 u48 48) u126 126),Z2210,Z2210⟩,⟨(R u127 Z3252 127),(R (R Z6680 u108 108) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4540 u48 48) u96 96),(R Z7672 u104 104),(R Z614 u108 108)⟩,⟨(R Z1444 u84 84),(R (R Z5288 u48 48) u84 84),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6090 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3528,(R Z6832 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z146,Z3765,(R Z7040 u18 18),Z146⟩,⟨(R u15 Z766 15),(R Z4879 u48 48),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1796,(R Z5540 u96 96),Z1796,Z1796⟩,⟨(R u127 Z2847 127),Z6280,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z300,Z4098,(R (R Z7199 u18 18) u116 116),Z300⟩,⟨(R u88 Z1161 88),(R Z5043 u48 48),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2001,(R (R Z5728 u48 48) u96 96),Z2001,Z2001⟩,⟨Z3083,(R Z6540 u98 98),Z3083,Z3083⟩⟩,⟨⟨Z497,(R Z4354 u48 48),Z7423,Z497⟩,⟨Z1338,Z5178,Z1338,Z1338⟩,⟨(R (R (R Z2268 u36 36) u42 42) u48 48),Z5956,(R (R (R Z2268 u36 36) u42 42) u48 48),(R (R (R Z2268 u36 36) u42 42) u48 48)⟩,⟨(R u127 Z3295 127),(R Z6726 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4592,(R Z7705 u104 104),(R u79 Z660 79)⟩,⟨Z1493,(R (R Z5336 u48 48) u86 86),Z1493,Z1493⟩,⟨(R u113 Z2530 113),(R Z6132 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3589,Z6889,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,Z6921,(R u65 Z23 65)⟩,⟨Z711,(R Z4696 u48 48),(R Z7799 u104 104),Z711⟩,⟨Z1514,(R (R Z5373 u36 36) u86 86),Z1514,Z1514⟩,⟨(R u49 Z2598 49),(R Z6186 u18 18),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3859,Z7096,(R Z192 u84 84)⟩,⟨Z917,(R Z4935 u84 84),Z917,Z917⟩,⟨Z1871,(R Z5587 u96 96),Z1871,Z1871⟩,⟨(R u49 Z2932 49),Z6416,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z368,Z4158,(R Z7237 u18 18),Z368⟩,⟨Z1268,(R Z5080 u86 86),Z1268,Z1268⟩,⟨Z2095,(R (R Z5778 u36 36) u126 126),Z2095,Z2095⟩,⟨(R u63 Z3128 63),(R Z6592 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4436,(R Z7596 u98 98),(R u79 Z551 79)⟩,⟨Z1393,(R (R Z5224 u84 84) u96 96),Z1393,Z1393⟩,⟨Z2345,(R Z6012 u108 108),Z2345,Z2345⟩,⟨Z3397,(R (R Z6757 u18 18) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3692,(R Z6979 u116 116),(R u1 Z42 1)⟩,⟨(R u15 Z731 15),Z4759,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5409 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2719 49),(R Z6210 u18 18),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3885,(R Z7129 u98 98),(R u65 Z238 65)⟩,⟨Z978,Z4977,Z978,Z978⟩,⟨Z1918,(R Z5648 u48 48),Z1918,Z1918⟩,⟨(R Z2989 u42 42),(R Z6468 u104 104),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4230 u84 84),(R Z7259 u18 18),(R u1 Z415 1)⟩,⟨Z1301,(R Z5128 u36 36),Z1301,Z1301⟩,⟨(R u106 Z2181 106),(R Z5812 u48 48),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3234 63),(R (R Z6643 u104 104) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z586,(R Z4500 u48 48),(R Z7646 u98 98),Z586⟩,⟨Z1409,(R (R Z5265 u84 84) u96 96),Z1409,Z1409⟩,⟨(R u106 Z2385 106),(R Z6062 u98 98),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3462,(R Z6808 u98 98),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3729,(R Z7009 u104 104),(R u1 Z104 1)⟩,⟨(R u79 Z751 79),(R Z4839 u36 36),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5512,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),Z6242,(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩⟩,⟨⟨Z277,Z4052,(R (R Z7181 u18 18) u104 104),Z277⟩,⟨Z1075,(R Z5015 u36 36),Z1075,Z1075⟩,⟨(R Z1948 u54 54),(R (R Z5708 u36 36) u96 96),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u127 Z3045 127),(R Z6508 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4298 u48 48) u86 86),Z7332,(R Z481 u42 42)⟩,⟨Z1326,(R Z5155 u36 36),Z1326,Z1326⟩,⟨Z2229,(R Z5856 u126 126),Z2229,Z2229⟩,⟨(R u127 Z3256 127),Z6700,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z618,(R (R Z4550 u96 96) u126 126),(R Z7686 u116 116),Z618⟩,⟨Z1452,(R Z5305 u84 84),Z1452,Z1452⟩,⟨(R Z2504 u104 104),Z6099,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3538,Z6838,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3793,(R Z7045 u18 18),(R Z163 u36 36)⟩,⟨(R u79 Z789 79),(R Z4899 u48 48),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1800,(R (R Z5547 u36 36) u48 48),Z1800,Z1800⟩,⟨Z2859,Z6292,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z314 15),(R Z4107 u48 48),(R (R Z7217 u18 18) u98 98),(R u15 Z314 15)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z5054,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2019,(R (R Z5748 u48 48) u96 96),Z2019,Z2019⟩,⟨Z3091,(R Z6548 u98 98),Z3091,Z3091⟩⟩,⟨⟨(R u106 Z501 106),(R Z4380 u96 96),(R Z7431 u116 116),(R u106 Z501 106)⟩,⟨Z1343,(R Z5192 u126 126),Z1343,Z1343⟩,⟨Z2318,(R Z5964 u18 18),Z2318,Z2318⟩,⟨Z3317,(R Z6731 u18 18),Z3317,Z3317⟩⟩,⟨⟨Z680,(R Z4608 u48 48),(R (R Z7713 u104 104) u108 108),Z680⟩,⟨Z1497,(R (R Z5341 u86 86) u96 96),Z1497,Z1497⟩,⟨(R u113 Z2534 113),Z6140,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3595,(R Z6896 u108 108),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,(R Z6905 u18 18),(R u1 Z4 1)⟩,⟨Z694,Z4628,(R Z7726 u108 108),Z694⟩,⟨Z1503,(R (R Z5353 u36 36) u86 86),Z1503,Z1503⟩,⟨(R u113 Z2539 113),(R Z6150 u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z172,Z3823,Z7057,Z172⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4911 u36 36),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1812,(R Z5562 u48 48),Z1812,Z1812⟩,⟨(R (R Z2882 u24 24) u54 54),(R Z6312 u98 98),(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4122 u84 84),(R (R Z7222 u18 18) u108 108),(R u79 Z331 79)⟩,⟨Z1235,(R Z5064 u84 84),Z1235,Z1235⟩,⟨Z2029,(R Z5753 u36 36),Z2029,Z2029⟩,⟨Z3110,(R (R Z6558 u98 98) u116 116),Z3110,Z3110⟩⟩,⟨⟨Z506,Z4404,(R Z7465 u116 116),Z506⟩,⟨Z1371,(R (R Z5199 u84 84) u86 86),Z1371,Z1371⟩,⟨Z2328,Z5985,Z2328,Z2328⟩,⟨Z3326,(R Z6738 u98 98),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3661,Z6959,(R u65 Z28 65)⟩,⟨Z716,(R (R Z4718 u48 48) u126 126),(R (R Z7847 u108 108) u116 116),Z716⟩,⟨Z1519,(R (R Z5379 u36 36) u86 86),Z1519,Z1519⟩,⟨(R u113 Z2634 113),(R (R Z6194 u18 18) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3868,Z7107,(R u1 Z201 1)⟩,⟨Z940,(R (R Z4942 u36 36) u86 86),Z940,Z940⟩,⟨Z1894,(R Z5606 u96 96),Z1894,Z1894⟩,⟨(R u113 Z2952 113),(R Z6430 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u88 Z382 88),Z4178,(R (R Z7243 u18 18) u108 108),(R u88 Z382 88)⟩,⟨Z1285,(R Z5086 u86 86),Z1285,Z1285⟩,⟨(R Z2108 u42 42),(R (R Z5783 u36 36) u48 48),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3164 127),(R Z6611 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z565,Z4460,Z7634,Z565⟩,⟨Z1398,(R Z5235 u84 84),Z1398,Z1398⟩,⟨Z2358,Z6032,Z2358,Z2358⟩,⟨Z3418,Z6768,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3701,(R Z6985 u104 104),(R u65 Z66 65)⟩,⟨(R u15 Z738 15),(R Z4775 u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1627 u24 24),(R (R Z5416 u86 86) u126 126),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2738 113),(R (R Z6216 u18 18) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z261,Z3996,Z7151,Z261⟩,⟨(R (R Z996 u18 18) u24 24),(R Z4987 u48 48),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z1924,(R Z5661 u96 96),Z1924,Z1924⟩,⟨(R u106 Z3001 106),(R Z6482 u116 116),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4250 u84 84) u126 126),(R (R (R Z7275 u18 18) u104 104) u116 116),(R u65 Z441 65)⟩,⟨Z1315,(R (R Z5138 u36 36) u96 96),Z1315,Z1315⟩,⟨(R u106 (R Z2187 u98 98) 106),Z5826,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u63 Z3240 63),(R Z6663 u116 116),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z599,(R Z4520 u96 96),(R Z7660 u104 104),Z599⟩,⟨Z1414,(R (R Z5272 u36 36) u84 84),Z1414,Z1414⟩,⟨Z2401,(R Z6075 u104 104),Z2401,Z2401⟩,⟨Z3505,Z6817,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3738,(R Z7018 u104 104),(R u65 Z126 65)⟩,⟨(R u79 Z757 79),(R Z4859 u36 36),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5532 u36 36) u96 96),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u63 Z2815 63),Z6252,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z291,Z4070,(R Z7189 u18 18),Z291⟩,⟨Z1129,(R (R Z5020 u36 36) u126 126),Z1129,Z1129⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R (R Z5716 u36 36) u96 96) u126 126),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u127 Z3057 127),Z6520,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z486,Z4320,Z7349,Z486⟩,⟨Z1331,(R Z5161 u48 48),Z1331,Z1331⟩,⟨(R Z2238 u108 108),(R (R Z5865 u48 48) u126 126),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3264,(R Z6714 u18 18),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z646 79),(R Z4570 u36 36),(R (R Z7692 u98 98) u108 108),(R u79 Z646 79)⟩,⟨Z1480,(R (R Z5312 u84 84) u126 126),Z1480,Z1480⟩,⟨(R u49 Z2518 49),Z6106,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3560,(R Z6868 u104 104),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R Z6909 u18 18),(R u1 Z9 1)⟩,⟨Z704,Z4676,(R (R Z7743 u98 98) u108 108),Z704⟩,⟨Z1507,(R (R Z5362 u86 86) u126 126),Z1507,Z1507⟩,⟨(R u49 Z2544 49),Z6168,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z180,Z3832,Z7071,Z180⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4923 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1817,(R Z5577 u48 48),Z1817,Z1817⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6336,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u79 Z341 79),Z4138,(R Z7229 u18 18),(R u79 Z341 79)⟩,⟨Z1259,(R Z5073 u86 86),Z1259,Z1259⟩,⟨Z2046,(R Z5759 u36 36),Z2046,Z2046⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6567 u98 98),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z530 15),Z4415,(R Z7568 u98 98),(R u15 Z530 15)⟩,⟨Z1381,(R Z5209 u84 84),Z1381,Z1381⟩,⟨Z2338,(R Z5992 u98 98),Z2338,Z2338⟩,⟨Z3352,(R Z6745 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3668,Z6970,(R u65 Z32 65)⟩,⟨Z720,(R Z4740 u96 96),Z720,Z720⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R Z5386 u48 48) u86 86),(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,⟨Z2654,(R Z6200 u18 18),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z221 65),Z3876,(R Z7118 u98 98),(R u65 Z221 65)⟩,⟨Z961,(R Z4950 u86 86),Z961,Z961⟩,⟨Z1900,(R (R Z5613 u36 36) u48 48),Z1900,Z1900⟩,⟨(R u113 Z2958 113),Z6448,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4190 u84 84) u86 86),(R (R Z7249 u18 18) u98 98),(R u88 Z393 88)⟩,⟨Z1289,(R Z5105 u36 36),Z1289,Z1289⟩,⟨(R u106 Z2115 106),Z5791,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3196,(R Z6619 u116 116),Z3196,Z3196⟩⟩,⟨⟨Z576,(R Z4470 u96 96),(R Z7638 u108 108),Z576⟩,⟨Z1402,(R (R Z5247 u84 84) u96 96),Z1402,Z1402⟩,⟨(R Z2373 u42 42),Z6038,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3437,Z6782,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z88,Z3716,(R Z6989 u116 116),Z88⟩,⟨(R u79 Z744 79),(R (R Z4795 u48 48) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1631 u24 24),(R Z5462 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2745 113),(R (R Z6222 u18 18) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z267,(R Z4009 u36 36),(R (R Z7164 u108 108) u116 116),Z267⟩,⟨Z1048,(R (R Z5002 u36 36) u96 96),Z1048,Z1048⟩,⟨Z1929,(R Z5676 u48 48),Z1929,Z1929⟩,⟨(R u106 Z3011 106),(R Z6494 u98 98),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4260 u86 86),(R (R (R Z7284 u18 18) u108 108) u116 116),(R u65 Z450 65)⟩,⟨Z1319,(R Z5146 u96 96),Z1319,Z1319⟩,⟨Z2192,Z5830,Z2192,Z2192⟩,⟨(R u127 Z3249 127),(R Z6675 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z608,(R Z4534 u96 96),(R (R Z7668 u104 104) u108 108),Z608⟩,⟨Z1436,(R (R (R Z5276 u36 36) u84 84) u126 126),Z1436,Z1436⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6083 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3517,(R Z6829 u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3746,(R (R Z7028 u108 108) u116 116),(R u65 Z130 65)⟩,⟨(R u15 Z761 15),(R Z4866 u36 36),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1786 u36 36),(R Z5537 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2840 127),Z6264,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4084 u36 36),(R Z7194 u18 18),(R Z297 u86 86)⟩,⟨(R u88 Z1156 88),Z5031,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1984,(R (R Z5724 u96 96) u126 126),Z1984,Z1984⟩,⟨Z3068,(R Z6536 u98 98),Z3068,Z3068⟩⟩,⟨⟨(R u106 Z492 106),Z4336,(R (R Z7389 u108 108) u116 116),(R u106 Z492 106)⟩,⟨Z1335,Z5166,Z1335,Z1335⟩,⟨(R (R (R Z2263 u36 36) u42 42) u48 48),(R Z5887 u18 18),(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R (R Z2263 u36 36) u42 42) u48 48)⟩,⟨(R u63 Z3269 63),Z6720,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4580 u36 36),(R Z7698 u104 104),(R u79 Z657 79)⟩,⟨Z1490,(R Z5328 u86 86),Z1490,Z1490⟩,⟨(R u113 Z2527 113),Z6124,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3575,(R Z6884 u18 18),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R Z6913 u18 18),(R u65 Z20 65)⟩,⟨Z708,Z4688,(R (R Z7750 u98 98) u104 104),Z708⟩,⟨Z1511,(R (R Z5370 u86 86) u96 96),Z1511,Z1511⟩,⟨(R u113 Z2576 113),(R Z6176 u18 18),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z189,Z3848,(R Z7077 u108 108),Z189⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4928 u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R Z5583 u48 48) u126 126),(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116)⟩,⟨(R u49 Z2921 49),Z6408,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z353,(R Z4148 u96 96),(R (R Z7233 u18 18) u108 108),Z353⟩,⟨Z1264,(R (R Z5077 u86 86) u96 96),Z1264,Z1264⟩,⟨(R (R Z2055 u36 36) u48 48),(R (R Z5764 u36 36) u48 48),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u63 Z3125 63),Z6580,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4428 u96 96),Z7582,(R u79 Z544 79)⟩,⟨Z1389,(R (R Z5218 u48 48) u84 84),Z1389,Z1389⟩,⟨Z2342,Z6008,Z2342,Z2342⟩,⟨Z3370,(R Z6752 u18 18),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,(R Z6975 u104 104),(R u1 Z37 1)⟩,⟨(R u15 Z726 15),(R Z4752 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R Z1552 u86 86) u96 96) u126 126),(R (R Z5393 u48 48) u86 86),(R (R (R Z1552 u86 86) u96 96) u126 126),(R (R (R Z1552 u86 86) u96 96) u126 126)⟩,⟨(R Z2670 u36 36),(R (R Z6206 u18 18) u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3880,(R Z7123 u108 108),(R u65 Z232 65)⟩,⟨(R Z965 u84 84),(R Z4969 u36 36),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1911,(R Z5628 u48 48),Z1911,Z1911⟩,⟨Z2976,Z6460,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4212 u84 84) u96 96),(R (R Z7253 u18 18) u98 98),(R u1 Z408 1)⟩,⟨Z1295,(R Z5114 u126 126),Z1295,Z1295⟩,⟨(R u106 Z2168 106),(R Z5806 u126 126),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z3201 u54 54),(R (R Z6635 u104 104) u108 108),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z582,Z4492,(R Z7643 u98 98),Z582⟩,⟨Z1406,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1406,Z1406⟩,⟨(R u106 Z2379 106),Z6056,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3456,(R Z6788 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3725,(R (R Z6996 u98 98) u108 108),(R u1 Z92 1)⟩,⟨(R u79 Z748 79),Z4824,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5509,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),(R Z6231 u18 18),(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩⟩,⟨⟨Z272,(R Z4034 u48 48),(R Z7176 u18 18),Z272⟩,⟨(R Z1071 u86 86),(R Z5009 u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1937,(R Z5694 u48 48),Z1937,Z1937⟩,⟨(R u63 Z3024 63),Z6503,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z460,(R Z4284 u86 86),Z7295,Z460⟩,⟨Z1323,(R Z5151 u36 36),Z1323,Z1323⟩,⟨Z2211,(R Z5853 u48 48),Z2211,Z2211⟩,⟨(R u127 Z3253 127),(R Z6686 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4542 u96 96),(R (R Z7679 u108 108) u116 116),(R Z615 u108 108)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5290 u84 84),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6091 u116 116),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3530,(R Z6834 u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z149,Z3771,(R Z7041 u18 18),Z149⟩,⟨(R u79 Z785 79),Z4889,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1797,(R (R Z5541 u96 96) u126 126),Z1797,Z1797⟩,⟨(R u127 Z2849 127),(R Z6282 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4100,(R Z7201 u18 18),(R u15 Z305 15)⟩,⟨(R u88 Z1162 88),(R Z5047 u48 48),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2002,(R Z5738 u96 96),Z2002,Z2002⟩,⟨Z3085,(R (R Z6543 u98 98) u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u106 Z498 106),(R Z4356 u48 48),Z7426,(R u106 Z498 106)⟩,⟨Z1339,(R Z5179 u48 48),Z1339,Z1339⟩,⟨Z2295,Z5960,Z2295,Z2295⟩,⟨(R u127 Z3296 127),Z6727,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z669,Z4600,Z7706,Z669⟩,⟨Z1494,(R Z5338 u86 86),Z1494,Z1494⟩,⟨(R u113 Z2531 113),Z6136,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3591,Z6890,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,(R Z6925 u104 104),(R u65 Z24 65)⟩,⟨Z712,(R Z4712 u48 48),(R (R (R Z7824 u104 104) u108 108) u116 116),Z712⟩,⟨Z1515,(R (R Z5374 u36 36) u86 86),Z1515,Z1515⟩,⟨(R u49 Z2607 49),(R Z6188 u18 18),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3860,Z7099,(R Z193 u84 84)⟩,⟨Z922,(R (R Z4936 u84 84) u126 126),Z922,Z922⟩,⟨Z1873,Z5596,Z1873,Z1873⟩,⟨(R u113 Z2940 113),Z6419,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z374 u24 24),Z4168,(R (R Z7238 u18 18) u98 98),(R Z374 u24 24)⟩,⟨Z1273,(R Z5082 u86 86),Z1273,Z1273⟩,⟨Z2096,(R (R Z5779 u36 36) u48 48),Z2096,Z2096⟩,⟨(R u63 Z3136 63),Z6600,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4448,(R Z7617 u104 104),(R u79 Z555 79)⟩,⟨Z1394,(R (R Z5225 u36 36) u84 84),Z1394,Z1394⟩,⟨Z2347,Z6016,Z2347,Z2347⟩,⟨Z3399,(R (R Z6759 u18 18) u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3694,Z6981,(R u1 Z44 1)⟩,⟨(R u15 Z732 15),Z4766,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5412 u48 48) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6211 u18 18),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u65 Z239 65),Z3886,(R (R Z7134 u98 98) u116 116),(R u65 Z239 65)⟩,⟨Z979,(R Z4980 u96 96),Z979,Z979⟩,⟨Z1919,(R (R Z5653 u36 36) u96 96),Z1919,Z1919⟩,⟨(R Z2990 u42 42),Z6472,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4238 u48 48) u84 84),(R (R Z7260 u18 18) u108 108),(R u1 Z426 1)⟩,⟨Z1304,(R Z5134 u48 48),Z1304,Z1304⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R Z5813 u48 48) u126 126),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u63 Z3235 63),(R (R Z6644 u104 104) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z588,Z4506,(R (R Z7647 u98 98) u108 108),Z588⟩,⟨Z1410,(R (R Z5266 u84 84) u96 96),Z1410,Z1410⟩,⟨(R u106 Z2387 106),(R Z6063 u98 98),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3463,(R Z6811 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3730,Z7010,(R u65 Z115 65)⟩,⟨(R u79 Z752 79),(R (R Z4849 u36 36) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5519,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),Z6244,(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩⟩,⟨⟨Z282,(R Z4054 u84 84),(R (R Z7183 u18 18) u108 108),Z282⟩,⟨Z1084,(R Z5016 u36 36),Z1084,Z1084⟩,⟨(R u118 Z1958 118),(R (R Z5709 u36 36) u96 96),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u127 Z3049 127),Z6512,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4300 u48 48) u86 86),(R Z7336 u104 104),(R Z482 u42 42)⟩,⟨Z1327,(R (R Z5156 u36 36) u126 126),Z1327,Z1327⟩,⟨Z2230,(R Z5857 u48 48),Z2230,Z2230⟩,⟨(R u127 Z3257 127),(R Z6706 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4552 u96 96) u126 126),(R Z7688 u98 98),(R u15 Z621 15)⟩,⟨Z1470,(R (R Z5307 u48 48) u84 84),Z1470,Z1470⟩,⟨(R (R Z2505 u104 104) u108 108),Z6100,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3539,(R Z6840 u98 98),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3794,(R (R Z7046 u18 18) u104 104),(R Z164 u36 36)⟩,⟨(R u79 Z791 79),(R (R Z4900 u48 48) u126 126),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1808,(R (R Z5550 u36 36) u126 126),Z1808,Z1808⟩,⟨Z2865,Z6300,Z2865,Z2865⟩⟩,⟨⟨(R u15 Z315 15),(R Z4108 u48 48),(R Z7218 u18 18),(R u15 Z315 15)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5057 u84 84) u86 86),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2024 u104 104),(R (R (R Z5749 u48 48) u96 96) u126 126),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3093,(R (R Z6551 u98 98) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z502,(R Z4384 u36 36),Z7436,Z502⟩,⟨Z1364,(R (R Z5193 u84 84) u86 86),Z1364,Z1364⟩,⟨Z2319,Z5966,Z2319,Z2319⟩,⟨Z3318,Z6732,Z3318,Z3318⟩⟩,⟨⟨Z688,Z4612,(R Z7714 u104 104),Z688⟩,⟨Z1499,(R Z5343 u86 86),Z1499,Z1499⟩,⟨(R u113 Z2535 113),(R Z6142 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3596,(R Z6898 u116 116),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3617,(R Z6906 u18 18),(R u1 Z5 1)⟩,⟨Z695,(R Z4634 u48 48),(R Z7727 u116 116),Z695⟩,⟨Z1504,(R Z5354 u86 86),Z1504,Z1504⟩,⟨(R u113 Z2540 113),(R Z6152 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z174,Z3829,Z7059,Z174⟩,⟨(R u49 (R u1 Z831 1) 49),Z4912,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1813,Z5564,Z1813,Z1813⟩,⟨(R (R Z2883 u24 24) u54 54),Z6320,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4126 u86 86),(R Z7226 u18 18),(R u79 Z334 79)⟩,⟨Z1236,(R (R Z5069 u48 48) u84 84),Z1236,Z1236⟩,⟨Z2033,(R Z5755 u36 36),Z2033,Z2033⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z6559 u98 98) u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z512,(R Z4406 u48 48),Z7467,Z512⟩,⟨Z1375,(R (R (R Z5204 u48 48) u84 84) u86 86),Z1375,Z1375⟩,⟨Z2329,Z5988,Z2329,Z2329⟩,⟨Z3327,(R Z6741 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3663,Z6960,(R u65 Z29 65)⟩,⟨Z717,(R (R Z4720 u48 48) u126 126),Z717,Z717⟩,⟨Z1520,(R (R Z5380 u36 36) u86 86),Z1520,Z1520⟩,⟨(R u113 Z2635 113),(R (R Z6195 u18 18) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3873,(R Z7113 u108 108),(R u1 Z206 1)⟩,⟨Z941,(R Z4943 u86 86),Z941,Z941⟩,⟨Z1896,(R Z5608 u36 36),Z1896,Z1896⟩,⟨(R u113 Z2953 113),(R Z6432 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u88 Z385 88),Z4184,(R Z7244 u18 18),(R u88 Z385 88)⟩,⟨Z1286,(R (R Z5087 u86 86) u126 126),Z1286,Z1286⟩,⟨(R u106 Z2110 106),(R (R Z5784 u36 36) u48 48),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3165 127),(R Z6612 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z567,Z4464,Z7635,Z567⟩,⟨Z1399,(R (R Z5236 u84 84) u96 96),Z1399,Z1399⟩,⟨Z2368,(R Z6034 u18 18),Z2368,Z2368⟩,⟨Z3420,(R Z6774 u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3703,Z6986,(R u65 Z67 65)⟩,⟨(R u15 Z741 15),(R (R Z4780 u48 48) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1628 u24 24),Z5419,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2739 113),(R Z6218 u18 18),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z262,Z4000,(R (R Z7153 u104 104) u108 108),Z262⟩,⟨Z1023,Z4989,Z1023,Z1023⟩,⟨Z1925,(R (R Z5662 u96 96) u126 126),Z1925,Z1925⟩,⟨(R u106 Z3005 106),(R Z6484 u116 116),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4252 u84 84) u126 126),(R (R Z7277 u18 18) u104 104),(R u65 Z446 65)⟩,⟨Z1316,(R Z5139 u96 96),Z1316,Z1316⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z5827 u126 126),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R u63 Z3244 63),(R Z6664 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z602,(R Z4522 u96 96),(R Z7662 u108 108),Z602⟩,⟨Z1423,(R (R (R Z5273 u36 36) u48 48) u84 84),Z1423,Z1423⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6076 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3506,Z6818,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,(R (R Z7019 u104 104) u116 116),(R u65 Z127 65)⟩,⟨Z758,(R Z4862 u36 36),Z758,Z758⟩,⟨(R Z1737 u42 42),(R Z5533 u96 96),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u63 Z2826 63),(R Z6254 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z294 u86 86),Z4072,(R Z7190 u18 18),(R Z294 u86 86)⟩,⟨(R Z1150 u24 24),(R Z5025 u48 48),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1977,(R Z5720 u96 96),Z1977,Z1977⟩,⟨(R u127 Z3061 127),(R Z6524 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z488,(R Z4326 u96 96),(R Z7350 u116 116),Z488⟩,⟨Z1332,Z5162,Z1332,Z1332⟩,⟨(R Z2240 u108 108),(R (R Z5871 u48 48) u126 126),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3265 63),Z6715,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4572 u36 36),(R Z7693 u98 98),(R u79 Z647 79)⟩,⟨Z1481,(R (R Z5317 u36 36) u86 86),Z1481,Z1481⟩,⟨(R u49 Z2524 49),Z6108,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3561,Z6873,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3632,(R (R Z6910 u18 18) u104 104),(R u1 Z12 1)⟩,⟨Z705,(R Z4678 u48 48),(R Z7744 u98 98),Z705⟩,⟨Z1508,(R (R (R Z5363 u36 36) u86 86) u96 96),Z1508,Z1508⟩,⟨(R u49 Z2549 49),(R Z6170 u18 18),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z182,Z3842,(R Z7072 u98 98),Z182⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4924 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),Z5579,(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116)⟩,⟨Z2912,(R Z6340 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z343 79),Z4140,(R Z7230 u18 18),(R u79 Z343 79)⟩,⟨Z1260,(R Z5074 u86 86),Z1260,Z1260⟩,⟨(R (R Z2051 u36 36) u48 48),(R (R Z5760 u36 36) u126 126),(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6568 u98 98),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4420 u126 126),(R Z7573 u108 108),(R u15 Z531 15)⟩,⟨Z1382,(R Z5210 u84 84),Z1382,Z1382⟩,⟨Z2339,Z5996,Z2339,Z2339⟩,⟨Z3355,Z6747,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,Z6971,(R u65 Z34 65)⟩,⟨Z721,(R Z4741 u36 36),Z721,Z721⟩,⟨(R (R Z1549 u96 96) u126 126),(R Z5387 u86 86),(R (R Z1549 u96 96) u126 126),(R (R Z1549 u96 96) u126 126)⟩,⟨Z2662,(R Z6202 u18 18),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z225 65),Z3877,Z7119,(R u65 Z225 65)⟩,⟨Z962,(R Z4955 u96 96),Z962,Z962⟩,⟨Z1901,(R Z5615 u36 36),Z1901,Z1901⟩,⟨Z2961,Z6452,Z2961,Z2961⟩⟩,⟨⟨(R u88 Z396 88),(R Z4202 u84 84),(R (R (R Z7250 u18 18) u98 98) u104 104),(R u88 Z396 88)⟩,⟨Z1291,Z5106,Z1291,Z1291⟩,⟨(R u106 Z2116 106),(R Z5792 u48 48),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3198 u54 54),(R Z6620 u116 116),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z579,(R Z4472 u96 96),Z7639,Z579⟩,⟨Z1403,(R (R Z5248 u36 36) u84 84),Z1403,Z1403⟩,⟨(R u106 Z2375 106),Z6040,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3451,(R Z6783 u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3718,Z6991,(R u1 Z89 1)⟩,⟨(R u79 Z745 79),(R Z4796 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1659,(R Z5464 u36 36),Z1659,Z1659⟩,⟨(R u118 Z2782 118),(R (R Z6223 u18 18) u116 116),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z269,(R Z4012 u36 36),(R Z7171 u116 116),Z269⟩,⟨Z1049,(R Z5003 u96 96),Z1049,Z1049⟩,⟨Z1931,(R Z5679 u126 126),Z1931,Z1931⟩,⟨(R Z3013 u126 126),(R Z6495 u98 98),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4266 u86 86),(R (R Z7286 u18 18) u108 108),(R u65 Z452 65)⟩,⟨Z1320,(R (R Z5147 u96 96) u126 126),Z1320,Z1320⟩,⟨Z2193,(R Z5831 u126 126),Z2193,Z2193⟩,⟨(R u127 Z3250 127),(R Z6676 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z612,(R Z4536 u96 96),(R Z7669 u104 104),Z612⟩,⟨(R (R Z1441 u84 84) u96 96),(R (R Z5281 u48 48) u84 84),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6084 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3521,Z6830,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z139,Z3756,(R Z7037 u18 18),Z139⟩,⟨(R u15 Z763 15),(R (R Z4867 u36 36) u126 126),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1788 u36 36),(R (R Z5538 u48 48) u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2841 127),Z6272,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z298 u86 86),Z4086,(R (R Z7195 u18 18) u104 104),(R Z298 u86 86)⟩,⟨(R u88 Z1158 88),(R Z5032 u48 48),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1989,(R Z5726 u96 96),Z1989,Z1989⟩,⟨Z3071,(R Z6538 u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u106 Z495 106),Z4348,Z7415,(R u106 Z495 106)⟩,⟨Z1336,Z5167,Z1336,Z1336⟩,⟨(R (R (R Z2264 u36 36) u42 42) u48 48),Z5911,(R (R (R Z2264 u36 36) u42 42) u48 48),(R (R (R Z2264 u36 36) u42 42) u48 48)⟩,⟨(R u63 Z3271 63),(R Z6721 u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4584 u36 36),(R Z7700 u108 108),(R u79 Z658 79)⟩,⟨Z1491,(R (R Z5329 u86 86) u96 96),Z1491,Z1491⟩,⟨(R u113 Z2528 113),Z6128,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3577,Z6886,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R (R Z6914 u18 18) u116 116),(R u65 Z21 65)⟩,⟨Z709,(R Z4692 u126 126),(R (R (R Z7760 u98 98) u108 108) u116 116),Z709⟩,⟨Z1512,(R (R Z5371 u86 86) u96 96),Z1512,Z1512⟩,⟨Z2594,(R Z6182 u18 18),Z2594,Z2594⟩⟩,⟨⟨(R Z190 u84 84),Z3854,(R Z7079 u116 116),(R Z190 u84 84)⟩,⟨(R Z914 u84 84),(R (R Z4933 u48 48) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5584,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u49 Z2927 49),(R Z6410 u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z357,(R Z4152 u36 36),(R Z7234 u18 18),Z357⟩,⟨Z1265,(R (R Z5078 u36 36) u86 86),Z1265,Z1265⟩,⟨(R (R Z2056 u36 36) u48 48),(R Z5774 u36 36),(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R u63 Z3126 63),(R Z6584 u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4430 u36 36),(R Z7585 u116 116),(R u79 Z545 79)⟩,⟨Z1390,(R Z5222 u84 84),Z1390,Z1390⟩,⟨Z2343,(R Z6010 u108 108),Z2343,Z2343⟩,⟨Z3380,(R Z6753 u18 18),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3690,(R Z6977 u108 108),(R u1 Z39 1)⟩,⟨(R u15 Z728 15),(R Z4757 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5404 u48 48) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2671 u36 36),(R (R Z6207 u18 18) u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3881,(R Z7125 u116 116),(R u65 Z233 65)⟩,⟨(R Z966 u84 84),Z4970,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1912,Z5638,Z1912,Z1912⟩,⟨Z2978,Z6464,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4214 u36 36) u84 84),(R (R (R Z7254 u18 18) u98 98) u116 116),(R u1 Z411 1)⟩,⟨Z1298,Z5115,Z1298,Z1298⟩,⟨(R u106 Z2169 106),(R Z5807 u48 48),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3202 u54 54),(R (R Z6636 u104 104) u108 108),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z583,Z4494,(R Z7644 u98 98),Z583⟩,⟨Z1407,(R (R Z5259 u84 84) u96 96),Z1407,Z1407⟩,⟨(R u106 Z2381 106),Z6058,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3458,Z6792,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3726,(R Z6997 u98 98),(R u1 Z100 1)⟩,⟨(R u79 Z749 79),(R Z4828 u36 36),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5510 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u118 (R Z2802 u86 86) 118),(R Z6232 u18 18),(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨Z273,(R Z4036 u48 48),(R Z7177 u18 18),Z273⟩,⟨(R Z1072 u86 86),(R Z5010 u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1939,(R (R Z5704 u48 48) u126 126),Z1939,Z1939⟩,⟨(R u63 Z3025 63),Z6504,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z471,(R Z4292 u86 86),Z7299,Z471⟩,⟨Z1324,(R Z5152 u36 36),Z1324,Z1324⟩,⟨Z2214,Z5854,Z2214,Z2214⟩,⟨(R u127 Z3254 127),(R Z6688 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4544 u96 96),(R Z7681 u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1446 u84 84) u96 96),(R (R Z5299 u48 48) u84 84),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6092 u116 116),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3531,Z6835,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z158,Z3773,(R Z7042 u18 18),Z158⟩,⟨(R u79 Z786 79),(R Z4890 u48 48),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1798,(R Z5543 u36 36),Z1798,Z1798⟩,⟨(R u127 Z2850 127),(R Z6284 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4105 u48 48),(R Z7215 u18 18),(R u15 Z308 15)⟩,⟨Z1181,(R Z5052 u48 48),Z1181,Z1181⟩,⟨Z2015,(R (R Z5739 u48 48) u96 96),Z2015,Z2015⟩,⟨Z3086,(R (R Z6544 u98 98) u104 104),Z3086,Z3086⟩⟩,⟨⟨Z499,(R Z4366 u126 126),(R Z7427 u104 104),Z499⟩,⟨Z1340,(R Z5188 u48 48),Z1340,Z1340⟩,⟨Z2300,(R Z5962 u18 18),Z2300,Z2300⟩,⟨(R u127 Z3298 127),(R Z6728 u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z671,Z4604,(R Z7707 u108 108),Z671⟩,⟨Z1495,(R (R Z5339 u86 86) u126 126),Z1495,Z1495⟩,⟨(R u113 Z2532 113),Z6138,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3593,(R Z6891 u98 98),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R Z6927 u108 108),(R u65 Z25 65)⟩,⟨Z713,(R Z4714 u48 48),(R (R Z7826 u104 104) u108 108),Z713⟩,⟨Z1516,(R (R Z5376 u36 36) u86 86),Z1516,Z1516⟩,⟨(R u49 Z2610 49),(R Z6189 u18 18),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z194,Z3861,(R Z7100 u104 104),Z194⟩,⟨Z924,(R Z4938 u86 86),Z924,Z924⟩,⟨Z1885,(R (R Z5598 u36 36) u96 96),Z1885,Z1885⟩,⟨(R u113 Z2943 113),Z6420,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z377 u24 24),Z4170,(R Z7239 u18 18),(R Z377 u24 24)⟩,⟨Z1274,(R Z5083 u86 86),Z1274,Z1274⟩,⟨(R Z2104 u42 42),(R Z5780 u36 36),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3140 63),(R Z6602 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4450,(R (R Z7624 u108 108) u116 116),(R u79 Z556 79)⟩,⟨Z1395,(R (R Z5231 u48 48) u84 84),Z1395,Z1395⟩,⟨Z2348,(R Z6020 u116 116),Z2348,Z2348⟩,⟨Z3412,(R Z6760 u18 18),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3696,(R Z6982 u98 98),(R u65 Z62 65)⟩,⟨(R u15 Z734 15),(R Z4767 u126 126),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5413 u48 48) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6212 u18 18),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z244,Z3978,(R Z7136 u98 98),Z244⟩,⟨Z980,(R Z4981 u36 36),Z980,Z980⟩,⟨Z1920,(R Z5654 u96 96),Z1920,Z1920⟩,⟨(R Z2991 u42 42),(R Z6473 u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4240 u48 48) u84 84),(R (R Z7265 u18 18) u104 104),(R u65 Z434 65)⟩,⟨Z1307,Z5135,Z1307,Z1307⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z5823,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u63 Z3237 63),(R Z6651 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z590,(R Z4510 u126 126),(R Z7648 u98 98),Z590⟩,⟨Z1411,(R (R (R Z5267 u84 84) u96 96) u126 126),Z1411,Z1411⟩,⟨Z2389,(R Z6064 u98 98),Z2389,Z2389⟩,⟨Z3465,Z6812,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R Z7011 u108 108),(R u65 Z116 65)⟩,⟨(R u79 Z753 79),(R Z4850 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z5521 u96 96),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨Z2806,Z6246,Z2806,Z2806⟩⟩,⟨⟨Z284,(R Z4056 u84 84),(R Z7184 u18 18),Z284⟩,⟨(R (R (R Z1098 u18 18) u24 24) u54 54),(R (R Z5017 u36 36) u48 48),(R (R (R Z1098 u18 18) u24 24) u54 54),(R (R (R Z1098 u18 18) u24 24) u54 54)⟩,⟨Z1959,(R (R Z5712 u36 36) u96 96),Z1959,Z1959⟩,⟨(R u127 Z3050 127),(R Z6514 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4310 u86 86) u126 126),(R Z7338 u108 108),(R Z483 u42 42)⟩,⟨Z1328,Z5157,Z1328,Z1328⟩,⟨Z2235,(R Z5858 u48 48),Z2235,Z2235⟩,⟨(R u127 Z3258 127),(R Z6707 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4556 u36 36),(R Z7689 u98 98),(R u15 Z622 15)⟩,⟨Z1471,(R (R Z5308 u48 48) u84 84),Z1471,Z1471⟩,⟨(R u49 Z2509 49),(R Z6102 u18 18),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3540,(R (R Z6841 u98 98) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3797,(R (R Z7048 u18 18) u108 108),(R Z165 u36 36)⟩,⟨(R u79 Z793 79),(R Z4903 u126 126),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1809,(R Z5555 u48 48),Z1809,Z1809⟩,⟨Z2876,Z6308,Z2876,Z2876⟩⟩,⟨⟨(R u15 Z318 15),Z4116,(R Z7219 u18 18),(R u15 Z318 15)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5061 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2025 u104 104),(R Z5750 u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3094,(R (R Z6552 u98 98) u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u106 Z503 106),Z4388,(R Z7445 u98 98),(R u106 Z503 106)⟩,⟨Z1366,(R (R Z5195 u84 84) u86 86),Z1366,Z1366⟩,⟨Z2321,Z5968,Z2321,Z2321⟩,⟨Z3320,Z6733,Z3320,Z3320⟩⟩,⟨⟨Z689,Z4616,(R (R Z7715 u104 104) u116 116),Z689⟩,⟨Z1500,(R (R Z5348 u48 48) u86 86),Z1500,Z1500⟩,⟨(R u113 Z2536 113),(R Z6143 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3613,Z6900,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3618,(R (R Z6907 u18 18) u98 98),(R u1 Z6 1)⟩,⟨Z702,(R Z4636 u48 48),(R Z7731 u116 116),Z702⟩,⟨Z1505,(R Z5360 u86 86),Z1505,Z1505⟩,⟨Z2541,Z6156,Z2541,Z2541⟩⟩,⟨⟨Z176,Z3830,Z7067,Z176⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4917 u48 48),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1814,Z5572,Z1814,Z1814⟩,⟨(R (R Z2885 u24 24) u54 54),Z6328,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R u79 Z335 79),Z4130,(R Z7227 u18 18),(R u79 Z335 79)⟩,⟨Z1238,(R Z5071 u84 84),Z1238,Z1238⟩,⟨Z2034,(R Z5756 u36 36),Z2034,Z2034⟩,⟨(R Z3119 u116 116),(R (R Z6560 u98 98) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4408 u48 48),(R (R Z7471 u104 104) u116 116),(R u15 Z518 15)⟩,⟨Z1376,(R (R Z5206 u84 84) u86 86),Z1376,Z1376⟩,⟨Z2330,(R Z5990 u98 98),Z2330,Z2330⟩,⟨Z3328,(R Z6743 u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3665,(R Z6964 u104 104),(R u65 Z30 65)⟩,⟨Z718,(R Z4732 u126 126),Z718,Z718⟩,⟨Z1532,(R (R (R Z5381 u36 36) u86 86) u126 126),Z1532,Z1532⟩,⟨(R u113 Z2636 113),(R (R Z6196 u18 18) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3874,Z7114,(R u1 Z213 1)⟩,⟨Z943,(R (R Z4948 u48 48) u86 86),Z943,Z943⟩,⟨Z1897,(R Z5611 u36 36),Z1897,Z1897⟩,⟨(R u113 Z2955 113),Z6436,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z390,(R Z4186 u126 126),(R (R Z7245 u18 18) u116 116),Z390⟩,⟨Z1287,Z5103,Z1287,Z1287⟩,⟨(R u106 Z2112 106),(R (R (R Z5785 u36 36) u48 48) u126 126),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3166 127),Z6615,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z569,(R Z4466 u126 126),(R Z7636 u104 104),Z569⟩,⟨Z1400,(R (R Z5237 u36 36) u84 84),Z1400,Z1400⟩,⟨(R (R Z2369 u42 42) u48 48),(R Z6035 u18 18),(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨Z3432,Z6780,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3704,(R Z6987 u108 108),(R u65 Z69 65)⟩,⟨(R u79 Z742 79),(R Z4782 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1629,Z5429,Z1629,Z1629⟩,⟨(R u113 Z2743 113),(R Z6219 u18 18),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z263,(R Z4006 u96 96),(R Z7154 u104 104),Z263⟩,⟨Z1025,(R Z4992 u36 36),Z1025,Z1025⟩,⟨Z1926,(R (R Z5668 u36 36) u48 48),Z1926,Z1926⟩,⟨Z3006,Z6490,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z447 65),(R Z4254 u86 86),(R (R Z7278 u18 18) u108 108),(R u65 Z447 65)⟩,⟨Z1317,(R (R Z5144 u48 48) u96 96),Z1317,Z1317⟩,⟨Z2189,(R Z5828 u48 48),Z2189,Z2189⟩,⟨(R u63 Z3247 63),Z6670,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z603,(R Z4524 u96 96),Z7663,Z603⟩,⟨Z1424,(R (R Z5274 u36 36) u84 84),Z1424,Z1424⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6080,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3510,(R Z6822 u104 104),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,(R Z7021 u104 104),(R u65 Z128 65)⟩,⟨(R u15 Z759 15),(R Z4863 u36 36),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1765,(R Z5534 u96 96),Z1765,Z1765⟩,⟨(R u127 Z2834 127),(R Z6256 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z295,Z4074,(R Z7191 u18 18),Z295⟩,⟨(R Z1153 u24 24),Z5027,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1978,(R (R Z5721 u48 48) u96 96),Z1978,Z1978⟩,⟨(R u127 Z3062 127),Z6532,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4328 u96 96),Z7352,(R u106 Z489 106)⟩,⟨Z1333,Z5163,Z1333,Z1333⟩,⟨Z2241,Z5882,Z2241,Z2241⟩,⟨(R u63 Z3266 63),Z6718,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4574 u36 36) u48 48),(R (R Z7694 u98 98) u116 116),(R u79 Z648 79)⟩,⟨Z1482,(R Z5318 u86 86),Z1482,Z1482⟩,⟨(R u113 Z2525 113),Z6112,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3566,(R (R Z6875 u108 108) u116 116),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R Z6911 u18 18),(R u1 Z18 1)⟩,⟨Z706,(R Z4680 u48 48),(R (R Z7745 u98 98) u116 116),Z706⟩,⟨Z1509,(R (R Z5364 u86 86) u96 96),Z1509,Z1509⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6172 u18 18),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨Z185,Z3843,Z7074,Z185⟩,⟨(R (R Z911 u84 84) u86 86),(R (R Z4926 u84 84) u96 96),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z5581 u48 48),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u49 Z2917 49),Z6348,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4142,(R (R Z7231 u18 18) u104 104),(R u79 Z344 79)⟩,⟨Z1261,(R Z5075 u86 86),Z1261,Z1261⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z5762 u36 36),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6572,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z539 79),Z4422,(R Z7575 u116 116),(R u79 Z539 79)⟩,⟨Z1383,(R (R Z5211 u84 84) u96 96),Z1383,Z1383⟩,⟨Z2340,Z6000,Z2340,Z2340⟩,⟨Z3357,(R Z6748 u18 18),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3684,(R Z6972 u98 98),Z35⟩,⟨Z722,(R Z4747 u48 48),Z722,Z722⟩,⟨(R (R (R Z1550 u86 86) u96 96) u126 126),(R Z5388 u86 86),(R (R (R Z1550 u86 86) u96 96) u126 126),(R (R (R Z1550 u86 86) u96 96) u126 126)⟩,⟨Z2665,(R Z6203 u18 18),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z226 65),Z3878,(R Z7121 u104 104),(R u65 Z226 65)⟩,⟨Z963,Z4966,Z963,Z963⟩,⟨Z1905,(R (R Z5616 u36 36) u126 126),Z1905,Z1905⟩,⟨Z2965,(R Z6454 u98 98),Z2965,Z2965⟩⟩,⟨⟨(R Z401 u104 104),(R Z4204 u84 84),(R (R Z7251 u18 18) u98 98),(R Z401 u104 104)⟩,⟨Z1292,(R Z5111 u48 48),Z1292,Z1292⟩,⟨Z2125,Z5802,Z2125,Z2125⟩,⟨(R Z3199 u54 54),Z6628,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z580,(R Z4476 u36 36),(R Z7640 u116 116),Z580⟩,⟨Z1404,(R Z5252 u84 84),Z1404,Z1404⟩,⟨Z2376,Z6052,Z2376,Z2376⟩,⟨Z3452,Z6785,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3719,(R Z6993 u98 98),(R u1 Z90 1)⟩,⟨(R u79 Z746 79),Z4811,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5472 u36 36) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 Z2791 118),(R (R Z6224 u18 18) u116 116),(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨Z270,Z4016,(R Z7173 u18 18),Z270⟩,⟨Z1063,(R Z5007 u96 96),Z1063,Z1063⟩,⟨Z1933,(R Z5683 u48 48),Z1933,Z1933⟩,⟨Z3018,(R Z6496 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z455,(R (R Z4270 u86 86) u96 96),(R (R Z7287 u18 18) u116 116),Z455⟩,⟨Z1321,(R Z5148 u36 36),Z1321,Z1321⟩,⟨Z2198,(R Z5833 u48 48),Z2198,Z2198⟩,⟨(R u127 Z3251 127),(R (R Z6678 u108 108) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4538 u48 48) u96 96),(R (R Z7670 u104 104) u116 116),(R Z613 u108 108)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5283 u84 84),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6088,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3524,Z6831,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3763,(R Z7038 u18 18),Z141⟩,⟨(R u15 Z764 15),Z4878,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1789 u36 36),(R Z5539 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2846 127),(R Z6276 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z299 u86 86),Z4088,(R (R Z7197 u18 18) u108 108),(R Z299 u86 86)⟩,⟨(R u88 Z1159 88),Z5042,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1990,(R Z5727 u96 96),Z1990,Z1990⟩,⟨Z3074,(R Z6539 u98 98),Z3074,Z3074⟩⟩,⟨⟨Z496,Z4350,Z7422,Z496⟩,⟨Z1337,(R Z5168 u48 48),Z1337,Z1337⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5942 u116 116),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u63 Z3273 63),(R Z6724 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4588 u36 36) u126 126),Z7704,(R u79 Z659 79)⟩,⟨Z1492,(R (R Z5330 u36 36) u86 86),Z1492,Z1492⟩,⟨(R u113 Z2529 113),(R Z6130 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3578,Z6888,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,Z6920,(R u65 Z22 65)⟩,⟨Z710,(R Z4694 u48 48),(R (R Z7798 u104 104) u108 108),Z710⟩,⟨Z1513,(R (R (R Z5372 u86 86) u96 96) u126 126),Z1513,Z1513⟩,⟨(R u49 Z2597 49),(R Z6184 u18 18),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3858,Z7081,(R Z191 u84 84)⟩,⟨(R Z915 u86 86),(R Z4934 u84 84),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116),(R Z5586 u126 126),(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116)⟩,⟨(R u49 Z2930 49),(R Z6412 u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z366,Z4156,(R (R Z7235 u18 18) u116 116),Z366⟩,⟨Z1267,(R Z5079 u86 86),Z1267,Z1267⟩,⟨Z2083,(R (R Z5775 u36 36) u48 48),Z2083,Z2083⟩,⟨(R u63 Z3127 63),Z6588,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4432 u36 36),Z7587,(R u79 Z550 79)⟩,⟨Z1392,(R Z5223 u84 84),Z1392,Z1392⟩,⟨Z2344,(R Z6011 u108 108),Z2344,Z2344⟩,⟨Z3395,(R (R Z6754 u18 18) u98 98),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3691,Z6978,(R u1 Z40 1)⟩,⟨(R u15 Z730 15),(R Z4758 u36 36),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5405 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2700,(R (R Z6208 u18 18) u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z237 65),Z3882,Z7127,(R u65 Z237 65)⟩,⟨(R Z967 u84 84),(R Z4975 u48 48),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1913,(R Z5639 u48 48),Z1913,Z1913⟩,⟨(R Z2986 u42 42),(R Z6467 u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4216 u36 36) u84 84),(R (R Z7256 u18 18) u98 98),(R u1 Z414 1)⟩,⟨Z1300,(R Z5127 u96 96),Z1300,Z1300⟩,⟨(R u106 Z2172 106),(R Z5810 u126 126),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3203 u54 54),(R Z6640 u104 104),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z585,(R Z4498 u48 48),(R (R Z7645 u98 98) u104 104),Z585⟩,⟨Z1408,(R (R (R Z5264 u48 48) u84 84) u96 96),Z1408,Z1408⟩,⟨Z2383,Z6060,Z2383,Z2383⟩,⟨Z3460,Z6807,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3727,Z7001,(R u1 Z101 1)⟩,⟨(R u79 Z750 79),Z4836,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5511 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),Z6234,(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩⟩,⟨⟨Z275,(R Z4048 u126 126),(R (R Z7178 u18 18) u98 98),Z275⟩,⟨(R Z1074 u86 86),(R Z5012 u36 36),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1942,(R Z5707 u126 126),Z1942,Z1942⟩,⟨(R u63 Z3037 63),(R Z6507 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z480,(R Z4294 u86 86),Z7321,Z480⟩,⟨Z1325,(R (R Z5153 u36 36) u48 48),Z1325,Z1325⟩,⟨Z2215,Z5855,Z2215,Z2215⟩,⟨(R u127 Z3255 127),(R Z6692 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4548 u96 96),(R Z7682 u116 116),(R Z617 u108 108)⟩,⟨Z1447,(R Z5301 u84 84),Z1447,Z1447⟩,⟨(R Z2503 u108 108),Z6098,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3536,(R Z6836 u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z162,Z3774,(R (R Z7043 u18 18) u98 98),Z162⟩,⟨(R u79 Z788 79),Z4896,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1799,(R Z5545 u36 36),Z1799,Z1799⟩,⟨(R u127 Z2852 127),Z6290,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4106 u48 48),(R Z7216 u18 18),(R u15 Z309 15)⟩,⟨(R u88 Z1218 88),(R (R Z5053 u48 48) u126 126),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2016,(R (R Z5747 u48 48) u96 96),Z2016,Z2016⟩,⟨Z3087,(R Z6546 u98 98),Z3087,Z3087⟩⟩,⟨⟨(R u106 Z500 106),Z4370,(R Z7429 u108 108),(R u106 Z500 106)⟩,⟨Z1341,(R (R Z5189 u48 48) u126 126),Z1341,Z1341⟩,⟨Z2313,(R Z5963 u18 18),Z2313,Z2313⟩,⟨(R (R Z3316 u96 96) u126 126),Z6730,(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨Z676,(R Z4606 u48 48),Z7708,Z676⟩,⟨Z1496,(R Z5340 u86 86),Z1496,Z1496⟩,⟨(R u113 Z2533 113),Z6139,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3594,(R Z6894 u104 104),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3647,(R Z6929 u116 116),(R u65 Z26 65)⟩,⟨Z714,(R Z4715 u48 48),(R (R Z7831 u104 104) u116 116),Z714⟩,⟨Z1517,(R (R Z5377 u36 36) u86 86),Z1517,Z1517⟩,⟨(R u113 Z2632 113),(R Z6190 u18 18),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3864,(R Z7104 u116 116),(R u1 Z199 1)⟩,⟨Z925,(R Z4939 u86 86),Z925,Z925⟩,⟨Z1886,(R Z5603 u96 96),Z1886,Z1886⟩,⟨(R u113 Z2946 113),(R Z6424 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4174 u48 48),(R Z7240 u18 18),(R Z378 u24 24)⟩,⟨Z1282,(R (R Z5084 u48 48) u86 86),Z1282,Z1282⟩,⟨(R Z2105 u42 42),(R Z5781 u36 36),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3162 127),(R Z6604 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4454 u48 48),(R Z7631 u116 116),(R u79 Z557 79)⟩,⟨Z1396,(R Z5233 u84 84),Z1396,Z1396⟩,⟨Z2356,Z6027,Z2356,Z2356⟩,⟨Z3413,(R (R Z6761 u18 18) u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3697,Z6983,(R u65 Z63 65)⟩,⟨(R u15 Z735 15),(R (R Z4768 u84 84) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5414 u48 48) u86 86) u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R (R Z6214 u18 18) u108 108),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z247,Z3980,Z7144,Z247⟩,⟨Z990,Z4982,Z990,Z990⟩,⟨Z1922,(R (R Z5659 u48 48) u96 96),Z1922,Z1922⟩,⟨(R u106 Z2994 106),(R Z6474 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4246 u84 84),(R (R Z7267 u18 18) u108 108),(R u65 Z437 65)⟩,⟨Z1311,Z5136,Z1311,Z1311⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z5824 u48 48),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3238 63),(R Z6652 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z593,(R (R Z4514 u36 36) u96 96),(R Z7655 u108 108),Z593⟩,⟨Z1412,(R (R Z5268 u36 36) u84 84),Z1412,Z1412⟩,⟨(R u106 Z2392 106),Z6068,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3467,(R Z6813 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,Z7012,(R u65 Z117 65)⟩,⟨(R u79 Z754 79),(R (R Z4855 u48 48) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1734 u36 36) u42 42),Z5530,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u63 Z2811 63),Z6248,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z286,Z4066,(R (R Z7185 u18 18) u116 116),Z286⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z5018 u36 36),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R u118 Z1960 118),(R (R (R Z5713 u36 36) u48 48) u96 96),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u127 Z3051 127),(R Z6516 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4312 u86 86) u126 126),(R Z7343 u98 98),(R Z484 u42 42)⟩,⟨Z1329,Z5159,Z1329,Z1329⟩,⟨(R Z2236 u108 108),(R (R Z5859 u48 48) u126 126),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3259 127),(R Z6708 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4560 u36 36),(R (R Z7690 u98 98) u104 104),(R u15 Z634 15)⟩,⟨Z1478,(R (R (R Z5309 u48 48) u84 84) u126 126),Z1478,Z1478⟩,⟨(R u49 Z2511 49),(R Z6103 u18 18),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3553,(R (R Z6843 u98 98) u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3799,(R (R Z7050 u18 18) u116 116),(R Z166 u36 36)⟩,⟨(R Z810 u96 96),(R Z4905 u86 86),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1810,Z5557,Z1810,Z1810⟩,⟨(R Z2880 u54 54),(R Z6310 u98 98),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4120 u126 126),(R (R Z7220 u18 18) u104 104),(R u15 Z320 15)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5062 u84 84) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R Z2027 u104 104),(R (R Z5751 u96 96) u126 126),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3096,(R Z6555 u98 98),Z3096,Z3096⟩⟩,⟨⟨(R u106 Z504 106),Z4392,Z7453,(R u106 Z504 106)⟩,⟨Z1369,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1369,Z1369⟩,⟨Z2326,Z5980,Z2326,Z2326⟩,⟨Z3324,Z6735,Z3324,Z3324⟩⟩,⟨⟨Z690,(R Z4620 u126 126),Z7722,Z690⟩,⟨Z1501,(R Z5350 u86 86),Z1501,Z1501⟩,⟨(R u113 Z2537 113),(R Z6144 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3614,(R Z6901 u18 18),Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37403 ok37403)
