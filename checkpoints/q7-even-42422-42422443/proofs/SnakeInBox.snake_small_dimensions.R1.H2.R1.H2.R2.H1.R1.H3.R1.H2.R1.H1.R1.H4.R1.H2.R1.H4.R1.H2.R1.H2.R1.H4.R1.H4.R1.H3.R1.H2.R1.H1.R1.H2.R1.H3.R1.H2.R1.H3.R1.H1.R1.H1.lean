import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s26119 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440955) (lf 90117) (lf 90117)) (node (lf 6509830173) (lf 864774699392434200) (lf 6509830173) (lf 6509830173)) (node (lf 1613893) (lf 882780300131205128) (lf 1613893) (lf 1613893)) (node (lf 1958119) (lf 6051198665889813790732) (lf 1958119) (lf 1958119))) (node (node (lf 92919001325701) (lf 3457393) (lf 92919001325701) (lf 92919001325701)) (node (lf 11342766245) (lf 8264925063722461151272) (lf 11342766245) (lf 11342766245)) (node (lf 7583965201) (lf 860288694903832612) (lf 7583965201) (lf 7583965201)) (node (lf 1657395039200706640) (lf 6936741473815424745508) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 14161207443) (lf 131952334995500) (lf 14161207443) (lf 14161207443)) (node (lf 16443220147) (lf 117655797940268) (lf 16443220147) (lf 16443220147)) (node (lf 118211661586583) (lf 1062954527768805432) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 134153036005436) (lf 2072701) (lf 2072701))) (node (node (lf 6107144219) (lf 1135012667535654928) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 9298113881832055013440) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890928797) (lf 7231790284410349322248) (lf 123709890928797) (lf 123709890928797)) (lf 17248821441))) (node (node (node (lf 1335435) (lf 3342661) (lf 1335435) (lf 1335435)) (node (lf 417827) (lf 954846691940007960) (lf 417827) (lf 417827)) (node (lf 1035941177349128326) (lf 738667311078342668) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925227) (lf 97865930522636) (lf 1925227) (lf 1925227))) (node (node (lf 13624270987) (lf 3539325) (lf 13624270987) (lf 13624270987)) (node (lf 129205167055019) (lf 11275272232) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605361361107) (lf 990883183862710310) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880275) (lf 8707745998485074772004) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108257235091) (lf 1008911880586788928) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098981675520901268) (lf 102266795671606) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 712729) (lf 945863686705791044) (lf 712729) (lf 712729)) (node (lf 141304224653533) (lf 129756331606096) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51131384569869) (lf 119854821228560) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064438813) (lf 14228062292) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827023) (lf 8707601867903835865096) (lf 1827023) (lf 1827023)) (lf 3375377))) (node (node (node (lf 9463472261) (lf 3227987) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 7084387479601361141788) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 945860934504169484) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930605) (lf 9002893890470824935436) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1171471) (lf 89620398571544) (lf 1171471) (lf 1171471)) (node (lf 11068532865973856059404) (lf 100063611633708) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 64327135158341) (lf 12617244732) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980549861) (lf 103365502009386) (lf 16980549861) (lf 16980549861))) (node (node (lf 3691192343) (lf 123156242038880) (lf 3691192343) (lf 3691192343)) (node (lf 7010591510958326464662) (lf 1135007169977974838) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139091) (lf 945866978798223434) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007727) (lf 8707746011679214305340) (lf 1007727) (lf 1007727))) (node (node (lf 121508719730837) (lf 92369177608216) (lf 121508719730837) (lf 121508719730837)) (node (lf 16980091037) (lf 16912449656) (lf 16980091037) (lf 16980091037)) (node (lf 1925349) (lf 111059801817096) (lf 1925349) (lf 1925349)) (lf 3178789))) (node (node (node (lf 10134560903) (lf 3408225) (lf 10134560903) (lf 10134560903)) (node (lf 100617059360903) (lf 131951865233436) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717255) (lf 882810540257738772) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449927727) (lf 129752305074196) (lf 7449927727) (lf 7449927727))) (node (node (lf 10035389073414974177288) (lf 864780749122306076) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 32439284424723) (lf 14362001452) (lf 32439284424723) (lf 32439284424723)) (node (lf 134704470319301) (lf 860288695843356722) (lf 134704470319301) (lf 134704470319301)) (node (lf 1112522164304265398) (lf 120958225186866) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3825410069) (lf 1008898681950502928) (lf 3825410069) (lf 3825410069)) (node (lf 11511308765289750265880) (lf 9298167921729048674362) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725718605853) (lf 76974940848136) (lf 68725718605853) (lf 68725718605853)) (lf 9445859000902036996286)) (node (node (lf 86441664369572614215221262) (lf 6715398552731947221016) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806492703664705568800) (lf 981902374564741206) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315693605) (lf 7453367386077380771848) (lf 7315693605) (lf 7315693605)) (lf 3457325)))) (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 4362346513) (lf 117657945423896) (lf 4362346513) (lf 4362346513)) (node (lf 116561454579844) (lf 909801897895477256) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040911047) (lf 7231790286609372577804) (lf 16040911047) (lf 16040911047))) (node (node (lf 92369178402950) (lf 3178869) (lf 92369178402950) (lf 92369178402950)) (node (lf 12416524453) (lf 7084387486198430908456) (lf 12416524453) (lf 12416524453)) (node (lf 16107839694) (lf 891802892548751396) (lf 16107839694) (lf 16107839694)) (node (lf 16175177937) (lf 103365099356196) (lf 16175177937) (lf 16175177937))) (node (node (lf 7748434236364146507923) (lf 11678277678) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685090981) (lf 123153356161068) (lf 12685090981) (lf 12685090981)) (node (lf 999917328870719638) (lf 882808887433527356) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329366077) (lf 115461874925636) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550643867) (lf 14630469648) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393259) (lf 1135012667536113728) (lf 138001394393259) (lf 138001394393259)) (node (lf 1008927827197329564) (lf 8707529810309797806088) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 8855446045267516456984) (lf 1466531) (lf 1466531)) (node (lf 663623) (lf 12818939916) (lf 663623) (lf 663623)) (node (lf 7181262891) (lf 108861046964236) (lf 7181262891) (lf 7181262891))) (node (node (lf 7453250302387237781643) (lf 3473791) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1053944578863022218) (lf 954855488033030184) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8043744303020015894674) (lf 860288695306485802) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16309182643) (lf 93469628776486) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321931657349) (lf 14362001443) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499191) (lf 8265006136212335362102) (lf 1499191) (lf 1499191)) (node (lf 6510256153) (lf 1062957271447494724) (lf 6510256153) (lf 6510256153)) (node (lf 139104664527037) (lf 134154512400466) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 86322065875085) (lf 702645107706527768) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311917) (lf 131955757547606) (lf 68723839311917) (lf 68723839311917)) (node (lf 123709890896033) (lf 93467615510536) (lf 123709890896033) (lf 123709890896033)) (lf 3178773))) (node (node (node (lf 10000375941) (lf 3359067) (lf 10000375941) (lf 10000375941)) (node (lf 56627600613383) (lf 9297996768450533867548) (lf 56627600613383) (lf 56627600613383)) (node (lf 1053962173398212802) (lf 1062954524816015372) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104396091627) (lf 7748371182666264117268) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5301739535) (lf 864780748853870616) (lf 5301739535) (lf 5301739535)) (node (lf 11142112669538808283150) (lf 1008908577555300396) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7852499029) (lf 13557555274) (lf 7852499029) (lf 7852499029)) (node (lf 2023543) (lf 115460130095146) (lf 2023543) (lf 2023543))) (node (node (lf 10268893331) (lf 83565836697616) (lf 10268893331) (lf 10268893331)) (node (lf 9076653868811560468630) (lf 864793391090106426) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855819) (lf 945870277333106768) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138689183988937637950) (lf 8707800059272789360708) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414157133615939732) (lf 756688308335345688) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516151) (lf 8855392031758801862734) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 129751499767816) (lf 1925351) (lf 1925351)) (lf 3309861))) (node (node (node (lf 13355835527) (lf 3162467) (lf 13355835527) (lf 13355835527)) (node (lf 8486322021408760414342) (lf 9298113862040845713436) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092566125297806) (lf 909808494965243924) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194319) (lf 7231952420594004721684) (lf 16175194319) (lf 16175194319))) (node (node (lf 1204243) (lf 1134996726765027356) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 983084) (lf 12550856883) (lf 12550856883)) (node (lf 121510330671253) (lf 936846585403932722) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389615707) (lf 107764488110136) (lf 8389615707) (lf 8389615707))) (node (node (lf 88520954912905) (lf 123151745122320) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416639129) (lf 116561118134336) (lf 12416639129) (lf 12416639129)) (node (lf 68725718556701) (lf 7453115184498247565320) (lf 68725718556701) (lf 68725718556701)) (lf 8658067521)) (node (node (lf 1564833) (lf 6863008534118911098904) (lf 1564833) (lf 1564833)) (node (lf 1153027620231151800) (lf 9298167939321234718810) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1941733) (lf 8707745983091911983112) (lf 1941733) (lf 1941733)) (lf 3162419)))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 1204357) (lf 1204357)) (node (lf 12953329821) (lf 10201530392) (lf 12953329821) (lf 12953329821)) (node (lf 5839118407) (lf 945830694914506760) (lf 5839118407) (lf 5839118407)) (node (lf 15503777959) (lf 90169349013516) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885787659) (lf 3342709) (lf 2885787659) (lf 2885787659)) (node (lf 1400875) (lf 105564391079976) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222141603906) (lf 945860936114782244) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1990771) (lf 114360215797796) (lf 1990771) (lf 1990771))) (node (node (lf 46731190542357) (lf 100066497855542) (lf 46731190542357) (lf 46731190542357)) (node (lf 16443187365) (lf 7822257252446690033710) (lf 16443187365) (lf 16443187365)) (node (lf 6510272597) (lf 936852082962071612) (lf 6510272597) (lf 6510272597)) (node (lf 114852675792889672121417788) (lf 114362497499206) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627467) (lf 16912449552) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 123159127523406) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826911) (lf 6567779555349635563528) (lf 1826911) (lf 1826911)) (lf 3318163))) (node (node (node (lf 2483101701) (lf 3162443) (lf 2483101701) (lf 2483101701)) (node (lf 10773096719422698307588) (lf 92369446043676) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 565257) (lf 860290892316508172) (lf 565257) (lf 565257)) (node (lf 15906726059) (lf 129751768203276) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887652990688889487364) (lf 10939105296) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59926403964965) (lf 9298167911833444024360) (lf 59926403964965) (lf 59926403964965)) (node (lf 1744981) (lf 936842187357421610) (lf 1744981) (lf 1744981)) (node (lf 13724936103172250681428) (lf 103365233573926) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 117108257235077) (lf 1597560) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407855654) (lf 119858981978166) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 991329) (lf 936857580520210502) (lf 991329) (lf 991329)) (node (lf 9445872513900345131196) (lf 7231970451485188653106) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121508719730843) (lf 85772107743256) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953559227) (lf 131956025983066) (lf 12953559227) (lf 12953559227)) (node (lf 9445746397716005126304) (lf 7231889363602151653384) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3375389))) (node (node (node (lf 13221666949) (lf 3490139) (lf 13221666949) (lf 13221666949)) (node (lf 56628540137479) (lf 8265006121918684200988) (lf 56628540137479) (lf 56628540137479)) (node (lf 1695823) (lf 747678908379611156) (lf 1695823) (lf 1695823)) (node (lf 131957302051044) (lf 97866467393556) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13892706443) (lf 963877532842246168) (lf 13892706443) (lf 13892706443)) (node (lf 131403384971431) (lf 954868679756480556) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852433429) (lf 13959422032) (lf 7852433429) (lf 7852433429)) (node (lf 7986798679) (lf 8707709972986590625834) (lf 7986798679) (lf 7986798679))) (node (node (lf 12282159251) (lf 1080947480969019408) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023607) (lf 7896134307331279798330) (lf 66524816023607) (lf 66524816023607)) (node (lf 8191345281055680184474) (lf 1062964973599031378) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105535) (lf 9003002007648207601732) (lf 2105535) (lf 2105535))) (node (node (lf 270363) (lf 864774695634173976) (lf 270363) (lf 270363)) (node (lf 1564855) (lf 1008919574282502222) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 8707664918298619166728) (lf 1925315) (lf 1925315)) (lf 3375401))) (node (node (node (lf 1122313) (lf 3342691) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 864783491727196200) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510223439) (lf 990873288258060308) (lf 6510223439) (lf 6510223439)) (node (lf 16040911055) (lf 8117450179329202356244) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570207763) (lf 1134999476013858856) (lf 5570207763) (lf 5570207763)) (node (lf 16308986035) (lf 981897974504865836) (lf 16308986035) (lf 16308986035)) (node (lf 990909030104334484) (lf 860290895269298232) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980599019) (lf 129754720993336) (lf 16980599019) (lf 16980599019))) (node (node (lf 6789122479188201341064) (lf 100063611633680) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953526425) (lf 131954281152576) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441811996) (lf 9002641686692668473352) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 8657969249)) (node (node (lf 1826971) (lf 819738703118647320) (lf 1826971) (lf 1826971)) (node (lf 565315) (lf 860268901815189512) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 8117459179931387346952) (lf 16443613413) (lf 16443613413)) (lf 3359031)))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 1204359) (lf 1204359)) (node (lf 15101075617) (lf 9298086838244058185752) (lf 15101075617) (lf 15101075617)) (node (lf 127008023109831) (lf 1098953083654496264) (lf 127008023109831) (lf 127008023109831)) (node (lf 131956832239784) (lf 6272640659568023879692) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 10403029131) (lf 3187075) (lf 10403029131) (lf 10403029131)) (node (lf 58827831877675) (lf 116559507521576) (lf 58827831877675) (lf 58827831877675)) (node (lf 102158438020456222074355730) (lf 1062939679261450276) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577896691) (lf 134151425392676) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981046450943836164) (lf 1008908582051905594) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16443220117) (lf 116559910174766) (lf 16443220117) (lf 16443220117)) (node (lf 794711) (lf 1004411581708681284) (lf 794711) (lf 794711)) (node (lf 139105067180221) (lf 114362765934666) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15944730714125) (lf 116556286296080) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548349) (lf 117661971955796) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 7305649318299359805448) (lf 778319) (lf 778319)) (lf 3211529))) (node (node (node (lf 4630618117) (lf 3293515) (lf 4630618117) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 95667980976156) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12175328519692063694914) (lf 891789698409218060) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250155) (lf 7748479264659274694668) (lf 16846250155) (lf 16846250155))) (node (node (lf 9463480452) (lf 123151745310736) (lf 9463480452) (lf 9463480452)) (node (lf 33538124849165) (lf 837769590141796396) (lf 33538124849165) (lf 33538124849165)) (node (lf 5704933397) (lf 1098983323848310826) (lf 5704933397) (lf 5704933397)) (node (lf 139104664576213) (lf 134151559610406) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295474325) (lf 1008923975214694486) (lf 14295474325) (lf 14295474325)) (node (lf 135802102669491) (lf 8265096208204882935862) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794139) (lf 990900776048754758) (lf 1794139) (lf 1794139)) (node (lf 9445872510601273245884) (lf 7674728341350577111096) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 121506840682637) (lf 9297861658262689251352) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100906021021) (lf 15033368672) (lf 139100906021021) (lf 139100906021021)) (node (lf 942183) (lf 101164197019656) (lf 942183) (lf 942183)) (lf 3490077))) (node (node (node (lf 4764803079) (lf 3277149) (lf 4764803079) (lf 4764803079)) (node (lf 96218610196615) (lf 116558702215196) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405666967755) (lf 9932890132) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211051) (lf 108861583835156) (lf 7584211051) (lf 7584211051))) (node (node (lf 927837190347636870) (lf 756694358065217564) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1071961176664260750) (lf 105561169854508) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135043605) (lf 15839256684) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 107764085456946) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429905047) (lf 10469212176) (lf 14429905047) (lf 14429905047)) (node (lf 35737953443865) (lf 8265105217603160948794) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810525) (lf 1099008064269221996) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 9003074072938827055186) (lf 2023663) (lf 2023663))) (node (node (lf 221199) (lf 963853888912719896) (lf 221199) (lf 221199)) (node (lf 11806208975238779568160) (lf 8855446078252865290324) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8929278100447367282850) (lf 8117414143935113560072) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244331))) (node (node (node (lf 2751602697) (lf 3309933) (lf 2751602697) (lf 2751602697)) (node (lf 1333096278779019272) (lf 963862685005742120) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 53331750412305) (lf 860280998322323492) (lf 53331750412305) (lf 53331750412305)) (node (lf 1657395039200723052) (lf 6272640672762163413028) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10403094675) (lf 1335340) (lf 10403094675) (lf 10403094675)) (node (lf 12416606357) (lf 1008922871206674476) (lf 12416606357) (lf 12416606357)) (node (lf 1761367) (lf 909828286174543928) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 114361826410556) (lf 16846315707) (lf 16846315707))) (node (node (lf 828750302635278472) (lf 1135009369000722448) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1531963) (lf 7896134310629814681664) (lf 1531963) (lf 1531963)) (node (lf 139103053766869) (lf 81372987424776) (lf 139103053766869) (lf 139103053766869)) (lf 17249050849)) (node (node (lf 8191210140627507527822) (lf 9297996766251510611992) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1614019) (lf 12818907144) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 8707800026287440527368) (lf 16443547813) (lf 16443547813)) (lf 3211577))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 155653) (lf 155653)) (node (lf 2214797329) (lf 9298023787849274884120) (lf 2214797329) (lf 2214797329)) (node (lf 11953940565910645915652) (lf 891817738707189768) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2023655) (lf 81373255860236) (lf 2023655) (lf 2023655))) (node (node (lf 756688309476966532) (lf 3482023) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 101716168335497) (lf 7084369471799921393704) (lf 101716168335497) (lf 101716168335497)) (node (lf 62128917192721) (lf 882810541331480612) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194349) (lf 8707628904894762926116) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013756563) (lf 10939727916) (lf 12013756563) (lf 12013756563)) (node (lf 12013838485) (lf 1135024762163740716) (lf 12013838485) (lf 12013838485)) (node (lf 135804116164759) (lf 1062950674377728056) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727732084845) (lf 108864805060676) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107389979) (lf 13825064976) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 8265105220901695832128) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218653) (lf 7305577260705321746440) (lf 139103322218653) (lf 139103322218653)) (lf 1157563658807279808))) (node (node (node (lf 1597579) (lf 3162439) (lf 1597579) (lf 1597579)) (node (lf 1351843) (lf 8265105198911463276568) (lf 1351843) (lf 1351843)) (node (lf 1035945575395639430) (lf 747674510333100044) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 101164465455116) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476885643) (lf 3359103) (lf 11476885643) (lf 11476885643)) (node (lf 837765199679471754) (lf 138549740404776) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133605361377491) (lf 1062940778773078054) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880243) (lf 9002893903664964468772) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537312403) (lf 105564055994432) (lf 10537312403) (lf 10537312403)) (node (lf 1098979476094877844) (lf 7822257256844736544822) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 8120885273) (lf 945863680263340100) (lf 8120885273) (lf 8120885273)) (node (lf 141304224653501) (lf 134154378182736) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85835946946058649289785356) (lf 123153356161040) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570860077) (lf 138552693194836) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843297) (lf 6272640657369000624136) (lf 1843297) (lf 1843297)) (lf 3457297))) (node (node (node (lf 10000343173) (lf 3277139) (lf 10000343173) (lf 10000343173)) (node (lf 30239724216359) (lf 102265050841116) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314800843) (lf 945832893937762316) (lf 129207314800843) (lf 129207314800843)) (node (lf 110016824881924623630630956) (lf 9002956940865608237068) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1140973579) (lf 107212584615960) (lf 1140973579) (lf 1140973579)) (node (lf 1433647) (lf 864793387331960876) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 13154902084) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549845) (lf 107763548586026) (lf 16980549845) (lf 16980549845))) (node (node (lf 5838675991) (lf 1135030262339436640) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361651925158) (lf 105565599039546) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439131) (lf 990902975072010314) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007711) (lf 7674737355146901635140) (lf 1007711) (lf 1007711))) (node (node (lf 121508719730829) (lf 7822176175558769311768) (lf 121508719730829) (lf 121508719730829)) (node (lf 1135012671898730652) (lf 7896161339924160348238) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990885) (lf 114358336749576) (lf 1990885) (lf 1990885)) (lf 3195173))) (node (node (node (lf 11208302727) (lf 3473761) (lf 11208302727) (lf 11208302727)) (node (lf 6715398561535624495238) (lf 10469965852) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 113813078204559) (lf 882786897200971796) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449731119) (lf 134150351650836) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035389081661512728588) (lf 10940022812) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 63225878470707) (lf 14630469676) (lf 63225878470707) (lf 63225878470707)) (node (lf 117112149942421) (lf 860290894866645042) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121131065) (lf 129754318340146) (lf 8121131065) (lf 8121131065))) (node (node (lf 3825410057) (lf 105557411594256) (lf 3825410057) (lf 3825410057)) (node (lf 11511308769138242289688) (lf 9298239979323086733370) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 68725987057749) (lf 6567671468958578475016) (lf 68725987057749) (lf 68725987057749)) (lf 8658067577)) (node (node (lf 1319067) (lf 6862972505321892069400) (lf 1319067) (lf 1319067)) (node (lf 106115557171361) (lf 1008923972329013334) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852564549) (lf 7674728314962298044424) (lf 7852564549) (lf 7852564549)) (lf 3359023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 119856968712216) (lf 6509830161) (lf 6509830161)) (node (lf 125357547602052) (lf 936823495659749384) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911015) (lf 7453151215494289850380) (lf 16040911015) (lf 16040911015))) (node (node (lf 92369178402948) (lf 3228021) (lf 92369178402948) (lf 92369178402948)) (node (lf 11342749833) (lf 102265856147496) (lf 11342749833) (lf 11342749833)) (node (lf 131956429430990) (lf 909832139095752740) (lf 131956429430990) (lf 131956429430990)) (node (lf 141303419347153) (lf 107763145932836) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1220629) (lf 837769597188259894) (lf 1220629) (lf 1220629)) (node (lf 12685090965) (lf 1135030259721961516) (lf 12685090965) (lf 12685090965)) (node (lf 1108007568553951382) (lf 891817742196850748) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329235005) (lf 120959433146436) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698127515) (lf 15033171984) (lf 14698127515) (lf 14698127515)) (node (lf 138001260109995) (lf 116562057658446) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135030266232520860) (lf 6125057697579801018376) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3260675))) (node (node (node (lf 1089541) (lf 3293511) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 1008889887468552216) (lf 1351717) (lf 1351717)) (node (lf 581641) (lf 9396019212) (lf 581641) (lf 581641)) (node (lf 16040960235) (lf 114358605185036) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 8633913991695749628042) (lf 8265105207707556298792) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929188018558074372242) (lf 882810541734133802) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9224480056519836713138) (lf 6936741474914936373286) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537345173) (lf 14362894422) (lf 10537345173) (lf 10537345173)) (node (lf 31339772796967) (lf 864791192066850870) (lf 31339772796967) (lf 31339772796967)) (node (lf 991317) (lf 1098986074036666436) (lf 991317) (lf 991317)) (node (lf 139104664395965) (lf 129757136912476) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506572230805) (lf 6715317487938654404632) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311901) (lf 14362280022) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564942032) (lf 6567806576947399835656) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3277077))) (node (node (node (lf 11074117765) (lf 3391835) (lf 11074117765) (lf 11074117765)) (node (lf 30239724199943) (lf 105563585773596) (lf 30239724199943) (lf 30239724199943)) (node (lf 981897982089117834) (lf 1062926485121916940) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139104396091621) (lf 91269397528596) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3154239495) (lf 10939990040) (lf 3154239495) (lf 3154239495)) (node (lf 11142328850567594852366) (lf 102262634922028) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6241820693) (lf 13556768842) (lf 6241820693) (lf 6241820693)) (node (lf 8121147495) (lf 120957688315946) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268893319) (lf 819738698689216528) (lf 10268893319) (lf 10268893319)) (node (lf 1515577) (lf 9298023806540972556346) (lf 1515577) (lf 1515577)) (node (lf 120410684874907) (lf 990906273606893648) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105595) (lf 8117513256112264724548) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615939724) (lf 783709901133545496) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516143) (lf 9298113889528636407886) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 134149546344456) (lf 1990887) (lf 1990887)) (lf 3326245))) (node (node (node (lf 11208417415) (lf 3228003) (lf 11208417415) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 1134992876326813724) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092566125265038) (lf 936830092729516052) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194287) (lf 7748461254658811691028) (lf 16175194287) (lf 16175194287))) (node (node (lf 1543675923) (lf 92369915838504) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 16912449580) (lf 12282388627) (lf 12282388627)) (node (lf 134705007206549) (lf 990889780932476978) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389615675) (lf 108863999754296) (lf 8389615675) (lf 8389615675))) (node (node (lf 101715631349909) (lf 8053424144) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115288719529) (lf 117660629778496) (lf 106115288719529) (lf 106115288719529)) (node (lf 12839492374438441861204) (lf 7748263089678137262088) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8658034801)) (node (node (lf 1269911) (lf 7084369463003828371480) (lf 1269911) (lf 1269911)) (node (lf 9445602264933595545760) (lf 1080987063925211232) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2007269) (lf 9002893888271801679880) (lf 2007269) (lf 2007269)) (lf 3227955)))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 1335429) (lf 1335429)) (node (lf 15100813469) (lf 138548666662936) (lf 15100813469) (lf 15100813469)) (node (lf 6912925767) (lf 990896930509520904) (lf 6912925767) (lf 6912925767)) (node (lf 16175128745) (lf 6936714439023520940044) (lf 16175128745) (lf 16175128745))) (node (node (lf 5033271307) (lf 3252619) (lf 5033271307) (lf 5033271307)) (node (lf 32438747504683) (lf 7822284270745919422504) (lf 32438747504683) (lf 32438747504683)) (node (lf 102157552558725185994768402) (lf 945846088077295652) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852679251) (lf 115459727441956) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182728842672787832836) (lf 1135007172595253302) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16443187349) (lf 9297996778346138517550) (lf 16443187349) (lf 16443187349)) (node (lf 712789) (lf 945860937725395004) (lf 712789) (lf 712789)) (node (lf 139105067245805) (lf 115462009143366) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698111115) (lf 954876376337989648) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029082) (lf 131955220676686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794719) (lf 6789140484234552836104) (lf 794719) (lf 794719)) (lf 3326211))) (node (node (node (lf 4630585349) (lf 3195211) (lf 4630585349) (lf 4630585349)) (node (lf 10773348923201055662114) (lf 10469343260) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 663561) (lf 846753702135431180) (lf 663561) (lf 663561)) (node (lf 16040943819) (lf 134149814779916) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887652997285959254020) (lf 102265520603152) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33538124898317) (lf 11677319212) (lf 33538124898317) (lf 33538124898317)) (node (lf 6241820755) (lf 945860936517435434) (lf 6241820755) (lf 6241820755)) (node (lf 13724918087124272316500) (lf 107763280150566) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14295441557) (lf 16912769148) (lf 14295441557) (lf 14295441557)) (node (lf 93696104730989123407855638) (lf 123157516910646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794649) (lf 1004417079401119814) (lf 794649) (lf 794649)) (node (lf 9445872513900345000124) (lf 7748515314347014651954) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88521223348365) (lf 7600761203478323494936) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557187741) (lf 14630715482) (lf 106115557187741) (lf 106115557187741)) (node (lf 1153045214564843680) (lf 7305676339897124077576) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3391773))) (node (node (node (lf 13221798021) (lf 3539291) (lf 13221798021) (lf 13221798021)) (node (lf 88858040197222780681601030) (lf 864776898415689756) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535523139655) (lf 860280997248581652) (lf 44535523139655) (lf 44535523139655)) (node (lf 138554573168874) (lf 101165002326036) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 11745222791) (lf 1008895936929988632) (lf 11745222791) (lf 11745222791)) (node (lf 131403384971407) (lf 963875879145439276) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045637) (lf 14094426194) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986798647) (lf 8707746001783609655338) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429642899) (lf 83570936971280) (lf 14429642899) (lf 14429642899)) (node (lf 31339772715033) (lf 8265096210403906191418) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956933029675162) (lf 1062964968028889170) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056439) (lf 9003074065242245660740) (lf 2056439) (lf 2056439))) (node (node (lf 270351) (lf 10200907800) (lf 270351) (lf 270351)) (node (lf 1564847) (lf 8265105231896812109908) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 8117396129536604045320) (lf 1925283) (lf 1925283)) (lf 3424553))) (node (node (node (lf 1140924423) (lf 3178861) (lf 1140924423) (lf 1140924423)) (node (lf 31338833174537) (lf 11274649640) (lf 31338833174537) (lf 31338833174537)) (node (lf 7583965263) (lf 1062954525352886292) (lf 7583965263) (lf 7583965263)) (node (lf 16040911023) (lf 8707745989688981749780) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570256915) (lf 100066497314860) (lf 5570256915) (lf 5570256915)) (node (lf 8929061901273685835922) (lf 1008919572671741996) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098999269653364884) (lf 846777891391242296) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980599003) (lf 134152767569976) (lf 16980599003) (lf 16980599003))) (node (node (lf 720660063086346376) (lf 864793387331960848) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12416524441) (lf 12885884992) (lf 12416524441) (lf 12416524441)) (node (lf 123709890978005) (lf 6051198663690790535176) (lf 123709890978005) (lf 123709890978005)) (lf 8657969217)) (node (node (lf 1237135) (lf 7084387477402337886232) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 666607518017028104) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 8707754990291166740488) (lf 15906676933) (lf 15906676933)) (lf 3424567)))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 303139) (lf 7896161310237346398232) (lf 303139) (lf 303139)) (node (lf 118211393151111) (lf 860268902083624972) (lf 118211393151111) (lf 118211393151111)) (node (lf 15436906664) (lf 93467883945996) (lf 15436906664) (lf 15436906664))) (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (node (lf 90068884478223274941366282) (lf 117659019165736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410953392339) (lf 12819152934) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846332147) (lf 8707709969688055742500) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981046451145187332) (lf 1135009371618508858) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16443023509) (lf 123156980039726) (lf 16443023509) (lf 16443023509)) (node (lf 8120967255) (lf 909834883244310596) (lf 8120967255) (lf 8120967255)) (node (lf 139105067049149) (lf 129755928952906) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 33537050976269) (lf 1008923970718318608) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026797) (lf 119860995244116) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843423) (lf 7453223270889304653832) (lf 1843423) (lf 1843423)) (lf 3244301))) (node (node (node (lf 2483200005) (lf 3342667) (lf 2483200005) (lf 2483200005)) (node (lf 11342749829) (lf 7084369465202851627036) (lf 11342749829) (lf 11342749829)) (node (lf 12175256455500754599946) (lf 909832137485139980) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15772246187) (lf 8707709956493916209164) (lf 15772246187) (lf 15772246187))) (node (node (lf 10470137994) (lf 138549404860432) (lf 10470137994) (lf 10470137994)) (node (lf 59927477723173) (lf 864791188308672556) (lf 59927477723173) (lf 59927477723173)) (node (lf 51132995625029) (lf 12819251250) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980549875) (lf 8707745999584586399782) (lf 16980549875) (lf 16980549875))) (node (node (lf 14295408773) (lf 117658683899990) (lf 14295408773) (lf 14295408773)) (node (lf 101717107859607) (lf 954863184614424630) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278219) (lf 1062958370959122502) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056879) (lf 7748515317645549535288) (lf 1056879) (lf 1056879))) (node (node (lf 121508719763613) (lf 756688303235072024) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953559197) (lf 138553498501216) (lf 12953559197) (lf 12953559197)) (node (lf 942187) (lf 103363220307976) (lf 942187) (lf 942187)) (lf 3522845))) (node (node (node (lf 4765048839) (lf 3293533) (lf 4765048839) (lf 4765048839)) (node (lf 127005338443943) (lf 117658213859356) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858300559) (lf 860285395295158292) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211047) (lf 114359142055956) (lf 7584211047) (lf 7584211047))) (node (node (lf 9346855575561) (lf 89620667007004) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071961176664227982) (lf 1135012667535654956) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330785989) (lf 15838576735) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577781975) (lf 108863597101106) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 1008892084880637968) (lf 1253401) (lf 1253401)) (node (lf 66524816023593) (lf 963872582892437562) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725987057755) (lf 5460866824533992112136) (lf 68725987057755) (lf 68725987057755)) (lf 2023615)) (node (node (lf 778267) (lf 1008889885857513496) (lf 778267) (lf 778267)) (node (lf 11806492703664705601592) (lf 1008922872817385556) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876069) (lf 8707709954294892953608) (lf 1876069) (lf 1876069)) (lf 3309867))) (node (node (node (lf 2751668233) (lf 3342701) (lf 2751668233) (lf 2751668233)) (node (lf 1333096278779002888) (lf 92367030157352) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 62127843434513) (lf 765702102982148132) (lf 62127843434513) (lf 62127843434513)) (node (lf 1657386792662171728) (lf 91270471270436) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12013707411) (lf 117658683621420) (lf 12013707411) (lf 12013707411)) (node (lf 16443187379) (lf 116556286296108) (lf 16443187379) (lf 16443187379)) (node (lf 5839151175) (lf 945860937456959544) (lf 5839151175) (lf 5839151175)) (node (lf 16846250203) (lf 115461338054716) (lf 16846250203) (lf 16846250203))) (node (node (lf 828750302635262088) (lf 12885426192) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 33539064487979) (lf 9298086860234290741312) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733455517) (lf 6567707497755597504520) (lf 121510733455517) (lf 121510733455517)) (lf 17249050817)) (node (node (lf 2214830105) (lf 105563317338136) (lf 2214830105) (lf 2214830105)) (node (lf 1630403) (lf 9127583752) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 8707854069482969071624) (lf 15369543845) (lf 15369543845)) (lf 3277113))))) (node (node (node (node (node (lf 155655) (lf 3178813) (lf 155655) (lf 155655)) (node (lf 4362346521) (lf 113259898847256) (lf 4362346521) (lf 4362346521)) (node (lf 125908377182341) (lf 891787499385962504) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892551) (lf 6567707499954620760076) (lf 1892551) (lf 1892551))) (node (node (lf 83572078723204) (lf 3506545) (lf 83572078723204) (lf 83572078723204)) (node (lf 12416524455) (lf 100066832859176) (lf 12416524455) (lf 12416524455)) (node (lf 132506252353743) (lf 882795693293994020) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194321) (lf 97867541135396) (lf 16175194321) (lf 16175194321))) (node (node (lf 14161240211) (lf 13087211564) (lf 14161240211) (lf 14161240211)) (node (lf 16443138213) (lf 1008926169741606956) (lf 16443138213) (lf 16443138213)) (node (lf 135804116066455) (lf 1098983324787834936) (lf 135804116066455) (lf 135804116066455)) (node (lf 70926889558125) (lf 111063828348996) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537361555) (lf 14227767312) (lf 10537361555) (lf 10537361555)) (node (lf 103916399648939) (lf 963875881427320896) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053717661) (lf 7453151213295266594824) (lf 139103053717661) (lf 139103053717661)) (lf 3162371))) (node (node (node (lf 1335443) (lf 3211591) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 963853891194765336) (lf 1368227) (lf 1368227)) (node (lf 581701) (lf 860280996711710732) (lf 581701) (lf 581701)) (node (lf 7315742795) (lf 103363488743436) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624369291) (lf 3383707) (lf 13624369291) (lf 13624369291)) (node (lf 1053944579064422562) (lf 8265069178910537269288) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 120410953375891) (lf 12819185706) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315731) (lf 9002956954059747770404) (lf 16846315731) (lf 16846315731))) (node (node (lf 117108525670547) (lf 14228414548) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098981675118133396) (lf 105565330604086) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 794709) (lf 990899676537126980) (lf 794709) (lf 794709)) (node (lf 141304224522429) (lf 120960372670546) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85837127663781805736280084) (lf 1135030259721961488) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860061) (lf 119861129461846) (lf 68723570860061) (lf 68723570860061)) (node (lf 106390194929471084095471648) (lf 91268592222216) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3490065))) (node (node (node (lf 11074084997) (lf 3293523) (lf 11074084997) (lf 11074084997)) (node (lf 30239321546759) (lf 7822257242551085383708) (lf 30239321546759) (lf 30239321546759)) (node (lf 120410416439435) (lf 990896930777956364) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429734148749317144620) (lf 90169885884436) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1140973575) (lf 819744752580083736) (lf 1140973575) (lf 1140973575)) (node (lf 25841409253391) (lf 12482723884) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158293) (lf 13154115652) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443547861) (lf 108863060230186) (lf 16443547861) (lf 16443547861))) (node (node (lf 5838659591) (lf 1135039058432458864) (lf 5838659591) (lf 5838659591)) (node (lf 9076653869361651925142) (lf 7600923351756606799930) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139083) (lf 1062960569982378058) (lf 138003542139083) (lf 138003542139083)) (node (lf 974959) (lf 8707755023276515573828) (lf 974959) (lf 974959))) (node (node (lf 6936696433977169445004) (lf 7895963151853741735960) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 532543) (lf 8043735292514105196622) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 115457848393736) (lf 1876163) (lf 1876163)) (lf 3227941))) (node (node (node (lf 13355786375) (lf 3490145) (lf 13355786375) (lf 13355786375)) (node (lf 8486322024707362447522) (lf 138548935098396) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8781650092566125297862) (lf 891817739512496148) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194347) (lf 7231925398996240449556) (lf 16175194347) (lf 16175194347))) (node (node (lf 10035389081661512728584) (lf 1008895937198424092) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11289920813158002606098) (lf 15033172012) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134704470319253) (lf 882803389875388466) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872528070710259515448) (lf 134152364916786) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 84122774184073) (lf 360464) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526455) (lf 1135009369001230394) (lf 12953526455) (lf 12953526455)) (node (lf 53332555767837) (lf 6936606350433440595976) (lf 53332555767837) (lf 53332555767837)) (lf 8658067569)) (node (node (lf 1319063) (lf 7084333434206809341976) (lf 1319063) (lf 1319063)) (node (lf 141300197728441) (lf 1135024762164019286) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564517) (lf 7748515291257270468616) (lf 7852564517) (lf 7852564517)) (lf 3408175)))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 1106053) (lf 1106053)) (node (lf 6510092321) (lf 123155503644696) (lf 6510092321) (lf 6510092321)) (node (lf 1026937276495052932) (lf 1004417075240370184) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781959) (lf 6125057699778824273932) (lf 16577781959) (lf 16577781959))) (node (node (lf 1138699) (lf 3277173) (lf 1138699) (lf 1138699)) (node (lf 12416524425) (lf 8264979106917989695528) (lf 12416524425) (lf 12416524425)) (node (lf 16107962577) (lf 909817291058266148) (lf 16107962577) (lf 16107962577)) (node (lf 17248952529) (lf 108862657576996) (lf 17248952529) (lf 17248952529))) (node (node (lf 15944596496403) (lf 864791194952532022) (lf 15944596496403) (lf 15944596496403)) (node (lf 16443220153) (lf 138546787581996) (lf 16443220153) (lf 16443220153)) (node (lf 1108007568553853078) (lf 891816086688284732) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68726792364093) (lf 129755526299716) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550627475) (lf 16107044880) (lf 12550627475) (lf 12550627475)) (node (lf 138001260044443) (lf 117661569302606) (lf 138001260044443) (lf 138001260044443)) (node (lf 1135028616763703452) (lf 6272631650169745866760) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3285391))) (node (node (node (lf 872488965) (lf 3342663) (lf 872488965) (lf 872488965)) (node (lf 24741763391493) (lf 1080947481506611224) (lf 24741763391493) (lf 24741763391493)) (node (lf 663621) (lf 860285394758287372) (lf 663621) (lf 663621)) (node (lf 16846266603) (lf 115458116829196) (lf 16846266603) (lf 16846266603))) (node (node (lf 24740957888523) (lf 89620666875920) (lf 24740957888523) (lf 24740957888523)) (node (lf 33538124898341) (lf 963862687287787560) (lf 33538124898341) (lf 33538124898341)) (node (lf 8929206032956583854226) (lf 882798991828877354) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2007157) (lf 97867675353126) (lf 2007157) (lf 2007157))) (node (node (lf 117108525703317) (lf 14631067738) (lf 117108525703317) (lf 117108525703317)) (node (lf 30239992635415) (lf 9298023804341949300790) (lf 30239992635415) (lf 30239992635415)) (node (lf 696345) (lf 1098986069003329604) (lf 696345) (lf 696345)) (node (lf 139104127525053) (lf 134155183489116) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 103914386186381) (lf 6862891440528599253016) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570745373) (lf 138552827412566) (lf 68723570745373) (lf 68723570745373)) (node (lf 1013431976714698912) (lf 6789167505832317108232) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3293461))) (node (node (node (lf 13221601413) (lf 3440987) (lf 13221601413) (lf 13221601413)) (node (lf 56628540203047) (lf 7600923335263932383260) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053955576127045770) (lf 860277698713649172) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1135039063399416036) (lf 93468420816916) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5301985295) (lf 13087473688) (lf 5301985295) (lf 5301985295)) (node (lf 11142328850567594819598) (lf 1135009369000722476) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7852433477) (lf 13959299135) (lf 7852433477) (lf 7852433477)) (node (lf 8121147479) (lf 129753781469226) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282175639) (lf 864774695634010128) (lf 12282175639) (lf 12282175639)) (node (lf 35737953558569) (lf 117660227125306) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003407855771) (lf 1062963868517261392) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105591) (lf 8707809066472044118084) (lf 2105591) (lf 2105591))) (node (node (lf 8117414155484147122316) (lf 819738698689380376) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581247) (lf 8265105228598277226574) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 6936777487219280986120) (lf 1892515) (lf 1892515)) (lf 3162407))) (node (node (node (lf 13355901063) (lf 3260771) (lf 13355901063) (lf 13355901063)) (node (lf 1384489) (lf 819747494782402600) (lf 1384489) (lf 1384489)) (node (lf 8781650092016033906830) (lf 945837291984273428) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 7453367392674450538516) (lf 16040943823) (lf 16040943823))) (node (node (lf 1812111379) (lf 837761900606865448) (lf 1812111379) (lf 1812111379)) (node (lf 16308953267) (lf 954876376337989676) (lf 16308953267) (lf 16308953267)) (node (lf 134704470204565) (lf 1062954527366152242) (lf 134704470204565) (lf 134704470204565)) (node (lf 8255135803) (lf 111063023042616) (lf 8255135803) (lf 8255135803))) (node (node (lf 101715094446217) (lf 864791188308672528) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107875993) (lf 119859653066816) (lf 101717107875993) (lf 101717107875993)) (node (lf 12839366271999406669852) (lf 8117197971152999383048) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8658034785)) (node (node (lf 1269903) (lf 100065759117336) (lf 1269903) (lf 1269903)) (node (lf 1153027620231151776) (lf 630578720997998600) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876165) (lf 7453376393276635529224) (lf 1876165) (lf 1876165)) (lf 3309875)))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 1597573) (lf 1597573)) (node (lf 12953329817) (lf 7822347312344609701912) (lf 12953329817) (lf 12953329817)) (node (lf 56630687883271) (lf 990866691188293640) (lf 56630687883271) (lf 56630687883271)) (node (lf 16175112361) (lf 7231862344203410636812) (lf 16175112361) (lf 16175112361))) (node (node (lf 5033517067) (lf 3424633) (lf 5033517067) (lf 5033517067)) (node (lf 25841543503883) (lf 864783495485456424) (lf 25841543503883) (lf 25841543503883)) (node (lf 102158438002440724053245970) (lf 990882084351082532) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679219) (lf 120957285662756) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981046451145187346) (lf 864793393975787578) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12684927125) (lf 105564793733166) (lf 12684927125) (lf 12684927125)) (node (lf 8120885333) (lf 990895278490615868) (lf 8120885333) (lf 8120885333)) (node (lf 139105067245789) (lf 129755660517446) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698373275) (lf 1008922871206674448) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 13825409102) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778331) (lf 6936714436824497684488) (lf 778331) (lf 778331)) (lf 3408135))) (node (node (node (lf 1409392645) (lf 3244363) (lf 1409392645) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 963856087935975452) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1477224662940811272) (lf 882810539720867852) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 16040943787) (lf 7231925394598193938444) (lf 16040943787) (lf 16040943787))) (node (node (lf 85771370446980) (lf 105564055535632) (lf 85771370446980) (lf 85771370446980)) (node (lf 59927477723179) (lf 954858784151683116) (lf 59927477723179) (lf 59927477723179)) (node (lf 5704933445) (lf 945849386612178986) (lf 5704933445) (lf 5704933445)) (node (lf 13724936101522781798484) (lf 114360350015526) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10537312389) (lf 1008922871206674467) (lf 10537312389) (lf 10537312389)) (node (lf 93696104730989123407757334) (lf 12214796342) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120967193) (lf 945864786217418822) (lf 8120967193) (lf 8120967193)) (node (lf 9445872513899808129212) (lf 8707746006181656166450) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506840682645) (lf 7822122132363240767512) (lf 121506840682645) (lf 121506840682645)) (node (lf 12685107357) (lf 138553095848026) (lf 12685107357) (lf 12685107357)) (node (lf 942181) (lf 8707628889501600137224) (lf 942181) (lf 942181)) (lf 3440925))) (node (node (node (lf 7231862348606289805445) (lf 3178845) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120682653817520134) (lf 9298023790048298139676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929465358) (lf 765693306889125908) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 138554371817700) (lf 103364025614356) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13892706439) (lf 89620399194136) (lf 13892706439) (lf 13892706439)) (node (lf 855780147877691534) (lf 1008911876090232876) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995510293) (lf 14093639762) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 101167015591986) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159239) (lf 1134990677302771728) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136297) (lf 954865383637680186) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029609626) (lf 1098993770618060882) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056431) (lf 8117504250012521594950) (lf 2056431) (lf 2056431))) (node (node (lf 778273) (lf 927825091356885016) (lf 778273) (lf 778273)) (node (lf 1581121) (lf 963886876543598676) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 8707691939896383438856) (lf 1990851) (lf 1990851)) (lf 3457321))) (node (node (node (lf 22541666230281) (lf 3244397) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833158153) (lf 927833887449907240) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436465169) (lf 1062930883168428052) (lf 5436465169) (lf 5436465169)) (node (lf 16040714415) (lf 8707754996888236507156) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570453523) (lf 102265520603180) (lf 5570453523) (lf 5570453523)) (node (lf 12685090995) (lf 113257751363628) (lf 12685090995) (lf 12685090995)) (node (lf 1098995421161226388) (lf 882810542673657912) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980598971) (lf 107764756545596) (lf 16980598971) (lf 16980598971))) (node (node (lf 828750302635278484) (lf 12482723856) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106115288604825) (lf 138551351017536) (lf 106115288604825) (lf 106115288604825)) (node (lf 139103322218715) (lf 6124985639985762959368) (lf 139103322218715) (lf 139103322218715)) (lf 8657838145)) (node (node (lf 1564823) (lf 102264782405656) (lf 1564823) (lf 1564823)) (node (lf 614467) (lf 738665112055087112) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 8707773004689676255240) (lf 15906676901) (lf 15906676901)) (lf 3473719)))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 8265096191712208519192) (lf 319523) (lf 319523)) (node (lf 1035945575865442498) (lf 666609717040283660) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16108011688) (lf 6936741460621285212172) (lf 16108011688) (lf 16108011688))) (node (node (lf 13624254603) (lf 3391869) (lf 13624254603) (lf 13624254603)) (node (lf 90068884532266470469812234) (lf 123156577386536) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133605092925651) (lf 882796792805621798) (lf 133605092925651) (lf 133605092925651)) (node (lf 16443662547) (lf 7305793448880598712356) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321931657363) (lf 12886237248) (lf 86321931657363) (lf 86321931657363)) (node (lf 846777896962130068) (lf 9298113871936450363438) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 6510272537) (lf 936856481008582724) (lf 6510272537) (lf 6510272537)) (node (lf 141304224719085) (lf 115462680232016) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51129237020685) (lf 117655797940240) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026781) (lf 123159530176596) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827035) (lf 7674584199774221926408) (lf 1827035) (lf 1827035)) (lf 3293453))) (node (node (node (lf 4630683653) (lf 3359055) (lf 4630683653) (lf 4630683653)) (node (lf 15369314469) (lf 100066027552796) (lf 15369314469) (lf 15369314469)) (node (lf 12175328513094792527882) (lf 909804096918732812) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9224444023324234301610) (lf 7748515293456293724172) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 85771370446980) (lf 734172511369134104) (lf 85771370446980) (lf 85771370446980)) (node (lf 59926403915789) (lf 12214255660) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327672045651) (lf 12819300408) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662549) (lf 97867943788586) (lf 16443662549) (lf 16443662549))) (node (node (lf 7822122132367603810436) (lf 1135026963804553306) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802102669479) (lf 963870383869182006) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961242) (lf 1098987173548294214) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056863) (lf 8117450199120411656248) (lf 1056863) (lf 1056863))) (node (node (lf 103914386137229) (lf 6715371531134182948888) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980123837) (lf 16107110512) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 107761266884616) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359007))) (node (node (node (lf 79187223900077411688054791) (lf 3342685) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 100616656707719) (lf 119857237147676) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405666967751) (lf 860288693830090772) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211023) (lf 115458653700116) (lf 7584211023) (lf 7584211023))) (node (node (lf 44531361882121) (lf 819744752848519196) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781505959233624260750) (lf 13825065004) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206611) (lf 16376127604) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577781943) (lf 114361155321906) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759285257) (lf 92361929850896) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023577) (lf 981886981401952314) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332555816989) (lf 6051162634893771505672) (lf 53332555816989) (lf 53332555816989)) (lf 1958111)) (node (node (lf 188431) (lf 83570937135128) (lf 188431) (lf 188431)) (node (lf 96718788228421268288241696) (lf 1080980466855444564) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852630117) (lf 9002857859474782650376) (lf 7852630117) (lf 7852630117)) (lf 3375405))) (node (node (node (lf 79790579942186610048679940) (lf 3285391) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716168335525) (lf 1134999473395957800) (lf 101716168335525) (lf 101716168335525)) (node (lf 7584096337) (lf 12819136548) (lf 7584096337) (lf 7584096337)) (node (lf 13577380161132323242064) (lf 6936723459416915230756) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 14161191059) (lf 119857706909740) (lf 14161191059) (lf 14161191059)) (node (lf 12685041829) (lf 1135023662652096556) (lf 12685041829) (lf 12685041829)) (node (lf 5839151127) (lf 945857083193573432) (lf 5839151127) (lf 5839151127)) (node (lf 16846250171) (lf 120958896275516) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269787) (lf 1008911876090232848) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 7896161332227578953792) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053766813) (lf 6789068426640514777096) (lf 139103053766813) (lf 139103053766813)) (lf 17248952545)) (node (node (lf 2214830097) (lf 7896071238244798824472) (lf 2214830097) (lf 2214830097)) (node (lf 1663171) (lf 846751500964691976) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 9003001974662858768392) (lf 7449927719) (lf 7449927719)) (lf 3359035))))) (node (node (node (node (node (lf 155659) (lf 3277117) (lf 155659) (lf 155659)) (node (lf 6509830169) (lf 116558433779736) (lf 6509830169) (lf 6509830169)) (node (lf 125358554259650) (lf 1004411577682149384) (lf 125358554259650) (lf 125358554259650)) (node (lf 1892519) (lf 6936642381429482881036) (lf 1892519) (lf 1892519))) (node (node (lf 92368171745412) (lf 3539313) (lf 92368171745412) (lf 92368171745412)) (node (lf 11342766217) (lf 819747499211669544) (lf 11342766217) (lf 11342766217)) (node (lf 15034097870) (lf 891817740586237988) (lf 15034097870) (lf 15034097870)) (node (lf 17248952557) (lf 101166076067876) (lf 17248952557) (lf 17248952557))) (node (node (lf 14161436819) (lf 138549404860460) (lf 14161436819) (lf 14161436819)) (node (lf 16443138197) (lf 119854821228588) (lf 16443138197) (lf 16443138197)) (node (lf 1108007568553951430) (lf 882810542942093372) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329366109) (lf 114362363281476) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361547) (lf 14362001424) (lf 10537361547) (lf 10537361547)) (node (lf 103916399583387) (lf 1008911877701107776) (lf 103916399583387) (lf 103916399583387)) (node (lf 1135030266232520916) (lf 8117233999950018412552) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3187075))) (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (node (lf 1400995) (lf 8265123213309972791320) (lf 1400995) (lf 1400995)) (node (lf 4765294601) (lf 765688908842614796) (lf 4765294601) (lf 4765294601)) (node (lf 7315742763) (lf 107761535320076) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624500363) (lf 3408255) (lf 13624500363) (lf 13624500363)) (node (lf 1053937981793255562) (lf 8265096200508301541416) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8929206034056162730178) (lf 860285396771553322) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315699) (lf 9003074047650059616292) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295408787) (lf 14228676692) (lf 14295408787) (lf 14295408787)) (node (lf 1098981675520786580) (lf 7822284278442500816950) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 8120967253) (lf 1062957277017636932) (lf 8120967253) (lf 8120967253)) (node (lf 139104664527069) (lf 129756465823826) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127663781805736280076) (lf 138546787581968) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738221912093) (lf 123159664394326) (lf 35738221912093) (lf 35738221912093)) (node (lf 141302345474257) (lf 6567788562548890320904) (lf 141302345474257) (lf 141302345474257)) (lf 3522833))) (node (node (node (lf 13221568645) (lf 3342675) (lf 13221568645) (lf 13221568645)) (node (lf 56628540153895) (lf 837755300651417628) (lf 56628540153895) (lf 56628540153895)) (node (lf 129206509461643) (lf 990868890211549196) (lf 129206509461643) (lf 129206509461643)) (node (lf 13429788191944845590572) (lf 7231862348601457147924) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3154255887) (lf 837759151089598488) (lf 3154255887) (lf 3154255887)) (node (lf 61026049810471) (lf 954865381221548076) (lf 61026049810471) (lf 61026049810471)) (node (lf 6241820741) (lf 13288333382) (lf 6241820741) (lf 6241820741)) (node (lf 1135041812513980628) (lf 114360618450986) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5838921751) (lf 138549404860536) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 7822284280641524072506) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733373595) (lf 945870283775557712) (lf 121510733373595) (lf 121510733373595)) (node (lf 909407) (lf 8707773037675025088580) (lf 909407) (lf 909407))) (node (node (lf 8117288054694580748428) (lf 8264898033328603856920) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516155) (lf 8265096221399022469198) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 120955406614536) (lf 1876131) (lf 1876131)) (lf 3260709))) (node (node (node (lf 11208351879) (lf 3514795) (lf 11208351879) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 7896134290838605381660) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8191291231262545068174) (lf 891794096455729172) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194343) (lf 7305712375291212873748) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035389081661512712200) (lf 89620667629596) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 11289920815357025861650) (lf 16107044908) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134705007206597) (lf 891810589130145842) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056315) (lf 103366441533496) (lf 2056315) (lf 2056315))) (node (node (lf 101715094462601) (lf 113254932512784) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639145) (lf 113262583201856) (lf 12416639145) (lf 12416639145)) (node (lf 68725987057693) (lf 7231754255613330292744) (lf 68725987057693) (lf 68725987057693)) (lf 8658067553)) (node (node (lf 1319055) (lf 95667712540696) (lf 1319055) (lf 1319055)) (node (lf 869299194305118368) (lf 1008926171352268890) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 6778560549) (lf 8117450172732132589576) (lf 6778560549) (lf 6778560549)) (lf 3457327)))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 1138821) (lf 1138821)) (node (lf 10805813401) (lf 131951596797976) (lf 10805813401) (lf 10805813401)) (node (lf 1630279) (lf 945860934235734024) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 6272631652368769122316) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739467) (lf 3309941) (lf 1006739467) (lf 1006739467)) (node (lf 828755251310133384) (lf 9297996775047603634216) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1728595) (lf 936838888822538276) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837136) (lf 111061680865316) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 15944596496389) (lf 12215148598) (lf 15944596496389) (lf 15944596496389)) (node (lf 12416491669) (lf 7822239238048180518958) (lf 12416491669) (lf 12416491669)) (node (lf 9076798001593970114710) (lf 909830485197799484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658288700) (lf 134153572876356) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111123) (lf 983056) (lf 14698111123) (lf 14698111123)) (node (lf 7010609527555859234970) (lf 119860592590926) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1135030266232471708) (lf 90169080578056) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3293443))) (node (node (node (lf 1409359877) (lf 3424585) (lf 1409359877) (lf 1409359877)) (node (lf 55528357437477) (lf 1134990677303558168) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436383241) (lf 828739303625916428) (lf 5436383241) (lf 5436383241)) (node (lf 15906726091) (lf 120955675049996) (lf 15906726091) (lf 15906726091))) (node (node (lf 24740957921293) (lf 92369915805712) (lf 24740957921293) (lf 24740957921293)) (node (lf 24741897609229) (lf 1008898683561574440) (lf 24741897609229) (lf 24741897609229)) (node (lf 8929206034056095482002) (lf 891806191083634730) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867093) (lf 101166210285606) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10268876933) (lf 15033720928) (lf 10268876933) (lf 10268876933)) (node (lf 65424633258023) (lf 116560447045686) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120868889) (lf 909835982755938374) (lf 8120868889) (lf 8120868889)) (node (lf 9445872513900345131228) (lf 134156257230956) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506572230797) (lf 7084252369413516525592) (lf 121506572230797) (lf 121506572230797)) (node (lf 11658900734477227884572) (lf 123159932829786) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1153045214564941984) (lf 6936741458422261956616) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326229))) (node (node (node (lf 11074183301) (lf 3473755) (lf 11074183301) (lf 11074183301)) (node (lf 56628003266567) (lf 7822284264148849655836) (lf 56628003266567) (lf 56628003266567)) (node (lf 1053962173196812426) (lf 738671709124853780) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135039063399416036) (lf 7231889370199221420052) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11745222795) (lf 963859940656201752) (lf 11745222795) (lf 11745222795)) (node (lf 96218744414351) (lf 12885426220) (lf 96218744414351) (lf 96218744414351)) (node (lf 5704818709) (lf 13960208464) (lf 5704818709) (lf 5704818709)) (node (lf 8121147447) (lf 134151828045866) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429659287) (lf 10200743952) (lf 14429659287) (lf 14429659287)) (node (lf 35737953558553) (lf 123157785346106) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029675210) (lf 990907373118521426) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105583) (lf 9002956971651933814852) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615890572) (lf 837753097467297816) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564859) (lf 9298122896727891165262) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 7231925392399170682888) (lf 1990891) (lf 1990891)) (lf 3211559))) (node (node (node (lf 13356032135) (lf 3309923) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174565) (lf 837761893560320040) (lf 31338833174565) (lf 31338833174565)) (node (lf 1712209) (lf 990896931314827284) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 7748515297854340235284) (lf 16040943791) (lf 16040943791))) (node (node (lf 3422724115) (lf 92369916461096) (lf 3422724115) (lf 3422724115)) (node (lf 12550824083) (lf 963883575726948396) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269653364932) (lf 1098983324385181746) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980599027) (lf 114361557975096) (lf 16980599027) (lf 16980599027))) (node (node (lf 101715631349897) (lf 1008906378532012048) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526441) (lf 123158187999296) (lf 12953526441) (lf 12953526441)) (node (lf 105181121531399715726983196) (lf 8707493781512778776584) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 8658034753)) (node (node (lf 1564827) (lf 8264961083723387158552) (lf 1564827) (lf 1564827)) (node (lf 1153027620231119008) (lf 666607515869544456) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876133) (lf 7674737322161552801800) (lf 1876133) (lf 1876133)) (lf 3326259)))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 1138823) (lf 1138823)) (node (lf 15100813465) (lf 7896134288639582126104) (lf 15100813465) (lf 15100813465)) (node (lf 98531217821735768159698950) (lf 1062924286098661384) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16108011748) (lf 8707601870102859120652) (lf 16108011748) (lf 16108011748))) (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 32438613270539) (lf 9298023796645367906344) (lf 32438613270539) (lf 32438613270539)) (node (lf 102158438020455122562727954) (lf 1062954526426628132) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7718199347) (lf 129753378816036) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182981044251920580612) (lf 12483584058) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16443220133) (lf 9298023799943902789678) (lf 16443220133) (lf 16443220133)) (node (lf 5839167513) (lf 891820484734795844) (lf 5839167513) (lf 5839167513)) (node (lf 139105067180253) (lf 134153707094086) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1286173) (lf 1080980466318344208) (lf 1286173) (lf 1286173)) (node (lf 9224227823600260169882) (lf 138552290541646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778327) (lf 7231862342004387381256) (lf 778327) (lf 778327)) (lf 3457287))) (node (node (node (lf 2483134469) (lf 3260747) (lf 2483134469) (lf 2483134469)) (node (lf 10773348921001831055364) (lf 85769960390684) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1663051) (lf 882782499154460684) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 7231970430594467725324) (lf 16846250187) (lf 16846250187))) (node (node (lf 85771370446980) (lf 1335312) (lf 85771370446980) (lf 85771370446980)) (node (lf 59926403964941) (lf 1008901980485435436) (lf 59926403964941) (lf 59926403964941)) (node (lf 7852433491) (lf 990885382885965866) (lf 7852433491) (lf 7852433491)) (node (lf 13724936103172250566740) (lf 115459861659686) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 117108525670533) (lf 1008922871206674499) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957927) (lf 7822347328837284118582) (lf 101717107957927) (lf 101717107957927)) (node (lf 991257) (lf 945864779774967878) (lf 991257) (lf 991257)) (node (lf 9335178535360133824700) (lf 7305793459875714990136) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 103914654638221) (lf 702645112806801432) (lf 103914654638221) (lf 103914654638221)) (node (lf 16980091067) (lf 131956428636256) (lf 16980091067) (lf 16980091067)) (node (lf 827459) (lf 97865662087176) (lf 827459) (lf 827459)) (lf 3473693))) (node (node (node (lf 2617319431) (lf 3244381) (lf 2617319431) (lf 2617319431)) (node (lf 100617059377319) (lf 113260167282716) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858300615) (lf 12819005460) (lf 114912858300615) (lf 114912858300615)) (node (lf 138554573168868) (lf 107762072190996) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 13892968591) (lf 1134996726496591896) (lf 13892968591) (lf 13892968591)) (node (lf 1071961176664260774) (lf 1080969471201902636) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045589) (lf 14765514844) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880279) (lf 103366038880306) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642887) (lf 864776894657298448) (lf 14429642887) (lf 14429642887)) (node (lf 66524279136281) (lf 9298113878533520130106) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956382669815962) (lf 1062970465587028060) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 9003002015344788996178) (lf 2056383) (lf 2056383))) (node (node (lf 221207) (lf 954846689523761176) (lf 221207) (lf 221207)) (node (lf 35738222010401) (lf 8265123246295321624660) (lf 35738222010401) (lf 35738222010401)) (node (lf 1990819) (lf 7231970428395444469768) (lf 1990819) (lf 1990819)) (lf 3162411))) (node (node (node (lf 1677860873) (lf 3260781) (lf 1677860873) (lf 1677860873)) (node (lf 10920724715757726105608) (lf 954855485616783400) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 62128917192783) (lf 1098983322371915796) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 8117513229723985657876) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 105564055535660) (lf 10134659219) (lf 10134659219)) (node (lf 12416606373) (lf 963886874261880876) (lf 12416606373) (lf 12416606373)) (node (lf 1098999269653250196) (lf 882806688410271800) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16846315739) (lf 108864268189756) (lf 16846315739) (lf 16846315739))) (node (node (lf 828746454143238280) (lf 1008908577555300368) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864792845495894168) (lf 7822347334334842257472) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 123709890977949) (lf 6272559592575707807752) (lf 123709890977949) (lf 123709890977949)) (lf 17249050865)) (node (node (lf 1564815) (lf 837753101628162072) (lf 1564815) (lf 1564815)) (node (lf 680003) (lf 860280996443275272) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 8117504215927661133832) (lf 16443547845) (lf 16443547845)) (lf 3506487)))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 1204363) (lf 1204363)) (node (lf 352291) (lf 8855392002071987912728) (lf 352291) (lf 352291)) (node (lf 963883583311200390) (lf 860277698176778252) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16107995304) (lf 8707628891700623392780) (lf 16107995304) (lf 16107995304))) (node (node (lf 11476787339) (lf 3416479) (lf 11476787339) (lf 11476787339)) (node (lf 102816082649227) (lf 131952670539816) (lf 102816082649227) (lf 102816082649227)) (node (lf 118211795902611) (lf 945847187588923430) (lf 118211795902611) (lf 118211795902611)) (node (lf 16443662515) (lf 7748515306650433257508) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268876947) (lf 963875884313002048) (lf 10268876947) (lf 10268876947)) (node (lf 1098981675520901284) (lf 1008901982096457774) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 991319) (lf 1004417079266902084) (lf 991319) (lf 991319)) (node (lf 141304224719069) (lf 120960238452816) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51131384569877) (lf 1008926169741606928) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311931) (lf 131955623329876) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827031) (lf 8117306057544056471560) (lf 1827031) (lf 1827031)) (lf 3326221))) (node (node (node (lf 4630814725) (lf 3162451) (lf 4630814725) (lf 4630814725)) (node (lf 1026913085091496068) (lf 819740902141902876) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12175328519691862294538) (lf 936825694683004940) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1941613) (lf 8707745985290935238668) (lf 1941613) (lf 1941613))) (node (node (lf 10470137988) (lf 756694357796782104) (lf 10470137988) (lf 10470137988)) (node (lf 59927477723149) (lf 954863182198259756) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132995624981) (lf 12819333180) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104664461525) (lf 101166478721066) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1237015) (lf 1080987066810892384) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 1008906380142968886) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733439179) (lf 936859779543466058) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007735) (lf 7674737348549831868472) (lf 1007735) (lf 1007735))) (node (node (lf 121506572181645) (lf 7084306412609045069848) (lf 121506572181645) (lf 121506572181645)) (node (lf 139101174472861) (lf 138554572243056) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892581) (lf 108860778528776) (lf 1892581) (lf 1892581)) (lf 3490079))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (node (lf 127005875314855) (lf 123155772080156) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912858267791) (lf 828743701672427540) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584210991) (lf 120956211920916) (lf 7584210991) (lf 7584210991))) (node (node (lf 10035172900632860393480) (lf 837759151358033948) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1466419) (lf 14227767340) (lf 1466419) (lf 1466419)) (node (lf 121510330785941) (lf 16375513183) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577650871) (lf 115460666966066) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677893641) (lf 11274616848) (lf 1677893641) (lf 1677893641)) (node (lf 66524279021593) (lf 1008908579166224442) (lf 66524279021593) (lf 66524279021593)) (node (lf 51133398294557) (lf 6272523563778688778248) (lf 51133398294557) (lf 51133398294557)) (lf 1958079)) (node (node (lf 778255) (lf 1134990677302935576) (lf 778255) (lf 778255)) (node (lf 11806492703664705601568) (lf 8265123247394833252438) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315693637) (lf 7305793433487435923464) (lf 7315693637) (lf 7315693637)) (lf 3391789))) (node (node (node (lf 92919001325703) (lf 3375473) (lf 92919001325703) (lf 92919001325703)) (node (lf 92919941079177) (lf 95668786282536) (lf 92919941079177) (lf 92919941079177)) (node (lf 6510223377) (lf 11006631972) (lf 6510223377) (lf 6510223377)) (node (lf 1657395039200723024) (lf 93469494558756) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 12013723795) (lf 123156241842220) (lf 12013723795) (lf 12013723795)) (node (lf 12685041813) (lf 1008923970718318636) (lf 12685041813) (lf 12685041813)) (node (lf 135804116164807) (lf 990893079467360312) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846119099) (lf 129754989428796) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959660571) (lf 105561169854480) (lf 3959660571) (lf 3959660571)) (node (lf 67623924949035) (lf 954868682172563520) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218709) (lf 6936642379230459625480) (lf 139103322218709) (lf 139103322218709)) (lf 17248952513)) (node (node (lf 4362346525) (lf 8265006119719660945432) (lf 4362346525) (lf 4362346525)) (node (lf 1728707) (lf 846751503112175624) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 9003074032256896827400) (lf 6912794663) (lf 6912794663)) (lf 3391803))))))
set_option maxRecDepth 524288 in
private def p26119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15462ce85508aab16742aa4f6587fa3d922d6c59b0b5916ae2cd85aa8b63166c2d84ff18bea3fc281ac22720690efe10883be9f3b167c7ce4fad87a23eb2841c04d1c293e2e1128f8a9ef301447bc508181de0b947fe81188fa7225c3e95059829e41640b947f3912e1fca83fc06703f141f683c86b2a0f706240e25079903e223a83bc21507d941d63d6888ea0e7019c8358266a0e317cc206506f8c92192c2ec4f8f83263e3a836c2290dea1bbc179506b81a6033c01450698afe16ba833ce5f1dfa066c7175065896e13442668e6ea0c71bcc2be8732a0c316fc05f505f8446181c7fb800d04d141760bf81a4a0b717a430d47bb902e1eea6c3c6f5072135fe303861a9adb14bc293851514452a0e33386650bb126fe1e8814d0681225644b8894937b35b454189bf06a226f2541c35d06ae2a0a6b6c35f06aa0d6c4f54d5b9afe35b40cf81a11ab535b66c3819b1ad9376630386189aff35fc6b2819d1bb1404e2fd9012a0a31d343a9872e950f2a1c82850598b3e3dbc82486db0a193ca67878e6309863ca282bc21702e938e65548a2100ea26624fbca0113ee0e6c4ee4e37970a0e745ad4e079c72381c2618e36a0ab0ff431d85d8a0a7166c10b87790b5d0e4e1e783929657078c0f58170952b085c2d74a87952a0d641a78a86952b2a541a98b2aa0a327c44e4834d1401413e822820f03d60722826c0fd0959412e823904980c609a2823c60f0c161d82172c22105c941161078170a0870afc70844ab87fe03f425550418dea0e4a7e8c7771fa140fe1ff84aaa07b089430382649f030f3410a83bd07d51f8e7c087e2a077031c1664395879e0e5281cc3cf0dea0e5281bc189039540d631d80a7055140ce2c1848c85b70f4c16d5031879a08441f3502f9c36389415a8e30a05b0b5c339c6730cde1762815c21f01220a72814c9b712a602bc4ee43ef8f020fba813ce5302be36e2812c14f0a151e461fa86290f22407a811c039203940860f181eb02e5407e10f8095053940762ef8402903f217c40f501b83c607ac0bc501981e200ec2628f9f10873e6408b47ad90be1eb211bc5e50436210c41f887d11321f1c4448237202f0d7c359501590421ebe40487aea027014c05f4f6f8c223dba808c5e90c0e3fa2807c3cd0f0208641f5500d8f0208641f6500b8cbe0f2c06382ca877f0efc3bd83eca013197c320867c87bb1da41ee50078b261dc424185a49f9717740188fcaa00b17743848646a0071784313821f01223ebc14d90018fae1f027ffc69509a203bc08b82e51ffb1fa43d445b38f0216ca7fdc15f09a2045a3f4c8990fd116ce2cd82190b653a8675085e50bc23d4a750cea10bba3a8a0bdce8b04e23aca0bbc17703ca05ea7fcc13309ed0cce1e483329fef17bc05f4fd9878a3f627fac3371edd3fce2f78ff1809602fa7f7c8a50fc53fb60af8e4504e2392a3d9c861113e1eca7f5c14f02f120f633f8f8110793fa637886ef0bb108fe7488eb504e2370a05fc223047d02ee05d800f017d099e11282669edf08947b74fe7879a0fba7f2c1d901c511a62d080d708d13f8e04e844e9fc318dc2ec4fdf8bd218bc3284fdd8b2608347ec85a51fb7204c432c86710c93f6610683e09faf012407b80289fab1bb40c183809fa70f3c37e8fd18cca1d827e7c59b0b0216ba205c0510815073e10c83ee839b07340f181ce9f9b136407781188f331f0c44d87989f97086c15d82389f931ddc3974fc7843608da7e2c8750f893f0e38386469f831cb432945c58b8a16fc2104fbf8e0e135c35a4faf843600dc7d74fbd84360ab411c4fbb8c4e0adc3224fb9841e05d27dbc0b5035206cc0fc4fb5870e07e27d9c81b10eb224c43a41b7836e02d27d8c7090d691e363c6888d0d693ebe15e82389f5b1b7c0ac8344906320c444c88189f5720c444c87c09f53005c0078097010a3e9e0b4816503f13e962f1803d09b2100a2eac5d50b8610327d1c6870d061d827d0c4c501e204627cfc5e504713e7636f81590a153e6e08c8f998f8e1eae43e87aa9f2f01342054f958cd21a3a7c9c1e703ca0b6c3ac83469f2319ac16d4f8f8de6154a045c09b01690226045800d01113e362cd85b29f130ff47c44f8b8c0e0a1419d806b04d13e2631d80a7089903e637e839081ef03e407b81f89f0f0fe42f9840a88d319d423442d987a60b6239cc5a10cea11b239bc7370e961ce27c2c5a108d120ae42f882a9f071d2433f88a31f03229443f4823913220c23c3c78710453de61fc8f788faf22643eb4f7f829e07e2412c78d10851e263c488249efb20d444988408f2310f43c887da9ef720c444c88728f9f226c3e74f798bee13b42064e1587f217b420542d587a60b52016c033006200b40158f791c2a20e61fc840a8f231e4441c4f798bde17b470a47cd91321f323f5c7eb0fb3224c3ec47a391061e8a32bc15302ae00a2329c6570b82194a7bbc15502a200a27bac14b029200a21f6c3cd07d93dce06380e49ee317a43474f6f80de09a21efc3c507bd3db670d82bd1d993dae7088e97056e39fa7b4c2bd1c653d9e29485270a2228927b2c1870316113a11ac21b04693d8e3a8874b03120e4a7b0c06700d607e27afc04d081939de25a84c71ced38067af8f61005a00c47004f619ebe35cc01b8d5a9ebf00bc01a803b1ab93d7615f82b51c353d6e15a82bb1cfd) (ReplayFast.packedGroup 6 0x40ec0415103808e1022880c60d084513f640481810dd2078427e853c8397062c2bb81ca9fb708347ed50ff87be069c87ec7b9102543ee79082bb1d2143e63be8f8c8b071de42c150d982fe436287bc185030e00a287ac14f0a1943661d290d8a1e701e48425039831240e2878c74d0ea61cd243dc79f10f543be1498ec0a1db1b5c3b046a38d461d82875c2110efe0fb281bc211206d43a601c80b28dfb1bf41ca50e7841e05e2872c49b0aa61d4c28550e38de615d439a50e18f0a1f0411c50df818e197c80850dd87561da41ef50db8eaa0e5286cc6eb070516c63be85b0a1af18c41524f7f8b3e3dfa86ac3df0e2221f643e880ca1a704a408e8028a1a301dc07248618ee2218480350cf809a102285fc773217d19be16a82db0cde0aa2866c7cb1041432e2ba85aea1933ddc1a340e38ace038a863c6ff0aad1ece10a83751fcd038e1008483015e401c3d9886303b21e8c07150c5829a0d12861c049016d43061ef90a301c542fe85388150cf922863dd88a0a17b060c3768382a177079c0f98172a17305341a34fe59fca069a85bc60704cd42d62f98406a167084c7c650b183161552857c49b0a9d115632e8454a15b01e407250ab8c22108a84bcfc50c8d1ece10087b29f27083c09681c690ff1bac7c9865f052621fc7f787fd212e0b2a442c8850cfd42a60ca86ff0aa91a0608881a48cf71a0439d867aa14f07fc852c77307bd428e3d288128b07160c84c50a18eea0f7a3d9d0070f66069a7edc77507be3f6c2d2509f910219fa84ec0412137027405e48878de6155240ac815110d426610985aea12f07641c15095a076021a849c65d0cfd42464328884a11f1e9c072508d8cd60b62845c67505b14196302861a9e53419479450899b7a13346e550878bda101a842c0e50f4e19fa839c0e70f461eda838c825103941a6374853ca0b307cc0bc48618e2221f443043ef879a0fba825c12102e9410e1088fe6a077017c03081f88f2f1e3c3cb502d8bd2186280ec2151fcd40660f0886ca023038c33e87a78f4e221a804c0c901c9400e6b08dc9056e36a27ffc8810cf93fee33582d69fbb0a441c14fb780923eda7e8c22520b13f361e9902c9f8708948254fbf84423ffa7d4c0991f513ef611290729f3f00bc7fd4f938eca4022543c5dd1f7d26f62f28fb0915717747e148a9878a3f72453c59b20d122963788fd08f2302543c848a38576410a44fc3cb207522764de8a869137089480843dd878a0f7244cc21b2031225e1f8901c91270af4801488d83d23e4a0e7c77d039d220e01d8f9e90cf17947de41b7808206da42fc03d1f99214602080868463086c11843e1878a0f82165c3cb05950a7610f829c8537087c14d444187ea110240bc2091ee516962c985a4866b0f2419a4255843a0952129c21d04a50b361e582cc85930f2c164443d87ea10f2198c3c9066108ce10d82328473086c11c42e784420b9a1edc3c507b50f661e283d888070fc4201449587ee125220bc3f3082d12461fb849089330fdc24c449387ee124a22ac59908a9205640b88148f4f205c3d341e190ce07823dcc8670f71202643388508f4b219c3d2400b9012002a3e5c8090f951e7e404879e8fdf20243f7478f90be1e3a42dc85f10b51e7642f879c908b217c422479391061e4a440c88311011f9e44187e68fc3220c3f047d591061f52417c897105d21f644f889c9097227c42547ff913e1ffa3efc89f0fbd21ae452886a8f2b22943ca4849914a21223fec8a50ff91fc645287f090e321f4446485990fa2162403c87d100d1fee43e87fa90af224c42b4835912620d23cdc8930f351fe644d87f88f7f22643df478591321e1241fc899107d1d26454874890df229c3a4486d91561d22435c8a30e9116f643685bc90d321ac2de47bf90d216f23dec8710b791e5e43785bc83c31efc0f047958f7a078202ec79500b91e4e3cb805c80171e4c005478f8f1e002a3c5c78b00151e163c2800a9f1f0144274840c87030f1c1c04383878e0e0a29ec5950a7910ee1fa843a887f0fd421f443987ea10e224bc3f7092d39de2678e7687f30fe4838459d8b3a3e3a82fc28120bd361e1e78d8687df08641f74a958b362a52824c22520913d7e1fc8f5ea04b167c8125055844e4152820c3cf208141361ff904c9f030dc47c04ff58c223fd2803c20b200d3f663ba8fd8a03f18a480f4fe387fa3f8a7d2c3f11f493ebe2f08fae9f9f084c7e745c580ca17127eac3c71fa9175602685d488170fe42054f9787f23e5a7c8c3d31f2103e61e780f885af0f4c16b42dd87a60b72236c5a108d90a8e11382a2854f089c15342a5844e0a922a7c59d0a9d10261fc8408881b0fe4206440787f2101a225c3fd089511261fe844888cf168423344658b421192235c5a108d50d0e1e88342868f0f441a3434987a20d22253c3ff094d0e5e1e7839687230f3c1c8438f879e0e3a134c22504d10996112826484d7089413542a9844e0aa2257c3ff095d12a61ff84a884c70894131442387f6108a287c59f0a1d14362cf850c8a17167c285434187a20d021a2c3d106890bce11482f28557089c155442187f6108220ec3fb0839107e1fd841e889b0ff4226444f87fa113a256c3ff0959141e2cf85068a13167c28443e9879a0fa21f5c3cd07d50f9e1e683e68b5f166c2d745578b3a155a2a9c59d0aa5)) (q (ReplayFast.packedGroup 6 0xf4c0b88bf900ae057408b89e50f52405c3c289cd052a27822dbc5b70bc6330a2dbcc0f23560f3c1e88c6119ba1a7c1798305060e03a46488c4d098600f42ef85b50b6e253410e83cf07a21a7c17d82f300320c1460f8c971902479463c91b90f5220fc24a849709f214e47f18c8b012a1e1402d918d190d318664183051a55303e8d5894d181e179c2f285e1186a34846958d2705f60c0418391e519ea341c6308cab04de00ec8ff82ad22ea1f243d68c9b897246e2607ccc3193630a46078c569a6b00fc69a8fc6981f303c26184d923fa344e00f80110171303e01f91ab1a2634d46a88fc70f921eb405d81971f42046c67d815b02ba303c02080852283005c05c4d519a6a00fc115894d04820f3c1e891ff1f8e1f243d681170232056c0cb91bd05e6172c2e192071a8f01048a04d35a4122532689c2fb19ba46ac689869319a5344e01f91ab07a20f34689837702b60bd466980f1022e1eac8d087c7194a219c65f4d13807e46ac136828d1f8e48343e38c0f10e210bc2138d471a6a18148fd8d51137a0bd468951ff81d247fa906d20d1f8d47ee2f491faa41b1a4c26280f10f821f243e3883f0f5a21c424a81170a461aca905c4c51f631a4c7d84c9b99860be44a6803f193622443e58fc7241309bc65e4c9b85f20c1c64d8cdd0dc632f264dd1ab060e355401f894d193648161378fc723df1f2440f84029aab133425a8d5499370be48f7869105be326c90286b2a40f0a3c30d520585f246ac16f8c9b098233ea8f2c3cf07a618c48f25203857a08d2455c6271155480629d843e9f8b3f1432251e3856232928d1c37b234530ee61291e31875326e682830719c1253664d894d180547fe07891fd879e0f448d582f30d3e3552601cc03198547562f486890ca1300e1e883d3207a0a1c8ea8431084a300a8fdc6890c2d47e61ab835d157541861e883d304c600341e883d320c209928fbc5c90ca947461e783d107a60a948e882a2a3eb172432651f38b7e47c62e48650a3df0f3c1e891ed81f60bca59dc34d167547ae2f887270d8d47a643886b2a3cf1a7407e84e5207d479604d82aa8163024405851e3879e0f4c8f0c63b014e0aaa4a6c5ed1299477e314843ca3bb28448ecd1d91669476e2e4844ca3b30d3c1ab8b72929b326c8ec88389297252c1a8894ca3b30f441e9800d0c0e09aa8ebc8450f9147561e883d323a71844037826aa3a3172400b826a9fc718bc7f151cf8bda102a8e6c5f3081545068a08084a1fb43f40d251cb81261f243ce80b2a393115c7c451c780a213a420451c580a210228e1c065084547062fb8406a37f1eb48dc51bd8022007c05b51bb8e5a070c1e151b982c2045a8dbc1c3079e0f3439583c2a36b065c38083c29ebf17dc7af4ac3874a2b0a7c3c04d1f0d46ce2738406a3631a743634f5f89ce3d7a8d7c6b3235b148c24a51ab879e0f448d4c1070d520bca8d3c62f0c9946962f69188a3470004001829d0fd60b9a4f2c3cf07a60f344f989e5052627428d0c3cf07a646428cfc0530bf610328cec0531c29466e56c834f158146661448ff2a32f0f3c1e990d6a32b1a54077901705ca1fb43f487ad1112045c1ae86b2a02f0d441a7919486a71a54077835305ca1fb43f487ad1112405c08b435386a60d548cac11720ea1aca8c9c09101651e6e3cd87c4a323026c151518f8076045c7cc8fc6a31b1814211518b8d6621c43e35189808e20e28c3c6950d65461634e904ca30704cc0ba518187a20f4c8bfc06304c545f632f867ca2f7121487c43c7878e1bac43550c1841243028bcd0cd046945de113822505ad1a9e3bf87b28d471a9c3515175807608c28b9c5f71f2d45c610b814f0b5e45be3a6850ca2db197c240867ea2d718c4326516983d6155a8b3c14f02e51e663cc8fc6a2cb065437f8552a2c7428c1f0516182fe1bac1c0515f8dba0d2236ac7670ab616920a3c6d5028e0cd28aec60704d1456e7bb802905d60d128acc6570a191ede44087b69faf026c1138fd6a2af170430b51558a6e289a8a9ce23057a3a1a8a8c5230a5e2f4a511d1511456147c51151518a4214dc5f1514f8a62149451045d1a06a089c2ab80a3031e0aa42e88028a29714cc8a5514d82b2143a8a5c5310a3228928a4c1850389451e082810103f1451624d8506a28700348a0c017017944fe142861aa27b06241da81c4a277084c2c085aca2730f441b581cea26f0f3c0c481f8a26b06241ca5133825a05ca898c67501ae11aa897c2af18f944b67448e25055e3b02850c3830fc20f7a81cc3830fc31ffc40643b9877240e23eec20d21411cee149839b05821f743f08fef10220b2c39d83de8c3f263c5dc84831779187630e85bf0c3d3f960fe87a50f723f92098c0d304c20b6a090c121026200a2895c041016944a624d850aa0e741cc0d151198cea4462893c1f3069144963c085aea24718e415447118dd21c42890c0bb0ca638c288fc043010944760ac850ca21f158c887511ba0d60b6a88cc0d705b5445e0c481c8a22b11a481a908aa097412c0bc817702623dd2825c07f01023dd48258028a22704fc364848f0a1540463b281fd0c8202bc80851119142069a887c64109061d9c803886110c61d047ff510d8092022a885c8a10e1d422e06b908a8f3f1e7c41051098eae1cd22d8c2130b610fe602683f8a20f010c81d8028a20b) (ReplayFast.packedGroup 6 0x3e8408b88831f8e067415780ad001609242de8871104a46ba124c26d0b9217b4023800d04920584368878f0c621d246fd478f9b5630d46d1474999023722368cdd31b5a32046ea44fb80a6011c2e48693096200ac6c88661108e1ebc63c84fa8d97024c90046618962011c029800d0fb212520a2c21b043e36843188d8c80bb173c2e4804700a600ac008800d091e1774620805d028a086c6c68d911b2a0e141798f9d0fb224a20a2c5dd0c421a4c1fb8661028a1efa330c02b0bba3104258804700a61ea43e0824f1b2213ee6ca82f5022e05846c9424f857a220a0a2c02b01e6172434984b1008e014c00683f7107e125427c8423028a1e1420a8d990a4230c20a2c093082637b202ec02b0bba3104310869309620fdc10f82b7028a01743df4145856e087c01585dd1882011c02987c1110636446ca82f5028a364a02ec091043e1f5c815805d053503ce31086930962011c0298051005600341fb862f0c761b4416f80f31ae636846c680f10bba0adc10f809118821e3c6ca902b05360bd46c9814500ba1efa0a2c053008e01446b984b100561ea48dc405d87ee20fc3c28497092a0514065824f082a3f543ff805c81e71b4416f802b00a2011c258863b0c5e188434983f70436179427d886901e203cc3e087c717e62fbc6c48d770fae1efc43882bd137a224c81586b50d66198437587630d9621bc3ff83808da3011c02887db09f603d40788d7a89f712c42f2800d0056011c349862f0c7621a43e388710d661ad43b1821b0c420fdc3e087bf107e172424b84950b2a13e4374842319c61b4427d8db28da31b4410d809111261e141e58661028a032c12784150f261d22671cdb51be6024420a878490d33ebc11c82af1b691f6e006802b00a2014c02384b10c7618bc2e486210d260fdc6b98da11b1a364407885dd056e087c048878f05360b0c3ec8495108e20943f7800b0b7a0b94127832904d6362a3ecc4f909f6338a3c7c5c90c420fdc3ed87d9108a1e3c434849509f210546714ced85ce1fac61d4ce388463662670c0471b9510fe04980f1033a14ec08c87a9104620fc21f8cb98b76125a659c6890c9a17248fd4cab8c0a1082632c2b918c9329e653811899533e6c7d74ca7892e20fc3d4445388a2114c2108d98992f108c6c14c91857208e2645c385055132063968c7298f3066c7d04c778de6153a62dc89918b6220a639c6310ca931be318865098cb066c7cd823898c318bc2264c5d9f5e30c462dc7c10f8e20fc43891ae98a718ec2274c498f963eba2c3c5870b1e062c2ab4c458126189421e4c41a416066c44787ad1f4130ee31382b7205530d619b82689863210c7d74c2d8f5e045a60dc6c10e61304e36f914c97e317042df84570842005c2264b55806e00c46b3429781ea0b9c14b82388f9f1f3c3e142998a7e4132126c6890c99023663e8295049a12c4661803f0bce0a641928b55185a306c6188c8b01de08e43e087c90f8a1f2c3f487ad10ea04640cf808d188a0b9c26e869718812d5665f803f0bce32043e487ad16aa0c746098431084a2fc4632828d184b01944284c13896203bc08c8117032e067c0ad8c250862304a612c1f50eb6137428583cf079a14dc2908e3696ab179c01f84b119c647bc6404b2d8a42045a587c173051a05d214cccc3049a31f414c85e7007e12c48f785e71a690a666148c7d1986093414a8299061a13dc1e783cd23750a668d085e7007e12c414c8c5316aa31ca14cc30d2342179c01f84b105322c3c65c8b551ab12c3e66c91a10bce00fc61291e304710a662f3803f0962253410e8ca719da33bc15891ef110509361268cc2852f1fa43e0424785320a5c123424d849a31f414a8b0f1851091e10e8245048e1e5a587cb0f098e2c3c2678c6f236e133463b4b1183fe43fa587cc791976315c5878b2d19b92c3e07785e7007e0fc44a6821d079e0f4c34a8c2511063f1c5878245048e090c588829705321e5a612c69501de1f243e387ad10e2045c29b86b2965b2cb462d894d161e0cac1868c5c965b179c01f894d079e0f345968c2501de2c3c195830d1a021ca41e18197164704643d5881d08052c3e1e783d107a62c8c5878293157d304e6a38c12984b179c01f894d061a48146704b5585623182596c2b1162f179c01f8c60849b32fc63e8b55186a306c01f85e7191608e43e4881f099e100a046c37b1876309407783f107a20f4c1e6819f074a0e74622824b18921c9c5968b1705c60232125c6250c8d02364a6821d079e0f4c126824b0f7a1e14310808d0555322e15682bb184a465c6244b5598fa0a545aa8cc2990f0cac1b04b5599762d542678c569907001c1734c8184720ab463c4b5598ae2d5463cd1a119492d5607785e7007e0f3c156837b04721f243d681170a6e2d52630d1ef047131362f586c6983f1fa44024c0f8ede0f82566c3ab15990a56607829518f92fde8d681168b6f1e143d44295852a0c0c2db91ab05fa0bdc5fb8c1f19ea317467d8cf12416223c40f8fa4983f2fdc17e8295060616dc8d58cc318ae334c65f80f109b200f490591bf111d2fde1828cdc852b0c1466e8cc319b216dc614919723563fc418182f7052a314c6598ca9007a136407889e1022e05741458bf693c31eac40e8fa4852b32f47f883f118ae334c01e84d90d2603c41458c57129a08740fa81e907a2))) (q (q (ReplayFast.packedGroup 6 0x274a900c57d216147fe1b781cea3fb0e1415251f788ea2b728f7c159069147961dd90eaa3c70dc480e4a29945219ba8dfc1e30aa546ee2bf84f6a373054c25651b78a622b928d7c1eb06911e667ff81f880fb1e6403e51ad807e100a294c5290a6a2bea8c2c521160137be2128deea30317fc20b5179899a225a8b0c159068d45463e58234a29f00fc7e351118032021286ac1e51f1937ce86a90aa909707fc1eec3ab07b91e6e425880c816300dc058879b04691c460c091110e21306e60d8df3084a37a260dc43108563d12431c7550e9e306a2d2c8630b49453626c8b16a27f108406982d4a2670e14191512580d609a25f5c51f0a56286a5eec3b1055128b604e80b8943f287c5168bdd0a522faa133c06f04cd3a760358e9c9ffb3f8c84c80ba9453033c7fe4a1fa24a28a42938a1ea24b14d42978bd89fff07b47ff82d4a23b14cc8a750ff8d9e050480c50dd93b6146c4ec50d58a6a148c57f50ab93ba2c2428e8b00a13f06f405d507f801a06b274ec33b04d1366674e8d97084a366274ec42b08623a720d6c099035a02f2815c2171f193e3e0078f8ea047144c57d4a7980de32aa4e6c351139929d653c8a74a02f00bc6cb4fff870e028c3374a79882229e27fec09b05a93f8e0e180ba9fab04cc1934fc384ae02b27d0c2f9038929f60328caa90c73ffc4314a6f94e229f41cf8a6e9f37026c05c45b78b6e04627c7c01701092a5e02080b895132a5c1d18a889f0301942104f678d2a03bc1734e3781de31e26fdc0a3054d0a5e34b8296995300dc6544c31806e30c2632c03718c931062ee8c4090ff0e8c43f4deda3023f0a515cd6d1455375601b92029b6700ec7e3424f8436093a6d6c0390805092e2ef824a81c70eb4071429b856e0a6a12ec77f1fcd05560aa825c9b570e9c85340ad829a02b25aac03f16a936861d291609b3f07fc86e41cb8426072a6cec2171fd5366e3bc88a69b2b0fc481141cf879a073a441c21b1105341e0228d069b2713948c24d918ef63e02434c4c510d10a6e04886270535363629f844e9b0b19bc1514d838dbe44726bec6010c061d82643c26f190d35de04d809705b135d60c585529ab3084c2d64d51841e44ca69ac1eb03ca071a695c28d0111349e3af87590b3e055c2868d2180d207e25dbcbb7131611d45c84bb788fe11c44c1447d976e11fc23e898c976f262c2408bb684bb09741a34d0785163fda680c94d04e22fe2468d04704d2052c83f48cf919e23442ec4cfb90ae210249dc93b0a3a2502515cf6714563d9c28b8be299eb19b42ec48a98eea22a2678c2192249338e34f86c699c302942a3844e9973026c1544cb38e9e1d543974c9b84220faa64bc351069e28aa434c03b10d131e634a82e498bb156c5094bc9837a44324cbc69d095d1b2e5e48bd908f2265a13fc27f010d14ee29d8cb90d9520ae41587c898b7166c2d08486986b06f48614c2d878202ea5fbc04101152fbe0788c9a965b131435949f38076045a141c283209126f62e785c30ca926d604d82a69253014c41c48ab8c620aa2449ca630aba2ee23cfd1930f3e225a3d4c7a9023121f629a915090d31a4c2de8fa0908b070c398478d8f1a20723edc5bf23ed1f662f98f8e8f7b0adc4554793985a20823c7c3c10e611d260cd89b48da300fc8bc84028cc3045c2ded0750d69097e1a2834705da097c2ec44fb8ee61974104847b092b0f84229d09f102110fe43e870e887b18bc224441580ca107a1cac6ff032a0e52209c3ab074a27ca1fbc7690dd24352124c06f215505161db9040815b0db41a3405d81de1a5408b80099ffa0b9a003c00700a6011c6c7400799c2421c004805d000e179434984b100563172003c0ad0056002467085e5210e12c402e8c65000e1a4c2f68047001e05142f287c9111e1ad4380865510d2322c6ed41458d2612c43d68845049102b6015800919c2179484384b100ba001c34985ed008e014400780ad057a0abc0a286b31112223c41f87ad04932cb424a41458bca12c46328693091e13cc07987c90fda223c35a8701028a1954173886906f20aa20a2cdcd1ba232046d540f38f5a21145fb40ad8bca12c410d869318b5017602380511af1002e3038c348013014402380f11af1001e6708693210e12c42f6804700a60144015800d07ee18842e480f30016002400380f11ae636142f2805d0f821f1c41187bf10e21acc3718d7d0c360a146ba85ff1b061084228843c80bb179402e400ba10e338407986930962011c0298051005600340058d731b0a086c2f28093015a1f0402e40ad8b9218841fb883f0f7e1e1424a84f9082a325a02ecfaf0472362415786311aed002e8438ce101e617243108693096217b40238053005600341fb805d044202b46cd80930cc210fc4238841104a367c3d787ef001620d463c811705ca36540b08d93028a17746d0872d19663674229843c828b172431085bd04a244fc6c540ad99c2421c34984b10056179462e8ce10bca421c02e82210d2612c462d8047055e372402386311b510176258804700a600ac02e814509f6179463282490f9602b44418ddb055e18c46d7424989f61794029804700ba0514310869309620fdc42388910f7a12543598413001a172427c8423008e37cc3188db3055e148c44c40ad805613ec2f284b100a6011c02e81450c421a4c1fb87af0f96) (ReplayFast.packedGroup 6 0x19423550a5884601a47c250a180ca021a388c1fd075a02bc3884c9b8c6e11223f2c3bb06e2326a0ebc80f10161fcc3fe81d706650b2e2c2873683a31d543a5868e82370e6c14987730cbe046c16581d303b2428208dc7e51fde1ffc405838303a2429208ac6130c2a3fa2001c11b00060452945c5e90b921862799c0f101de3cca93ec19d034239525a2ca4d168a0e945bd48698bca21a2620c0351881483e0df928aa41318fc93e49db8dae276a900c77b241d229e10b88a69bab17846ea51618de64802879c6d72411437636f916084cf184413344fd8b2a13f2079c0f101e542ae24090f2950b2a1486e90ab16e543761a6835b166942ae1aa8b249edb0c7439483229be742ac6f990dc9ed71b0c2944a1ba19a3eba49dd29d143624ec5b94a1b86b60d7c4fd489391262eca49dc359142124e650d8bda919f233c49d88d4919f233c46985231271233e29a851b119d38ee7078e3a9d033dac7408f6d055e38c270ed28d1c3313342678e629c2709e43e9880e9c1f383c7094ac5959e2b145194e0f857e0ad415d8e0e9c27386470982b11c39386615e8e18a54f17cc8c452a583d6154a951c56b2543215c40d4e7996d20e9c52c4e0d9c1a0acc73c529fa53e398c2698e56a53f135c26a8f0e8c17182c13246798cf249da53dc4db233d16963b885a494e335842188e2694db29c453d835114d92a165508a9106a22a128efca7113760d7453d4e819ed60ac47b64e19856e0afc7404c3181de30c240ac4f7223919e640a86789abf02548ef4c6185720ab470c4797855a357a2cec59d18c1016e02d87969d4b12d47525295a52a0dda94ec9c115420d74548529b86b60d5455d529984ea369294bc327252b0cdc19252938bca3cba948c2731cf54a3e1588e4ca51b3c3c2688e56a517012426f925aa513057c72f52878d261ad2942cdc91b1e0ac46d452839eb210cc2168dbc9eb3370c2188f069ea73c841588ec6955b0c4c0b948638eaa1d3c39888630d762a0a555caad0a3e14c455549c7938e14c429989c8938f271c29b8aae85a30b449254f4d9eb23d4c25b8f4c9eb312d42668f58a12f0af484b51818d524602940c03b1b0149fe2f08fc6a4fb177c7504eeb9dd23bac2138db8a4f33a4415e8e2aa33749e48cd527b9d860ac47454ec59d1a0ac476252799eb63b341568e96a4073b0415b8efe9ebb0acc7ae8ecca3373b0477f82b11d113b461ae8a0c947f466c4e844538ee6114c85349cda33627344ee49ab935628fa74dd20315d138ee71d8ed1055e3a6a562c39d074e2b125a1c3a1168549168a384a893570d744d54c97841a081446949ef992e49141ae89eea4ef1dcc1f049ed86a20d744f6511da23a1c3a848d0910cf5490e2f486509adb490c88e89fe96cb2d9429b853113fd28761ae8351118919e63b9867894372f5428e8a2090fb21f46b68a1b1439097e1b3922104bd02c615780b0a41b361c9069040a4eb041c27a52738dd206042b0853c947f28fc1a789b6a48b325c59f4b65a48a2802523cb65073e0eac5234b6594d60e745b2445d842e1d3c3ac845ca4e318cc22c844883af075c1c0425580b60952937c13903991a062b48680a4db07942d7526b8d760c92858c577216148d691a8b74a4d33e0414752679eea05e28c0c107095925c62ba872e92db016c8c04953808202124a5c95312960d741ab896c92a725fc4a9834f12e149962c085b088bb43d422e8f8ca4ab1a0c92a526389ea13dc24d858aa48714dc921526181fa13ba92fc013004202da4d5c9af06a226aa7d0c1891f420e4a92ec5f10c9925064a0853311a946e68dc8a22a4b703f409e479186f61e4292cc15522b52fae2868a22944b289429085370a5a2f52512cbeb1442144c51252579b06288a8a5c60908391c3e3878a0c9447452c5115159a3f24562908c69f242149562f4921e96bb06040bf8b5ca4a715845d752518c661132927c099012e07e23ccc75f0eba0b4416987989f6b1d7c3ae923911423ed2926c0690841492e31a82a6955b2abc28c8aaca493028c0fc5247841e04ac1b9904f0392020403f8185030e00a41118229063902f60d480bc9437146c50d52458a662e1a908d21109e9490e299852d17b5490600782a6a47f012405e923d803e04f209fc13f069148ee1b783e8a47318d41525237802e034c33752358ac22db2919c04b011548c63938654a45f48bc584852515f548be295853115f148b60f2850a983f307c1d74dfb9bf60e4a906c191054d276e24e850a834b15a40d2452993b627742948b0893b7276c9068af8a4570dcc0bb522986e6485a913c12b02ed48962b985aea44706241da82e9072548861128229068548763aa874f24391e3e3aa874f0f1d487e3008616a43b1cc490dc62b0ca133d63388cf493af275c4ee852d15f5275e29b852b13ad05160c48144a4330dcc6ce5217826605da90ac49d2427142c2838157084147e61ff83fb0a0d466e8fc919aa42308a41ff86a90bb1483e1b783bd07d148364ed852913ad230e46088c30bb1241648189050bb143161b490c4a417482c58485191601482e298851f15fd408e905851f2045482e57b852b1601276e297852713b5482624e9024a40f062c0e349578402255a902c14f1aa146e628691b90a0d228604f82a68e1f14dc5dc41a58e1e22840d2447195ca11c456e52038a6a)) (q (ReplayFast.packedGroup 6 0x375299ecabd159e0d4457449cd87aa273299dc36921714ce61a682431d5d4cb63138646a4fb49f4701819f1c494c8652c8ba30ace2e7298bc04f1fed087e10f80910f09016e10e805aa61b167c2d084628fb71f6c82d44c581e213143498496a34f17cc8d3418f831e0422496c18b042615dc0e444638c0a1072230c46108c611bc986892d265a4c842fb85ad03c64c5c34e84e10d8d4cb6986846308c224b42b991c0a657139c8e053218ef215d42d553178aa61d2c2d5419383264ce2987c041261d4c56050844ca58b053c90fc20f02e547e637b83fd0aa9475e143861ca2eb3eb48c08f9ca217170c955425d83ce0972421d175007603bc4214c1986ca403a493c59714b524960ca86ff072516461d585908d5f18148e146818b8e175c36345918ad2442c34043fd87fa17c48eb44a3a5b61a7434c81f50a15118e2378c19262a24b423084631f1a079c8fc84a3262e45a47c244a3a3f2118423784631f1a07a40f381e5125a16ac2b986af262a16444938925258a487c3ac8cf50946142a90fc6f70ec23e1436b84430bb147e6230892d08de118c2d585730b322e2c60c892d08c211bc23185ab0aea16649904463a3f24cac90f8a7d08c54cae237892d08c21abc3a6932d0ae644a40f285aca3f311bc98a892d0d5e1d348fc92c508c21df430b52c58b96173420c92c48d5f165c5d58461125a4c5460c85990b2e11bc995933b0d5e4cf42d58f8d0aea079c5e793171f094cf660c933b0d5e11842cb877917594c5e98b9332a6771184496859708de4cec2b985ab0efa261c2408ba8a677165c5cc532b88c224b460c859708de1d3c2d585750ae64caa98bc4b1081a014426493170a7e134425b8c6ca673063c014533589924c5a999c4cd099212dc692853f1a45118698a8461243e4624214843318093f862518fe088c318142304fe18dae484a230c461262a10847c08fe0a58b33d4232846b088607cc97585d8a43f10a42168d1688c34c94230892d09364c54203930ca2d319a490f446188c24c927f0c00d1072118e219842d18011186496846f1fc2118c3ac875508c245a4285446388c6053c2c9870e88c711bc7f0892d0a161d4c2318f8508de3f8498a850b125a110c1fd8593125e4c8a231c1ed08c6155a7f0c5090a0e07cc3ac846a925b4cc45d292c508de24b428581e51f1a1df43a781f31fc14b16237874d0eb23e340f392c51f0a4cda962c92d08de1d347c681e50a120fec36d86d70eb24c542ca92c50c5e1a3c99a52c5a58a17625d2c5950b2e2e92964c779259124b69989333125a1d3c3be8fe1a62a16642ca846f0c2e18142358b8e925b4cc4999846f07fe4c542ca85910b2e3e3499a81e9266e19a49738f8508d62e9449684ff08323f843b053378b3216545c75335931212045d8533388de079c7c6877d266616542408988a66716545d84a278a5a289a998c5930b2a2eba997c1ed0aad4cb698a8406a18f0654863532b97562eb43578b988def1bdc37d85d8a65319a47c2532780a21032992c5970b262e9a012c013004a04f291ec00f24794c8e30186d70bb14c865cb86af17294c7e26d8406a63b1324692531b9a5a067441b88590ad94c6620584f2a62f134463851d78c5e1762314d1d7092102562cc8595012a18a422053158bda4c32982c439260a33ea989c01902793f2e7e58d089a5b16642ca8d2ca62306fc861530b89be413214cc4df053133ee2ca8593261512462ca85970d26124225ec5950b2e1a4c25e931119f61242988c5950b261c1c25e856aa61f0274014530d885a3312838c5950b2e13043499071112d4c2e383856aa0e341c424844398b32165431284389a5b024c21d4c19983210b46964c19a34a10cc60c5309833a15b2249c5950b2e03c4249530788764c164118854a60703f401453018efa16aa97fc77b07d14bf62a184ad09521b5c87a44bb89762c5a321c7090bba190a13fc04500c609fa97dd23923c23e1297cc6c90eb20cd412082da98a7029c62952f7842e16b297ac3c10e6d4bce009802101713d867b0826aa5e31cb42d75001a00208e2975c6db0a194b7680683b125b9448e1c49122a5c719ac7c892e305ad4b761f7866b06de4bbc97585bf0c0e4b749718f90a5df17242e0861aa5db10946df52eba01a0fbc335836507624ba415482d705b2034c13452e9802e033c1348f90a5cf1a9435087608a1f1b5c3b086a50a1d4b9626d90b4a5c7033c15452e199561814926806f1f214b7e0fd81fd129d4b7696c82d6a5b71a6c34c8760a5b30a146bf52d783fa0eb405781a6a5ab08241d483dea15b082423a90aca5a7048c09a906aa5a308241cd83dea59f17a430b47a789021dcc40b87a722d9458e1049162a59b197423d9084a5970dcc30e52c98afe16aa8b1d16301c94b1e222846ca58b008422752c38a0201b421152c18bc6217c34a85bca57f197c06390aaa57b3cb42638f0ea57718343b052b99afa185a956d2ad0c394ade81081c6a297092416d86752295061e094811d07a641ac0fc818721a54ad68bb802920d6018c16d52b38026006c043499789ee265c27852b184120f7a166c65f059a1f8c33fc76b0cfd4abe0a6817082273e6408952ad851e181c30b52ab8b96185a954c5cb24994a7e94f8f0b1e5a136472f411b8dd6046a94ec327063a1a7c17951f58b7e47d2946c08700be) (ReplayFast.packedGroup 6 0x88c11282271b160ab46d14797844600841138013016a23a43cb83a3116522be19782290446008411282270026407c1c8838f016a1d4c0f58c61069222bc4788243122522be19788ed075a090c46e47e58452089c3f288b1117622bc1d683a3128522be46388ae8fcb403449f87e5121222fc29a88ee8fcb1dfc03a93c3118e1f9448488d6918f1dfc83b47e5875a0e8c3f2890911791f961148227203e1f9446353c38bae171c2e985cd1212230a459c8df015e22ca474c9071176088c0108227002602d447480af0f2d23b6114822711d60eb41d188ed203e23624a1c8b3203e22b249fc943127e23fc48cc229044e0eb41d18919203e239249fc93f11fd41de00d8223044a004c83b8e891d62020c720c2711b7524fe4a18e41127e4d66010801321d6406605a8f3a9c83171c2e986770c82193c77f49098452088c1b88d911c824d62473c8bd0a6a239a467c5d70452171c2e982250b9a47bc4848369119d2426114822523de175c2e385d30b9a26fc467475d937e2352197c909044e08948bb87550eba1d3c7fd83d30b8e4ae2196c37f065a0cbc80c52d587324e5248fc76925a9147649088c90a3a247a9e0c0c922c54efe458848311fd4ef645a88b3073a22b29ddc12b06394ee62b38fdaa76f0e7c47a53b5a76a236c1ce88f4a76b0e6c1d388dea76703249d753b186b61252958c74b213143f61cf92b09e77088c113912c87030dcc147433387020cca0cac19521f939ae1148227076e361a734ce6b096a12e47344e6b9cd6133c79d53af8ede458a94cc77522c549f61b29042a29f0ecc1ca51178c0e0a1c8244353807a178c1a94f5587260e3c31c89b49e8702748614df79e3a3c8c72d88991d2137c624189649bdf011c043443f8ed210fc1ed4ddf9bbe3d0c2168dee8f230ab43c845ff816e430c020916680b717fc02d4de39bc610ac2198f549bc737dc2148df09bbf3d0c6ef84291bc53d0e215843308623d0a7a5c4cd096e3d2a7a7c4c9098e12cc7a75067a4fa419a4bec20103fe07f44be50fd8452089c37f8396a1c300540f980d101aa05e4073817483a7066c0e944958ee6125286fc07722c54176105848321bd3abe1498e1a8ff34a6475747c38ff21f0a706c7530e6531866308e0c8cfb120c33e48a78ef2229a80fc3b321c139c675f8e8705623bc2737cebf1d0e0abc7114e438efe410a498c3b5222d24ae1d2905c919b39dc73884b91e950fee2598e6e804f083c0e2802383d605d200ec76922c5005600a851f1261005649583fb004e00740118015119a14dc4984e4182660dc418e4e3d9c8638f425b8e4089fb43f495843c5878a13f44098d9e9b4309c46db47e18fc23682588c0af162107c60f887608f9b179c8a742558f9a09523f5c0f505cf0dec17387eb203d43860c4838e8933165c2ca84988437086c01b809321c11b462f386d08c8b189432253ad850209a29aec2e906860d043a9935ca757179c11a42558bfe09529d4c317063607329d3c7530e614e962c293a38d861cda2d2c20b09061692966c76b01924b329d0c33d04d14e7e1848e80a5ff0ef497f539d8e96153a3cbcd650f2e35729cdc2e9063d0ffe0f581e503910fee1fd83ff2733053c28453978cd2119239cc0d70e714e56107812b039106160c2812303914e4e10883bb039144ce8998326a26f083c89b5207841e481a557c56914bd2a9e9c98aaf0a562a9a9c9c5310a4a2aa2390c7210e2e1d829c8c77f23c54e3e97384aca71b1df484c538ba2f63e029c4c2e906914e1e5b793858a622dca8c1c14f23050aae31c8389055518ae315862d0ec14e0634e8324a6ef4ddc1f64d59837e3562928d11924a24e0274dce9b15c94e0e89183e50ec14e067c482d6888f0344223537f823e05d20c3c20f030e05d29bec1e702e94dee88c8f88a6f314fc27a53738c624dca9bbc1e705b54dd61758faca45b1d3491640f3897203ca641c37b19060a729b9c8ab054a027c16d4447888e3e1280ad01500054dc679184cd1e0d4dbe8bd848503ce3e143178f949ebb053489249bb87323d7481748a391463a5c15c8e3092bb26ec4ae807b129126ee03c8077137547be36f91ee9d9f3cbc71982b71d9d4db618883051f594da626e93688bf317e405f45458a8a326a5f8cbf108ae20e4006800f23b610829b5c45708414da634e93678a7e12b29b2c56511514d8e334841b08d54bee15180d125f531e60e48f5f038909362f4824c8f0b134c6d642518a7e364a10ec7e9043a1a5407787bf0f0a094463c50ed8b3e43b29b0c5cb0b86186a9afc6a305e54c0e2f886509dab13dc6c684f4992317946484ca79d7e3b541bd8ee683a703c463285b5194d039e021930281c303840e980e6a6bb07ac1c950a78ed206042b08b10a0731b6417683488e7f0e74853817f20710e0639f8380a1231dfc1f450078906424480352498546027c924529984de09c46dc4eafa5323aba466c8cd119600a29adc62f089d387e2e985c70ca9385e70b82ad1c3d4d66340831e947f273451f5357844e3a0447c4e43896a133472153558bd219349a9c5c90b8218629a8c5cd0b8e18629a7c5bf0845455e2e49156a69b14ac5d5534b9b06099c86e534987a61df43358760a68f0bac1a053458eaa0e4a832c5ed20c94d0e87b81c48b6312142d8534188ae29f2059c035033602ca99fc5e11f8a)))) (q (q (q (ReplayFast.packedGroup 6 0x23be00a911a81cf005407348ed802a47e2475c015261d1bde00a86f691d300549914193802a064a473c0152685239600a92b491c3005487b4115802a045246fc01525a5237600a90c891b700549334863802a218a12fc01504bd236600a925891af005492348d5802a33d2467c01522b5232600a90d28243005409048c7802a3f5a339c0150ce5231600a91069187005482548c1802a3ef245fc01520dd22f600a8a82917700547e6489b802a226a45ac0151fd122ce00a8f76916300547ba4657802a195a014c0150051176600a85d88667203c40587f30ffa0cca457c229044a0da44df48ad83e604ac0ba41f183de07c2163c5c3058d227e3b490fc8fcb13247a5422384464d5a3f1c5cb1fc1128e2cf84a28f330324856417f8f3205fa0a1c6d702851e5e01f93aa8f0b340463e477b81aa4d8a3bac03719211dc62f187848ebb082493b46e78b364d220a8c151268d111e33684468d031184635467d88c2334233cc4611a39174e2308c0a8b9b11846a545c788c233a22d8c461196114d62308c8e8a3b118461f443f88c235321eac4611a7d0f1e2308d48871f1184698436b802a0b0c197906a86630f2487f42c78b964842100c3d51355060e1da8fa082ff18d47da41438b96485209fc7f91cf63a1c1398d8e81073d4c748401b865e089c00d82c721de23e200dc2c706d60cc4100839b003616540c18209065e031c1e58229044a23ac0bf88c112061dbc1ae83e1102607840a0814311e647bc47d401b858e08041cd801b027e1ddc04180210ba623f483191610afa062c22692d50d8616c4294420184022472198c201058e0cbc198838f078e24321c7c38f045208948f7836906620804041801b0b0614721c7c20106620e3c1638229044e329a1c7c0830452088c1a5838f277623221c7c35f12450cc6114822506620d2c1ac835b0eba0d2c041822904460e3c18e4331858e0dac197843f1fb2203c40587f31fde0cc42d188cf121d0cc606382430592227c1bd874506610f1e12183c6887f0b1c1cd80830036160c47f436b84020b1c45a839b11610b1e11482270036361c48b42079c360ab4708413f8106006c1df813e8403006c1df8082832b1dc482e413f8106006c114822326a2160c0bf8195064a0c7c09c8367027e35b20cad35102fe006c04185830d8635b400d86c326a205fc00d80830b06233c09f417f810608a4111812b0a6904fe1978223044e081c50f813f0cbe19e424a8f5b277d04fe50e81951221020e041817f0d02236a041c229044e006c6c3817f01064ed4470408382fe22b411482270036361c46f8083065e08948078c191b220dbc95988dd117a04fc46c417f840208a4113801b1b0e0084009817f11624ef480c42018106403416382010042004c05a836b11f207f419780c70446089c0578e0f0e750dae00d8229044e361c79d88f4865b1de487142c78452089c00d8d87122a008400980b50b9a23da100c17f04020e741d088f6840308a4113801b1b0e05fc9da891482ff4034041413f848601d409f837b1b4d04fe1978225044e090c03a8da28107171c11482270036361c19782250dce23d446d88ff02fe0804041843f1d620dfc16382c5065a23cc09f88f70ef60dac83b88ea865b0cbc16282c70b260f2c121832d11d61dd433e40838452089c00d8d87276a23dc6c88083118104fe2c9832f079608a411287750fba204c40581e1027e21aa373c5c7044600840098681055a0acc05a8e108d03497c79d467da40223da2e3c8f90b8e08a4113801b1b0e008400980b51166386a2e3c01b0042004c05a85c70b9a23844728d9111cd175e32f877120161f8c33e45cd87423cea2e3c229044e006c6c393b51d81006e00d8223044e387c8cd4195869e0d4446a401b803606542eb85c70ba61734340837311851a0629b890280371b9c4608907003608a4111890306ba3b9c18e831f07561a0409c88da8dcf06541128223051e01c400d832f045226fc47988b1018e1e9c480890306a214c49d788ff08de1b363be902a8d931df47e7401b803623da29ac373063910fe1148ed687ef118468841958036065447b43c7845208941138ea906f63ab20cac32f11d6065400d85d70452088c2e385d3044a1734113890711ea0fdc3b48eb119823a247608243058e09bc47983db23de202c47d83c70d9a2412103cc971242081c46443f7a76e23da09fc6c9027d0e3e1ac834d025623120cac9330452089c1c78189032a236a1f5c0392325065600d8195075623da14bc69723460a5a0cac32f07d6065412188ea87d70fac4794195844a088c73e8229044e3aac1c7818907221b9c0ca8379003623dc47588fd11b60d342b081ff214e10fc1fb80370bca400461d43eb845208941138391071e1d4c8d7401b8036088c114831f063a1a0409c8909201e42441f585c70042174c11380130c9e02d429a8e3b075a239c48c45359206230429a88fe80370dbc00d43eb803622ec1b7836b122642444a289090f2d0dae114822506d60d0c1a0874d03ca0faa3cbc8d70406251c19780c70452089c1ab879712360dbc65347978ed60cbc32f83cb0452089c0ca8391071e24f4373817d0b2a43fa00dd351201a24fc00d93c3010714d4481401ba6b21f943bf832f0036004c457890901061e5c93e88bf118e090c47688f0918f244c1d1890a917f) (ReplayFast.packedGroup 6 0x2e842988b9ca1ef184c34186890bd200842ec862f1f0a2eda877c1f326f9439e0f98f8b05b5438e8938f908f2713643c950db881605da853cd07234a429a860d0c1051d434e05182a8a19b127c28450cb951a1bac5584e1f8bd24bbc30d8e1f0ca93a9e2f185e724123a9a864c09d08d943063038c0ca173306461f84f4a15b06f491f503b8c0a4baa7a4c3cf0ec2287c81d4127824e00a26fccf491bd210b46fc4f49886210cc7a44fef9fde323a853c0ab1f1e429c61a808ca14f01040d68f8f214e254a084c1530211423e31c908ea14f06dc5e950959f5a0922847c389054941f61cb83c28e4b166c211471b8e361c9283bc6d90ec141be1e982d705b2019c825506b80ce09a2472c01711c9418e2e5903ea0bb3b5488e504b965609a2823c62d20771be42ec48e5801a2392594d0ed0db617624ffcb2913fe2e1a4c9c537140d127624e911c88ef264c23b8994a03f012c7cd4b3597aa40fa392c7250ec11b7659a83571649061e0c384208beb17d463746d98dba1b642ec46f78dee064c2aa50198b9e0bca31bc6370ec1022e026808a9eef0b0c19782cf053e3dda805d37305ad400631885d89157028c4554fef870e07e2391cc3f0bb11c6638c87230ec13fa6914919e93ff0d5c4ff4fe1875a280a282c06d0a093f5e10781c48b7b16f408c4fd38caa1bbc2ec497392e60e8c4c04fcd8c561c8432a4fbf81363d541514fbd803607b40f388df03893ee630793a09f6f09044a686a3067e18ac2ec48e5803223927dad2ef05513ea60f681e703913e9e0dc81af03f13e8e7d183a9074e29a27d1cb81075a293a035c09b2186026c59d81b300d6231a7d0c5f124613e4e1078f7e9eef22c464b4f758e3a30627b4c16f02ce07e27b0d0eb01753d6e1b391d29e97424430b4f3b80823e6a78dc5e91daf47c430b4ec598b602e2757c5e90ca93aae31892429d5323840fc4e7d8e0e1c347804e2d91623ee229dce2d0a7538c674c8f691e5d38b67168e308a773a3c74a8e930a763842718cf2b1e3638c429d8f269c5b178415e918f01e238b273dd2791e4139ae0c985529c3f1c645ec4e1ba1ea482a709c74d0eb21a3a3d4c1610f5137b67628f149b6717946d94da7a2a63bc26d1c85b10f1364632b8508814302940508c069b1738ac74882af1d8d153685c86030c3507c62a681f09b0f186c301933a9a430e3415443e19c260f823d4c32b1f7d14ee078819d006a14ec3d4418d8322063401445058a0a440205bc04902ca05a462d8d21016e06a45e94d7d8b5a16ac0f2916e9adb13848e04b35869e0d7459a4d4d8cbe19fa6a5c3d1029a07e21cac3952301352608f812f06d534fe22186fb265e11b269ac36921cd34ce14f819121b60b62698c5ed0c3534860108c5b0092232405b4d1f8ae644a43a685ae9a3b1de48654aad955a05e268cc2171a23053c0ba4d018bce46b267ac06b00ce07e22fcc0450bf133a60d481f899a3028c0fc48d986ce2362660c44d089618dc2a94cb18d8e242c34c869b0d0a1a343b0490ba5561b1a2cdc59b1215238e2cd88e2830f166c0c348f38b3623ca315c59b0c55329e2cd938e992f166c89b47218b361c82648c59b270500562cd8014991f166c9244c6b8b364d7a630c59b2489143e2cd850e98bb166c95c4c5b8b36493a61fc59b25cd30662cd92da981b166c7b04c0b8b364252603c59b1f4d23462cd88d097b3166c6be46a38b361a8a463c59b118d2f562cd9146918b166c4624bd38b3640ea59dc59b1f6d22962cd88a49657166c8234a838b3637b2515c59b1f45287e2cd8fd2943b166c7d440f78b3603da3b0c59b0ec107e62cd81f8935b083c69a81748b3f166c48584208b37167c216859f084a166a2d0c1331445166e2cd85a114fa316c699459f8b3e46942cd459f8b42167c2cd84151a3210a462d8d1e928f14645ea459b8b364c3462d8947180d18662e186188b37166c2d0842b08664c342438d32928b17c44a2400b850a002a3cfc2b70f3d14ee411883f0a7526ae7d288190fd203bc34a8e370bc63e943c9881d06ae47a24c8c6072759251e215842918190a5e1bd8296928b18c4394864e84670aec11987c70f8a21c443a89438d6a16ec80247939f4a00f43c9493f8f9a179c86691ac927b0d6c59d48f991f22f1a3f5c6970fd524e62f1907d235924ce28f8bd28fd70ab43f54923a10613da490c1392725246e4c8855b131124660209141010d245e00b8086922b317450545678aba29942ad8a5c8abb15742b38bb4922714642988baa9223173c2e18650921f00348a04413882626b41cf89ae91f311e423d8bd891c7010488248b78d2a177438486270d6a22243eb87e919051e3606880d50241088e1449012816b178c26987070f1a225a010c8b70036088c1e088e311f2088c7358917015e006c11183c10042004c05a832f044e3aba111ce1f25e6088a486c21722f5008e1078f93025a008a3cdc5610f3521f643e8a2b1271242e0368d208e23158438849098d7212842774907815e4302482c8e1038d240e053863b054d24061078b2b038923fe06a802891fb0f040c5857d272923ee1d38fda9097083c09581728f370604834879b109523de0328dee892f03c424b48f58de61cc205ec099017923ce2ec88a50c2d23c62b985af03ca44a2304c20300ee423c33f41878c124aea00ac015030d)) (q (ReplayFast.packedGroup 6 0x3dbc28385090c1e4492707c6410cf52dfe9a5826304ce09940ab92ea96fb228c10386311d5d2d2646a8464968f152c27948cd9e7e2d241d28b8887f739dc46684cb07f5291681a846893fb27f45228b81074a2d1a500d06d0e6527f652283ab073a2d5a291c97b08f62d9a28bc9fd0a2e14542918a068a2f280428b8b7e93fb2e144fe852f16f92b4656888a915f137ee7078dfaa2ef2e545c6852314093a8e75184b71d3d3cfe5238a529c13382411c42ed85da49aa0ddc1eb22ed06c60dd81b103f1155e0c9855681ff03fc79f4ebf87a2227465e49d993b246144ee49d98a3e14dc4ec44498b9e11226c6cd8d0b9e4d9a0f8c1f117a91e7e3cf8ebea4eb3a041c288a29cbb133c25a8e5ca0973ba42678e528c6f4de427b46338c6618da254c53f095103ee07d927497d72fac92b874d0ea6412a986d30d1cad4c3e4a78a0f09062832973d2e7120549be2c0926e9c1300fc70451db88ae476c7c0507787a241da986c4b91e114bf662b8cbb257313644d54eb3a11640d439c4e4b807e4ae21a9cead1d66392c1a98eb8a5e70bf44dd52e7a2623e2293cc639224649e41544e09806e00ec70452db927a13447184df195ce37c457252d591463a6a0a9c50d0a0e054c9b44b4b969626ea969cae90a6e274a960cae90a3e2b8202dc69501de0244313805aa57b240c74046198b96186275bc1ed05b1130e7258eb309863ada534cb9d130a120c5cf4a4fa57a13342648f0a948b2914534839f149d4aee8978719040d4a2e9459242a57300e470852b785d20e4c3a9938884ab095440c52b3929e263c2918986a3a313dc27a8573095d45de0f281c480d747440354907874e241a870c1e721c1239e00d88e69a9b12046a649098af224221a9c4d906a523be8bb88ee8ccb19949594f3989b24b023cfc0390f3d0b1e2e782c69177008445d46f99e7232f21c8c6f907212f6e5ed8cbc9a7f19b469f4d33819e34ca69ac14d1a69170e29f84db0b82113c00f85c30959192e3258649256b00842ec4af784822bda27ec1fd09f90f162b083c48b231da42c8421b87ea086a648c3cd1921424e3b5909296230e9c58841d38076074a959c77d26dd488615e933e820b041497e51df841e4ada467d221119d218e00d886295a728dc56c49df93be2b4a06cc0d903f12c9e7458f0d057a389a49ece451cc20af4701435986b2477a23ccb9d171611e44c24355927a2c9c1aa8b7ea03b1dfc80e52aba22e4a6e7c88d4921dd245e0078916a52739ec90550c5a22a44c488c90c51edd2a4e597933916d127fe00d88c91fad270e5548a9306ba270a46ed22111b9250661f850a91a7250429b853111a527be4f789fe9e7f040c0fc4f39929a09cc5fc4bdb929a09bc63e493392662f6a595cb2b1e72109479f450f829e43d43ad850e87230bc41c852919b9610c478752898a562ee293ec6bf117949ee0559083011949e61c58324a423173c31c91b7a3d21d822d1c6570a1515962d18564928f1494298894697ab2f546534565a642158c2b28a64917f192c3bb88bf116a43b28c1ca790c0a437420e4feda422437279bc2ed11792ca6594876095972c341cf8aca9c831fe47434b099d1239047584b03a522363a55fd22f2306482a225cfed24810296052844a956b2afc568933915692c068db8ae895f73a2458b8ef48a37146c4e84acda1ce143251bca3707562c32560c39d159928d637a91ae8e6b1d5439a49df946a0eac58149a9824604d401445278ede1da4586451b93be0eac4d443db8ede0f6a288c51b0a222c2428a8afe8a23149c2888b008a372bec28d8af886bf04bc08f8028869b4a6c56c834d15810d661af8ad906b227721afc35b06be2742595c42d08523cda57bc94d1655149e293851b8a362bda50fc5c90b9e1b8450f52778d124a0a521c39b074e290a933c5f10d8d497e192913d05e549661e190c585d24312927cc190d8d143e28792eb0bb143360a990cc832302a447081910785490678884251e0d41f67488eb504de3bba0bdc17b1b793fb621684291e0501f6018807c9c2f06f470b4e838b7e172492080be872f0f0c17483969c7722cc45883769c2f0bfc83e4dfb9c76385c15982b91d052d2e6fd921494ab16fc2e586c693db13dc70e932113da281a524c30b1fd903de458802901ee05d2520c63905490fce5a58a4914820e8c52a405b87e6016a924c6390ec1491e7738e8705763bc2922cef5086236ea91fcc2919b20af463e523191ea163a90ac2a50546170400780be871b0f440ac86df03f20e343b0521194f2360a904c1332389480e2ac8fdaa3f347bc511502f9c463bc415f8ee6937726ec901902ea3e349ec78642b1994a33641588c7ca3d3180c3704a4987360ea452451dd882626e28ecd19d25053b0e71382b31d852d2e1d383ad07422d2a8d7c7770e6146b68d68d61084e38a28d6c2bf1835468e2fd8f96a3273634794516f9dee306c15d8d989def3bdc6dd84271de9456e65282ad18f944b674882ad1d8d081e896820705720acc73f512fa32e44ba8a3cee71c460ae474351418c92192c45a90769147228c7448e25057a3bfa897cca5225e30a289bcec31c4e0adc78651279d7e3bc415b8e22a23700f4722510782724472882cb9d11522da2880c5e1252527b69448dc68dbb477436e89ed13f51b7636e91d8a1ff05840b18d78a1fb) (ReplayFast.packedGroup 6 0x367410b835493df163c5278e79248915363fc91ad1ded0d362f7854d0c360d3474189ba937326040a89283135604cc18a80bb1372367424284631dd526e6344902f245d22d645a87308b3f166c0fc859f01a200a2431c77710c61a3a4d7ce251df203746dd49ab82ee05424a5c09f19a118ce31989b9135d18ce1d38fe085272c741498b5682a349dc0a8441188c6108c00b80d526b63e12054c63301510d5e296852b14210546707815114ea1b7486e8a2484ab04547e4415193de0d5c4a58a75160603ec147848508de12c470786dd04760ca486e81512306233459a8b4b141228145a484110b0249bc09c93a904aa3c0c17e89aa969701dc12ac25518352d265a489d284ab36f46b08da51b7e09546ca4b499422279c4fd89b10ede031c4834b35931e25ec1ae894e93df252c3be821486af29d407d894b0efa384c347828f13de0d5a581c26d01f529d61f7894a94db116c0fc4a479f0a2d2406a842293730ea44dc4a3b9e023bfc3838efc945f363c6d482af1ac1288604b90c89357109c72c8f1713563b6a501ce611c9a0adc70143579dd20d5c6dc4981851e03ea217d1a1249232e21abc42f1ddd08061008a3b135e0d5c5294963888a02a24a4c96312d60d744a448f5a35e23d464d497392e60ea44c049f996de3b445dc49ef80421b7411e8f37068526064c0839b12f1252e93b8e9b01f627e45b28a2321ba44741478a030732383c18a831713de252c27b847f2405280e5b2911d1c1e27bc2988533248a0ea44fb8a2f0dea1b0c8d749f981f6390c848828f062a288c88e9201062e498a35fc6b90d7e17624a0d03b0bb223a44a049c58bc23f1411c49c3983231324dbc31f23da0c9a466c66b11dd1f6e85284628827104c8ee8a03073a27e21acca4711990d361a68a6c842b3f3c05d40fb81f617b486d835881f7187410a80fb250612141ac8d9d203605dc3928bdd042e05e46a58355262e052c8ae813f14ea36fc2188f0286b308541f780fb12ba0d646dc40079ac2001c6e247c38bee46cc678469ba44235821b1c3630f863f1a28bca0f129e11ec502427394b202bc4c240fb84e6085407d861d0efa1a247c681e91c3d09ce10a80fb0d3605dc18a8517063205dc392901b042e352c099812f02f2052c8ae813f081209ca34dc517042a0fbc75f80fb0c3a4bbc3be869b202617b47408d7f0c362f643a4c38925c6423a34dc21507de24ec707451781f6085430e877d1ff914562818b3481f703ec0bb8215262e2fac94584a78d121b32163c1bf017503ee10a80fb0426160c80784a726aa1a2487c40fb842a03ec3bc900f00360b1c98b825d1c8217a405d914725162274344868320ee1c5c2d542c781f6085480782c701760c9c80991bb1c3a24ec7738e53204e1d2471144a792761a6a163c21501f61de48078ebf058e1c4c3938bd90b561a2481642c781f60854807832d0d36227436186bb0fb6404c7f9936d094e145c87f8515136e0e9c16347db8176228a34dd2471dce3bc47f982bf1c45145628b835b138614544e242c7944240a470340fb8fb603ec98b825da336443445140fb842a403c07d825d058e38748098326858f3e8c6dd8ee71e021b8c71c425d8bd6338c363831d0b9e186434c869b1fe61b9c5a540fb8c3a2c0c10a8321064e404c7f982c701f626ec12e91d0960717ac05d8b7d1afe2c0c4dd4e418c6202ec1034beba3362fac4514d9980a2236a5f5c725167605da282c50508d909a60a78d8325d609a25eec1e903ea05e2554c12b017509ce6d38b271c621b8c2668133155108561398177042a04cc5534b3b844e012404d91a111622cea392c1e720b10d563028724842b09cc0bb93170c3a04fc3038d7f1eba416c2f6817903ce083c7fb8215186a04fc6d38e4117ba3eb45f582491b31085630e827302ee4c5c09f86071eba05e40f3820f1fee08546bf85ed0bd6416c1aa8c35826648ba1aac1771b4e30d409983549fef450c035908d216d390617f88a2986b422413a8e99099a3a2a5f5c275057a37225eecd6104ea3842139c2731d35272623580d5216d1be67488dc304ea3bba1d8cbd90bb10b7633a80d705b90d4e87f902684e7288c5ee83531fee003498b8ff30bde404c30e827320c2181c82f90b70c1e3eb437c92f284e743741d892771c1e26ec76790ff05fa1b8c13989c897bb0d4c30e825d14452c0e7fb800f1fe6404c18b830507624d741a081f31b0909762f78d7f2026097470743b1a5061a24581425da1ba097444e921507624242581c31721221fe444e8723886236e21a9c72306a617ac6bf4723827e271a37cc66b00421a1c720872286a7288c37c8b030c3a271c97783530c0e2dfc82d8e3111463a043718bdd1f5a0bfc87f8a1097bb22749748bdc84bb43747c8825d11391be6581861d1446271c97786f906a6181c5bf866b17d632e4167806b22652fae16c908b03e6019c9268bea96072c0c61a4e418cd61a1c31686310c561b7c8374b03938e4bbc7208b030bd235fa581d247160639c279fcfe309ed30d66dc861d1b4e1a242198eee960732e404d8c3522651fe67868ef5057e389a1a9c7f9160509ce801827306a53abe59384311cef37246c782bd1ac1383e6dc84311dd11ade07f82f28d6301d410192cc8b6b1adc2da86b08e2319043b28710827720444408e0e824f04ec093460f9f3a))) (q (q (ReplayFast.packedGroup 6 0x1854010861306b217640818a250d9a1a243be828906da0ff4325809b158a411493d4359944a0dcc1ac464ba336408a1acc02102061df43098a250d9a1a2430a864b116a421c342890d08c61a9c848835887fb228c8114359864e0c7c09586a305e20d641fe8cc28c97040c51286cd210e1df410b8685121a118c35380210c2a184c34c8c191e9207d46618b0f0d7604ac1ac83fd884a342a081c933128e2d9207cc6130d0e1a242f8822701f21a244d786130c9617c43638139044e006c34492650d0e0ff43419091063a300c147810311f2006c1038fc5008223545db48f98c26192c2f886c70272089c00d88f90d12499434385d90d060c74601828f020627fc64d82f293ff040c3ad8c6b21ba482a081c01f0032040c68989ff1e6d300e09c831d044e006c47c85d918061b2c31586e118d63b4486649af851a4a0a07cc01b0c2648ec05d908f05f60a3414480f9040e25944c089aea11f423c848c2810516047a847c0bb040e2c0483bd02b25a50b3e01b823480d70b3c0354e0d8616383283acd8b1d3541863448f1aa0bf004400c8086a0b3081c74d4a0194020c92826c9fb0a6e2dca823d0b923a1106620c850c883f408410b859b090a085c8b3841e86b30d6429589fc84cb0cf41325045a1864c4484c504199ea3ee25c4c49b0ab9162e82089250b15150627b84f52172162c2a0849b236d264e4c98ba094a74d3c41c473f8e7e2e241d68a529e5f2f043208bbc9cfb1c2c73e8f2e9e5b3cac3848f2c95b72b0c56d503789fe183435086e0a05b48c42c45029919205d2813c74f0eaa1cc280cc14926fd3a9e2f090971ba92ad684788a294ef2ad453b4a9b9376408a289c513153522ae45188ab040d3a966558ebe9d473a947514105a2e204149cc4a45997a4bf466e4a43948a290a597cb2f17420d445b44ea19d4e3a826e2c22500de00a21c8c8bb1b8903e607c83909f671d448844a6b8bba191c7d98fa48a8f46346ef40a58a8e029251bc5fb2311277e458812102e922ce20a8f810db6409239fca3707520e9c5354385870a40648fe46ed8dda1cfa14bc627052d1bee8b2903505521bec2a74391872217622b8c19d0ae10d2628f89de81b3008445980d906911e6e5758a33159e1e6c5714a8f87360ea4547501da73e26ea724ce491e0d402e05d81b91d8940068ad8cbe9ffb13c418984ee998333042a8496782da0222066c0c7019a259a7dbc1e5128139262678e5a979b164c2cb859917992d3625a8e488acf057c6dd455d8aba159c52f491b9236262a06ec0dd1e3d23b61d28b4c90d30f4447642338e1208ca14bc2ad052d15762ae8868916f0ad445b4e1b842e4e2a658c3b3206d18d6897923e85a718d416949ef86ce27ba113c2272001064600b8190958b18d490848ed8eee450236bce1b1d351b2e1148fb68cb717ac65842338bba08ca304c4810c110f160ff83c48b2317c44764205840a164232cc6590cb61efa23bc6d7209904de365813708ed23e6823913489070b6c80581ed208104de24188f8824b04dc0928028930326045624ea5899a3a927fbc631241a435a7f0d14924bd3f2668980bb07720bca7e2d12d1df122869bd890285a70b4c4504fa384ae43724abd0750b691b66105895684bf053436c825e97771d349364869a4a62eea291c52316e11aa62b990ae8ce348d452544239f0a119c3388422820f1aa408388d48e7321a478e42639ede1ce413148d591fe23547c24f5b8a0e14243a690d49b8f085c8b340dd9b8e03747174f578abe2ed23c6c78d08d53d4653c846906753d3e07e8d909e6f00448884f03806e4542773c8ff08d50e5625883949db73c1c3688e908e1f1c3c299c5310a6628422d1d23d24b6168a768c5bf23a53afe75f843125d93afe6de842b1e0539067228b171cad12be2778e41095d16fe84585be9177452c06980d7083d16fe45d8a790b7e44fa75cc4dd23613a0e0248373027909c674c8eb904e2372a73cc7791a3a1bcc0f48bd89c8707a42d74be591d243d21bac3750c391b5636a8be49a93352416d4c5d8e261c7462e4e41a4c213da690c5851a410dae9bd91e085ab0dac16a4e399176099a707c2170ef24bc26a4cd492175383617c89249c0f44642444dc5a116314c39c4d73806600f46b94d2186e644721cac325072a3ca2671cf5b04cd0cee1248f9d23a5036667a833b01b122ee8458a7911764aa416a4cd183da079c0e2460b8a422eaa131c26704c6182c033846c99370f4431548ff81a223fa5f5c46b01a24d6a07fc0ff18d52df63a68e0c8b3b167421e4b658a56144c5f14a6d99c229b25a5c173036b06d40d581f89693180c3904b4391660d223f2cf4f0fc92abe3a68aae966b0ddc7ce887c8fcb1f947a884b51ead2c760069312955f1d4c3ac8b2894eb1d2c2d74a43a2623dbc16e4933928e24ca4f7c36901110e561ca91a8895b46049c084ac937304b482241b18362163a09ac0bb026a06cc76240a3814634824d5c625138926065218b43149523364af847f153915964c580af14bd15362b28aaf17750d3610b877d0b5d05465dc851f174d047e08f922702a1047e4d5811f062a260208fc151069a367408f89ab0266408a1a6c11f135630d40a8411f81764a0c4d58151023e04bc466813313724074344825d0bde0d3418d86130a9a00843468689116a40745ee901b13de) (ReplayFast.packedGroup 6 0xc7c14483970c2623dc34486870d0617a47e686e1137a1cb410386ef2416229c4ec40dd895e0c7c14683970c2623dc34486870d0617a401080dd01f230fc97285d90c5640dc6ef40f981ba1a0c01084af0c2623dc45f831f05121a242f484110bb2089c317862d087a3d6c9cb93990b0e2edc83a8f87058e03e427a443d804217a4257861308221764317831f044e1a0c47b8289051a1a2421e8f87081620e40068cab0cca3e1485d8e9b1b1610cc517443d895e0c7c146927688231a0c01084af0c2623dc45f89bc81bb1a249808683004212bc30988f7117e0c7c144828d072e1a1c2f48411187e1764113862f0c5640dc2819397176e037485a8dde81bb126c6ef8f871b16037448d8de281bb037474d8d510ab903e618680f888231a249808683095e184c47b831f05121a1c2f48411067630641b9830d1ffa089c7c3905888231a24257831f051a42d4941433ba63213ba18fc5e90d120cec98086871f1a1a0c20884af1f6e079485980bb0d9a16cc1cb88f71f9a0c7c2e7863123d2142497284470dba39ba18fc5e90d120cec98086870d0612bc7db861311ee00842ec86551f420c7a208c4af0d120cec9808fb70d0e3e340f381e5072e184c47b86830bd200847e69037087a18bc32a89410aea104221ed3291ea249a219dc4af1f6e0e5c257861311ee1a2434386830bd2008421e871714560cec37087db0d4626f422585e908163db219dc8f7004217a425786130e2e28ac21e8689155e18c419d9397176e112c7c3840b234a362c0bb8e9a888f4cf4595433b91ee00842f484af0c261c5c5158aaf0c621a1c34190ed117e10f41cb8689206e0cec14791a514fa01947c2844703ce3f9c2798579249e1f9487e4579895e13bc278831901f113ce01085871186254c36e8e6f160110f62f484af11ee1a0c34380210c2618bc2ec8c3f183213cc34487170caa2ca4208890901510c7e351872d063d10462088beb087913ce317840b107242d432a800f09e615e42274397985a008434184af0c2621a447b86890d0e17a438b8655137a28ac31786310dbe291c3ed8fb7137244e48598f8d0176078c1cb820720ed26e67db8bb713720cfc14791a5089526e636f920b0dde495c6c5814d137e02ec14389b8985b0d9c257489b877a0dda390caaf0a0d1c5e3168fd28ddf040c3668a24895f1c84344905b0c0a12bc6838dde895f1a242f492ef0caa23dc562871711361bd434193730042416c30286ef0ea61bcc32487210d0e377c32a802120be022448c850f257612bc6438ade8e431a242f48721260242d42bf92ef0ca92b1634385e917b2186a214c429086636fa390d1a50d121a0c2f48021233a102c41c8e39001a003c00887211afe2aac5628e17047d1c8647b86870d0617a40108d8325de387c32a8aaf0c921c8450048f78d1230b4667868703d23e34341908f20e610b447b8cc2a11f333c0fb8e1788d62eda616c6890d0e07a47c681f50eae07dc0f783cd232e329466790f7211e424474f8c7d0c6a456c1578cbf011a30b470b509183ea423c7c3919d0c69423e90589db245d41ce5fc8433199d38e6302905a867716fc34386830bd2181471c833b04923b4414292c309fe1b2c1a250458996067c001503f8c3a35fc08f4fc78bca00c413a8fc6a04711446554fc5850e018c4284fb7a33a3a7a7ccc53f18a53dd67cc80029ee701040d68917036e302a7b8ccf522b93d36049824b10f643a27a4d17510f93cde09591069d5b1d349d343b18e3e1c5460c83b09d4707448d74e9f8512424271ed12502f1257e03b895e9b4325ec58a8b7316e21db44fd4d99a542100a3cfcef11c461e7c7744d3d806e472c1674d0b806e00c46b04d05a2460b4c3b0450583e61412653c20720ce28ca2aac50d0a121d343a98555194d33be02181748a2b14540fc4c9b83fa02bc8394c87896240fc3f24c6b84163dca601cd83147d2d362d484f6897312e42678b4c89733a7c25c8e468c931ddc2f587130c921a0c7ba83b096cb011414590a0958b040c51181212175287e88c92e093ff3a146d08eac935f12147ca45f98bf203ea4a3c2851f7116b62d685af0efa1222459c8b3273124ce0ad80888b7b1a5407785bc8edb031c32f86088ccb1df48bd8f710cca3eda3b3c76d0ece2c32485c62f260522761e683d111391f863f08d9e91f33ba43688e8691e34af474d48b58bd6242a39aca7d08951aae3a7873488c7022407d43fd82ee085c6cc43598c0a4daa1a0c28d12cd07062b9849b11e216bc3a991be815328941b9835902062894843877d042e16bc35380210c2a184c84883fd08c6176405481c10d5605e414382ff068222d431a9022916b1b8450f88a507851aae0f581f303ea05940a690c1158a4232054c6150042184c2ec817502ee07ac0f981f5029201840a6808100521b8456280a88c9740fc255810102e9118e0818a250d9a421c3be8685121a118c3558c3f0d3a330c45a84cd0c962e8245ac4251a791aae1fe8103144a1b34843909106b21df410b86850d1222d43ad875703ea2c3c18c82ff0d5522d660c88b5174238f47518f4d057a408a45ac52b0c97147c5cc43fd820628941ac877d042e3f8c2d7436d929a34146438cee86b3040c51286cd210e1a2410b877d0042185430983590bb20db484883fd0c9602ac04d9045011a05d40a68ac486db)) (q (ReplayFast.packedGroup 6 0xa2468382b50fd220fc7b3901f0496359c62089291bc9092e384869509b210f45158f3911160e8443a824b1ad2314c7cc8539098a35aa1d6d19d0512341c43c82b506120c446ff8ddb1bd20eb46da8a6b13c2217a1d6c31110f2341c6ff82b5233a37a426c82890d2a0c246ed837b00123d9c6b787ed0fd2012c3d6888910be10f40cb83ad05ce426c6fa4a6b832e066c9198d6e92533e640598de08513341c17b8aaf062221e41848dcd12520a2477282b5233a373c7f98a6a955f0bdc8ce84311db124a643c82f70bde2abc4948f34955f341c43c82f708623742535c4d90e122abc5358d629693012c84d4b4189a2057c017866090f7307c7b340b3857e1894049900510f602ca13ec27d1edd250e15f89429647135c59187070b7a3cc471a82bf14652cb603c801c96571a548404b23806a00bc01e8d66962735241bb4aaf9ac60afc6e84aa98bba178c7a049438e1217744a14a8f899e330a535ca2b0b7629aa004c19b006a03bc34a837b00120462523c3cf130232fa520c77f123528ee044816f1f19289606e8652937b066c65f42b5856a21e614484ae856b0c3c15a88791cea46742128e7290f30c3c15a8b651b1210c48ce8e72856b0c441878e63137a1c2443c82b5144a13345154a2fa3264a7a515c5dd0d6a41e46ca4a25861e466470142b5a33a28ac4de82b506220c3c731830905ee28944dfcc53124a40d243cd19906220c3c73189bd0e120ad42ee82f70b761a54702864710f2207c4df8d951cca0a248d290651af610ac73349bf86220c3c73182f70d2a12c44df919f1cc928ae8cc8311061e398c4de8709056a177417b919d145616ec34a86471c0a399443c8039103e45e2515c30f233246741888e63137a1c2415a85dd14561ad4447888b103e21d432386251c1636547364a2b861e467472b89bf86220c3c4df4a259cca393c50ec7090bba189c99688730fae1fa434a8c82937f133473149bd86120c3c72a42b5861e0c2472a830f057e0ad480f8e02856b0c241878e55056a39324dccdd7056a36c24d7c903191e290491c85050ec1170e2ee80f3049d10362e184db081a003c0088d8c852f178414b45b9882e16e4543407d84ea463a002d18f000a01f2330c0ef0d2a1982457c5850afa46022ffc19701750b9e077869505cd120e0a78c5b0bfd0e5e29b85b481e71f1c43887c900761a4c079839683e307bc0f841f783ee120a223c1ed088d19162ef864484bf22bc12f475b8eb6410209ac1950269231e0ca88c692e3065450e48f58ef225c23acc77d135d17e618885f88a0b1d6428244198db6106236cc0d1258d18ce0d9819519d1168e10686d88323003c0c84025804a168a114c77711e907c60f181f0820f08a4083451b8c66146a4bcc3671fd925c63798970923703743474909842e489247bc94b054d238e410805d0f963a14771824f1c41230e15282a921ce252a306ce91127e3c1a257c4af2515142e28585090c1a108245fc0dd1f291da645f87730ed22efa45fcb710eca2dd245bc95300820dcc043486986be447a308d1190c2244c23edc323226646a23afc4571f0102fe02585ef21063a7c05f4757813a0084020909d0d9622c47d3475191ca021a399c04114591c5e344928a8dc317a492a8617169247d2365c9531a8e017c0308fa68d0f0734653468395ca11fc4b24657a33e3a7a1f4cfad0d9643721f3c1cd14650b561f3922d07d10a4e05d81a906060c5416a8f551f7e0c3c0df831b0d064bd409c919f05251556014859b0cae349c2aa4293a062293c2c88b5717022bf41cd829285ab065418781a9036604ac3438303062a008414082d48d0f238c07d4683827204ac06e86530947160c88e42d5824606cc0d481950092237c25188c705a9164651d8e7d1e590a4e7608ef51e023bf42698292894733d491b934511dd0ac60df8736816f02dc0cac2c70b220b1c8418cc309461a0c0ca8c7d19ba335c269893e832b02ac841829519860ac425191a1062a1d443ab8733079e0f4c66e8cbb19ae329465f84d30e160dec45b8b6112f22d8c0ca8b128d0709b40559083052a128c4a687570ea20f443328ff1061e1cbc66e8cbb19ae336465e832b0e0e1b8c5a0466584da1e144b38bda8b231d4472142b181ba128c1588cdd262e31f40558cd92106330c14a803f19761a5405a82c719ad0ac67db91a104da128c02488f70562420c6618c7d1d421e5c3e280b910ea027433b8cc90c8a3362251c3190cca2aa400d81f50ebe1d440f7875b144a128c285903b189a364c90785911f6519960fa875103d21d6c27284eb0a1616bc2d046499d2a38bc15e8f2a833f067c26a862d807a2c8a2c3c5f10c9231722bcc1771e76009a281c4cf098e397a279c4711bed120e04f8d0488cf008446288da88cb012c19342d388ca0b4c233444783d607bc7f7443d8bc61ad2208ca8f14dd09963a9874d15ee09921cbc69316590cee28f8b6a863f446458a422783ce07cc67740f983e604d476280412175037607c86310bd2195425786130d061a1c47b822718321a8c61f80dd063e3fdc640833a863f12bc07c86310bd2195447b8613063e0a1434193730d0e089c35183b7090503e625780f91f0e0c7c06e828d0d12243c2a340f981ba12bc1cb861311ee1a1c34185e9004203e438b8a2b0dc230fc60c833b867602a207cc0dd095e) (ReplayFast.packedGroup 6 0x3ee43ad8a8301a60e1c869935325ba4e44698889b23ca0c342a081b113d907fe0fe81ff12f50a763358a40853702344a580f6852b02341078ea885131204239898284fb17b46bf424b811a1dfc3358f9126ee033c68242238efa2422110c52d16d1087e2ee9194843b185441c800d0efa421c7cb840b1ada139c2d7930103ca121428589d91f6e185430980dd04da0872100c4e109ce0374980821f233a0374100421f9d36482c709902484033a04273930101ba384c27086130bda46748d28839001e1bec62982010b9e0a9c2349213176e4a4a100c4e72602037401085ed117a1a3c9148e9b01ba13842738f790c2609b42f6821d04460c5c8338200843b07ec49e8e8109620c3435e8da720aa058429d42018efe1d342738f7901ba0a2c1408305062e4ea40bb8343040240ba0fdc8a320ce0f9a0fac08d008e46248818917181617042fb844f19c22d1a0f7c08d1ee507a60cd8f750ee90786713819b1de907160999056834f44642384199811a3b120cac20f11cd063615f900480030dec2f0870d0c4e0ebc40288070fae1f1c14e8001047105ce1928009064105c6898890305a5046e3349131139104662b28ae481e7023447b40b580fe05c2058c07f01020632048ca7f153e2a4453983c1076a2a8c08d8a8a811b024465e8009016a33740588c57012232f404681f5079e07a40f783cd061a32fc63c91a517f205cc0af84130d8603cc1fc8f5f1f6503ce31a8c29016a3374058808d03d207bc63c8198816b31f40588c570bca024465e83d1079a134405a8db30f9203cc3d68cd3235632ec077918f1f3e056c5fc828d06ed02d604691a50f0902c68e7808c812302341a580b1016a469404840b5811a25341208118816302c405a8c56816302348d28bf9016233741a5894d07a20c0c5ee8cbb0dc6058c19589f0816b02c466e86e302160f441e681f5011a46940f4834b02e22fe40ae894d079e27c44fb832b197e0bf465d40b1869602344a683cf07a20f3405891a5060a2fe45ee8cbb02c60cac4f589e9062e27341cd8cbe816302341a5894d048202c405a8119a34a0a3a05ac34b011a07d40f491a502e22272058c34b011a253412084ed22060a3c048cbdd1139023604680b5198625341e781e903de0f441e98cbf194a478466490d723420a941518cd9185218842e7801f0bbe0afc1798cbb01220cac65e81a7057e0f3c1e6830f0cca31f469e8ea707562b0a048c2bf079e0f441e68ab915760e741cf8f4c811b02d40588091011a32fc62b8009197a07d40f48d0717f205c40ae89e507ae04644e9894d058a32fc1e782b30e7627d208cc3cf07a6272c1cd89e2811b024414880b503d207bc04690010389024614880b519860f340ca81190cca400463e8c290f2e02443e4879d21d2065c5234119816a0c0c0ca894d079e0f4465f8c2919760024159837b197a0cac55c40b1852202d431f8119032a26ec058831b060632fc66e8a1d197502c608c81950216199431f80b5052226ec6618c7d016230a208cc63f052202d40f481ef023202348cd81c58156069e0e28199946626f462b4119801202d462b8cbf197a046465d91ab052a0c146698c4119b9046665f894d079e0f441bd832b164102d605a8c57033202ac08c8cc3079e0f348d5830119a6355466e80f10bc63e9440e88710c5a46d4943411998ae330c08c8c7d0c6a2a3c58b41198232330a0ccccc3052a023408cc3170012291205ac1951852330c18a8c7d0bce199401c8635046a1b443e387fb05fe330c1858319023102c62f38039046a1f2440f8d950f8a21d43ce87c10fae02c405a83ea823314b4266852b06d9032e52a875e816b07f47dd829b18760fac99685690eca24ac3db916c811f1c5438f8af680f701e403d894e801302d40658199056a023c017828910f207848ce8f4502be134402e81191c7e00240d341e1881e032c6838879233a306a0d3d19d0196341c43c8df881970ad4144808f03321774065870916810466065828910f20dec80f8ed280130ad4065819b0332023c017828901de088443c80091656046476983290f56472413e8f471d760fd404980570f15067e1b889d2833302d4188919d1e1d032e05a919d06123bd205ac431011f0ad414480ef1a0e21e41848311069646741d6819f1bba2ffc5fe8aa91bae136405a8291011e359491981970c59023e26c803d07e21a540778a2b1b2a1e4c31687050e06206440e81fb03321fa44388e371ece461c0a090d90d9e200440187ff0fe607844378335011e188c10e40b59a0e4674184819f1bae0eb41888ddd056a00f41448695016a13641f8887915522ff45ff80ef04420d2c6d786271f4a1e4c3168819103a206c0fd87d70fd21efc43888751c6e3d9c35a918702820dfc1be87050496069c10f8fbb0536032c32c833084971b4c3da87b10fe621ac2fe8334833f0eb415a82891a0e0c24188819f1b96467434a8709049600f426c843d111e207c44b424b8e121a540778db113720dec1738ced10f637846b381971691067e1d6919d056a0a240778d0706120bdc188830f0496067c2ee870907423ce48cc8de7039a2c8a1d0c1972466356a0cfcdeb1bfa177c0cf424b875a467415a828901de341c188824b1bd6177c8cc8d710336133c316424b875a0a2415a86950bba1c24125888909a21ad2125c3ad233a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12c424883c6872318bc06e9242870b16542c9877109a64a8a1aac5990b2a164c578848516090c3e69688311b590aae2128d38851712dc69142398d220a620d5c037035508863e5885c835732b468d8d090356219a10dc0dd0ca602ec2c193311fbe4582101c60523f506ae7d58094832331147bd8644829320ac20b411d8b261cf42cc874716de2d9c0a489fb121a04720a4c7470e7a052408ec11d16e105262c98b6f0b2e2dac2ca8b6d0efa052208ec1d503be25ec8558a91023a27ec3048b7282930704110411d8b322d9c2ca8b6d0b2e2dac2c98b6f123a008c10b814f011a0dcc80c8d9d010201fc01488ff03260a6c4b14113a17611aa048c18907660722013c03b022608e2011c0230122009c004820f0b0604740d585810aee05b40a48373008a064418689171c3a2b7c7da8e808323417c00484ad1146086c7948ade82930474013816702da083c64b80f9227902462c184a70ca5011602081af061d009e10788ad0356080c08e8045010e1a8c01384150b02024405484888123008c225404583560474013820f040611dc0ba814d03d6003c04080411fae011404886cd0c3902462d384891f2242348918a82808b04740d5820308ee083c0ba8577008a02041f786a3029a1604198802322fe024454c8a931631024625c8e69098609bc2894027841e04740d5820308ee05d40a681eb0aee1604351833100462434013800f010201040228fd70722024462982ab0a0a108c2d3924b04e102462bb839122fe0fbc2c085830ca63a0453b8091097239a413784c2804f2434107811d0356080c23b8175029a15dc2c086a30662008c2c18197004e16cc85984230e9e161c629846b238647d452a8f29165e1e7a013c1ab04060474107847702ea05240108029121a05342bb86a30b06169c821828b07220644013857906aa44d43aa918d14410d5688582f28323070c1da8385032249c407f428b8356080c08e8087041e11dc0ba8149004200a42bb86a307220a2c2d390430aee16042c1820f00420c8c18e81c3076a188c0c8927107ad080e010800d002e052c0da8e2c835700840d58355001a005c1014355823a083c2d681ab06aa16bc3a780210d2a11dc0ba89ad029223ac8c6846c88ef0084094816505290d56107802103e6017c06890288357083c08e816d035607b402f88b7038d06ae08e938d0b3e06ac8ab8f6483eb0084040807f052906ae08e816725ee083c2d7874f0b5a4e34236835501021872011c11d041e440c02381ab0b0244ec7e780230b5a1d3c0b3835508ee01fc06a81f508d911de107811d220616040d580470046008445b890486ab008422f8065052906ae09691c4823b0474107812b258a40841aa411d823a04ac8ef820f0b5e1d3c2d690bb08da28b40268ebe823b16042bb81ab029e0474286939908ee4b120d5c12b0b02421c75f9021041e0d5208ec14f0042083c90f83f1023a04a40d5806911fe0f4428585cb26151ac62958b728d4704ac68c40238042083c2c08fcf025a3444011874b0e9e05dc0ba8041029605244ef88eb2162265c2d68a53144104ee09d891e8d2b053c107829519de3faa050c0a101cd19960a7850921c211b232dc14f042e115c22d810503f1196624286690efa246a239c65d08e642fa252c029094a39aa31ac72900361592241c6050dad11ee4ac8a5708f62982046c08d090518ae04688c28c4702344d7459f811a3da22cdc08d0d6d1556046855488cf02342334587811a1d5a2b2c08d0b0d150604686ca8a77023437040a1811a028228ac08d0a291316046894a81f3023407c43b1811a0ec221ec08d1589107e0468720881f02347b843f5811a107a1f9c08d208d0fc60468b4a87d7023486043e7811a402a06cc08d01b106d604681b481ff023407f43e5811a29b21f1c08d12810f5e04689c287a702347d343d1811a167a1aac08d06a90f3e0468bd4879b023438c43bb811a2ca21d7c08d249d03de04680f6875b023438d4187811a061a1d0c08d1f250e760468cf486ff023432d437d811a166a1bac08d11e50db6046862a868702346474335811a43b2198c08d18c10c960468c5a8643023460c4311811a3032187c08d18150c160468f7e85ef023460342e7811a2342169c08d17b10b1604686a2856b023446242b3811a2f4a151c08d114909c6046876083f302340fc4265a252126c9524225811a06a44d481b30b35086e9b08c4c840704ac71641b1808a1d420cfc20321a105061f98140832b02341078c5b032904f609e83f3248904f6519813d248905fe0958026828328cc09ecac115b5043649d933b1509033e0468043118a05a409e407586de0dc40048a7300ea033c52489d2819f0c345398075021a36941b280cf157a090c5598f910282067a086c08927220dd2067ca7300ea00246c78da504e217941b28abd0486091455980cf24a237041b883bb0616274c05d8a331af23584086821a82832b9c0ad808914e60d9403a8da5157a090c559911915ba2ba4358896480eb0d2c11282410c0e0a140bf8a7306ca457455e8f6f207a41ac006801700ea09e43e887f1028e2b841b889d302824be48ac407582fe0a144b28a7300ea067a0bfc28507c605fc1b2808d22ba41fc7b8417f83620c2c0bf41b1850a12ba0bfc08d1f160a14303800907ca0f8c740817f129632448918265067a) (ReplayFast.packedGroup 6 0x10c41108bec831b10e44188896816700dc0598c21006e06342188bec831b00dc66f84cd031a310c0d08c4b0bba0d0461786e30516206440e882310e210e4359823918790a2e01b8cdf007e13340d08897189508862128203a68230e20c6c03f006e0684625907119bd02ce01b80b3188600dc0c683151865063666f84c1092220fc44480370342312c2ee8fb08167137c18a8cdf006e06846258c330e1216542c9820317362e8c1968b9c806f00dc66f81a1087e02cc1e3828b0b9a1c1c1c28679031a1a0427182210a6a17ec993418d89ae024c1ea87070b2615c442c88770f7a16c4053863b10b6223c0ce80350bba2a1c2de85bb0b8e063464583f684431324110428b806e337c0d0843f051619e418783090a690c3e1458679099a00e42ee8a1b08050c2621884250ba62d941c7428b81660f1c20684db07aa0cd48cf8534816702cc33c84bd0b9a0a2c27486810b86467429a428b816619e425b8491108e1f2c8cf8faf0a6902ce01c9070806f337c1d98037007241c40598cd4849f16642ca8b8f084a115c69b40b3851600dc66f83b30bba0c3c059824f061231a401c85dd080620843e5830f086210946048d2f00862d948508c8d04da0af43cb43098b2a14fc10d8b9b08ae137c2128c66849f00e42ee8403103a216467d88210f9620643c38faf061102ce66f83b3051600dc01c85dd0806207442c8cfb10421f2c40c8787049e0c2466f83b3051600dc05985dd061e332c23087470b2a077c2c9853f04362e6c5d78581090a29745d8898920222b8a059c0390bba100c41087cb049e207442c8cfb10321e1c2ca859301660c2429f8b9b176a15fc5d74309992a0b3c2188c14859f2d9413f8d3908463282059c0390bba100c41087cb049e0c3c646881b10ea207443889430b6a343c371830919f100de01b8cc505160ecc66f919d07220a0c0598c4f18e2088667d8c4910b902ce66f83b3051602cc662919d006e0e441418221059e2fc469c91a508563052167c28b0766068466f85970b261c1c67d885d10b21f2c43b824f0f7a31ec629844111ea105a110cc8d1a8631a467d8221049d0a0e27191c4806f3314059828b0766337c01b8d410922211c42087cb10ae33ec6a191c7233a31a41278c8c806f3314059828b0766337c2cb859317e20b3c01b90870506121c2228ba7090e34fc843939911a6107c2028d9085072fc414191450e9a0702141c1a111ea0a2c1d98cdf0b32165c5c6919d0b2e12144c3874703aa077c39e8597175a2e645d487070ae642ac6a78c950c52375211bc577042629d46ba4037974a314c5f88477006e16545f89399141500de01b8cb505061ef46d18cfa806f46743498491108e1f2c284850703ca1d3436d85af238e129c6278c67006e08dc6ea842318be09b474e8c50894f124442387cb049e322421591a517e90a0e6098d4f1a6e471c2118c6d0a0e327c0af81610db630441418cfc859f467441688290f96209442c849119f60b3c6a7824f238e31b223bc5950b262f9c9cc9154889316642cb8b991716196c4c944419746126c5d64417882e2e7221dc5990b262f3424d8bc681670a2c66f83b30166331220bc5950b2e164c5d3849b175d02ce2cc8c45106e2094248883b0f9602cc7d7919d19260e4626d908681671664622883710b233ec412849110e217746a78335192a467c2718c710166345417e800919d633fc3719186866b1664220428b99be12c420b828b099a4cd48e28d24851712c41d98cdf0516133421d91c701fa112468d853f05320e4425492710d421a9419a90f50b4e4472224c5990c4a311441188730882321418a818d1a1111066228c49107510ee25884cd09a2421c631428b88761334145443b8962421a211c5990b2e25b220bc4c919bd024e04985990b2a4c1c21143b383420ecc694843b03420ecc6948441082e10ac69d44418342337c26884c918ea471c6ab441783420ecc6948bf1082e351221dcc170bda06841d991891a51105e04981a1076634a466f85990b2a17b421d8837104a21642488d53082a31d4211931f1aad105627193268767068466f85e3099a0c3c6a284251a764d042188c168723115c999844905310b3e6468c95081a324a10dc5990b2a165c5c68b8f09362e2a101c4cd19bd06ae65680951a35068622084150766086c66f84770bd206ac0d085e3099a0c3c6238689040610c46808bed1a0e3082101c5950b26206440e882310b2025420b856a834311dc2f485950b2630dc6318d25099234b441d88370f9621642b6856b03421c046848315190a1794344916b0c9e32b49a982af04da0b3a0d5ccdf04360ecc22084770722080c25384b9186e10ac60086891a0e3f0475581ab190912e621284a688ef147423b8678894f345c61c84778bc61334187444187220f5422082031a5d11061c883b3084a346a20ac3b30722086c20a8cde884716542c99308882b418420a4417984e1c048b544158a3a0f5433c85e309b20c3a1d9c3910436337c2ca85f3082a105c83083d50766173497290b5233a0f1c25880dd0a6a074c7e083f6882f418428e4415882a473460e44158be616642ca919d08161a046348c4f0d12475438b80930bca31bc310826d18aa11041578f0310750ed62ca859318124c6c60a43b38b2a164c6968837104a21641d9868109ae4c221d9d32709c6)) (q (ReplayFast.packedGroup 6 0x54c242811d030e282c5d28bb11f3a0cd41a78b30830f165c854854f03821d2c1278ba882a700dc06584eb0b32165c99b81c11719032e0658013006e10c40a983190aee0c4c183900f124a061a0a9c0a5215233c40a98187804200dc91e8b1d13020c644348bfe82a74ac485840cb8b2a0a2a052c67d0b2a02940c3824d0196115c0a9828b049a00dc1008319039508060528187049a19f4065845702a608040098037163a447c1898319201e24944c08d0d084e2ffa0a9c59722e24d345cc40cb849a061c0a98201021619f401b831306320c6c132832d03962494187820506aa032c6ce4355963a0d62102c153049a00dc18c831b04ca072c102430f806e1ab43a1859903b6075439e85971786299c5e7830f16a109962cc859518a637ec5784205814a054c1268265006e0c4c18c900f030e08042cc832d124a0d547d68205142a2ddc4fe8b37069e33ca102c201006e0c644928153049a0cb405282650626403c08586ad0e8616640ed81d50e7a0dac1028a4d16f62d140d2436b806e1ab43a1859903b6075439e89b31432104c0d24205806e093418c8153065a16645cb80370d5a1d0c2cc81db040a295a1aac0370d5a1d0c2cc81db0b2e2f0c5338b79142e08145e742658b32165c8b88b8c849b16642c98b910cfa115c0c38037049a364c221911d0b2624bc992803721ea17ac474424d8cfa115c0529325030e16542c985070a124e643a981eb0aa6289c5eb4187814a19f401b85950b2613940c3824d04ca0d5422b85070a121d4c0f58553175d0d5633e80a5006e13940c3824d04ca074a19ac4610e8e075424a42658b32165419a8457171e07060e0874d04c90cd62838bbb0a11093623087470b2e4c946788ba9174a2dac8b2824f0e9635d4126424f99e2165c5b584610e8e4264126c9271302114a0c3c5970b26061c1268ba6830f19f42cc8595030e12143be81c1171d061e010803709ca19f42cc85950b262e445d7845708861b1420f415382a603740c3424d8cfa16642cb84851719061e01b862f24ba1b0c01b4153806e19f431781870be2054c34e84ab1b260c642a4801b077622f490d4153806e19f43178153030f17c438e868b0c99054e33e8037014a061c22c8153264a18bc2f8824d0e521c4c00d83ba849b19f4317824c830f18bc2f8859d0ca9054e33e8037090a242a052c67d006e13ac12880a508b2054c009867d0b4e00dc22484b5049e15d41eb4153a64a19f40528457006e094427593992239029601b84eb04a2029411b8f890b32054c9cc869923d60c6418d8dfb15da2bd429789d4814b074c33e80a50a8a16a42d3837d030d0c3e1d281a4846f16642cb8b8c84030c1c01b41d38b32164c5c8409580ca447a02ccc9501263232009c037198a016404a85f70b32165c203919d1ada3854273800d001e004c0e9863b25de3a0410083550886330457781eb0a15074e01b8cc50bee016404a8407233a35b42738e15001e004c2c9844f089a45943ac81d31d022b920e9c36b0c0e1af482a4013998a3854009800f006e17dc20384e71ada467402c80951ef2165c2c9861722ae1814303844f083e49448b292bd06d62bfc3e182371cf20f0c34340959c2a03740098565234d01666628c2b03a6332c01b8f7918b200dc2cc830f2656016425884e10126353c2498841106a311404a8d57196e1a244a2430f806e470401b84b109ce024c2e641d3806e33142fb8f7918564cac8ce84071ada12c418781d3012631620e9c59518d2343c64681d31a810c3e2ca8c9518e234540e98d4e84cb1d2c13243098bd61a34169861a856b0a1c04442ab8a562eca145cb9b0a5a282a137c5770316084c0e342399ef2345a0d0c31b006d02ce34b80f5093101668e08037806e30ac8418cdf016601640d0931c84070124516405980b20686218820280b302cc01b81a119be16542c98c371a523494383805910aa08e202cc037186e337c0d08d290166349438385950b26016411cc5ff0add016666f81a11a5202cc69293051a3600dc61b820310ba216c3e5888f00b20a4c7a181bd0611016666f87870cfa068469480b31a4a4c1468d8707040616642ca859318c6016468b845709ee2f1c5e288f5179501662cc859700b216e2101c0b3006e068466f8203186e34a46928c0104724c143998d1a8473080c059828a8407337c26682028443018402f86328407080c01080b3034208846ab8c15047231c41498c95007e06346a1809d1e8606a40d98123056908e60d080b31aae19f401e818d1a8602748ed82aa8443080c0d08cdf047200f41108c170082109469d8b6521423264136893e8473080c0d0823918ea305c1498c991f8a0d046518d0304de24fa11cccdf0cfa33ec1108855007e208c21c842504722fcc1498bf4847308e46469341191108e61498b6518cd080e66f80b30cfa00dc0d08c4b188e2fb42698cfb0472215401f87871046308421c8c3d04fe308c211820286133f2c642428ba63a337a110c5e3044108e666f85e3006e06846258c470443366467d41ab813a026c0d540b3998a02cc2188bfa8167337c059867d0082150411084cd084a08e469786af029e0f9a11cc0b7034208e463a8c67031a2d9401f8c4e8473068401e818d19b508862a0909d0b0e008c22d8486816719f401b81a119be312c61b80b3183a00f426c818d187a) (ReplayFast.packedGroup 6 0x228c6f890330129012e1e085830e02065c0338069009a0124025817301264a2c97a82cb035e06e44578f29081e18649a98fc9136a446424581370129024e033806900220f04024817320da10f48d7406980ce0f04034809302e602640dc80b301ba1ddc1e0878f1d5a28d416282a30c563f22059c3c1012605cc04c858500d200241a58067077e160c04e855902e63e6c8cd8fc91be217541ca8ad081330f04049817300d2002403392f5013202767cd89111f9102663bb8d13140102567488e5b0e723c8a049c0690272024c4b3906107f24a0a034c0690256118a034c067078205cc1938ff125ea1e3c80f81b9077201a407f859b0eee1862034c3c1064e3fc497a81f307cd019e1e08021012a07b40f381f3013201a403383e70391019e04b83c1037e26a45be806711b901a604c8095012e079c0f683c1004201a40df812305f2237c5be88ff01b101a61b480090132025404b81e703da0f04010858302e60bb40e4833905d615f42c2802900d246e204cc09503ce07b41e083bf0b060104024804b1a6a05cc0e48327115e161459a40958782025404c804908c90266010890f012a118c0a68294812b0da42c1870e812706f4158406d920e0764588405987a6450a01bc5eb06421762012d0951da1004e009805917f5004e03680130082009401b84cf16ca4284136893f18fd01b60498cc680b310c401bc059198900960098037004a01b48b98c6280db004c05e8025012a004c0368021013202740d4837d11910276012806d0026430c04cc013006e025c04e8099060a0c1c8f380b31ebe06ac691815319c902ce2a88ba480db004c01b85950166027404c809b019606f40df806d0aa20a4c7bc8c85195a34241568ae28197004c04d809d009200dc91e80f709da0c1c18d83191a46346c6568ce5190a1fac68440b3806e032c7bc80370026012407b8d23060e0c4c67280b319ed03de272925a81670254009804901ea1a5c05988470fde0b9419591bd1b8a3272065c095002606f400d8224812b024c11c803680db00dc34e84e50956024c00983250a0208e2012c093002600dc036869d18b2012427284ab004a025407b83250196053c2808d0d037a496a07bc013009200dc27280950d3a12ac01080fd00520c4c07b8feb08ce019408240f78042012404a920f24b616bc112874d22b1032e009803709ca1a7425582930126166404e809b060e0c942808c8919ce32bc3c88d2e812b085c109925a804b004c04a8025017b079409a4095802600dc01080fd1b260124049809711fe00a421d8069098e4c4469c40258026012405e8013006e139434e84ab05260124049859303f2145418281570a02009490788c7191234e40de8caf098e34341568af880db01b463684b5012a1a040498c670c0a2d949a08c4f18d200fc0c691fb18e90256036843117e501b62188095019600fc049801301ee174c602860500da0d64604818d182e047606e92ce80db005c036411980420d7a036c021218601b400c8049035206cc1e840f7802602de4b880b72256088488f40cb802612d42638c111a9e25c49884095806e025418d8534812b068404a843117e9025604981a11912004c02480950682019453e8971004205a422f80f6812b024c0d080951911029631a86528127024c0098fc5084a004c02c8c9d0846209c41a81ab152d024e02c84250856300202cc0370bee3e5c009c67d03260164052867d0026024c212843118ce4d045f94093819619f404984850231024e04980a5002610042cc8b8b043613c208cc0cb0126016433e848908ae04748b88119132504760658cf1023a02942cb8ba5175209bc0c38a5a823333c408e84610b2a077c39e91711b0607045058b3113120d3c86f4093814a024c0094059814a004c0d280590127133c2638c7080b330ac0d281191a5a208c40c88330f1202940098d01084a10c402c8c4f18ce2d945f940598126016416783b4823306940528013185616542c98d4318d204640ce856d10b220746808425086232346978b650769069633e81938196064c2ba857306fe00da0c9c0cb0cfa004c23087470b3216540ea81df0e7a2e3c2428bb1131210c48424119814a004c2678c688197164c06581191855061e61584610e8e066c22940cb814a11842ca81d503be1cf42c980cb039a0e645d7818b240e071c506898b042204741ef88130f4a067a065c1d30cfa4cc40c5857b264a032c663845f07424472065c4250025029605280cb0b262e742c99288814b061c06580a5006e165c2c984eb09ca153c2a8875303d644a45d341878b2a164c0658bae82a73df405940cb8b3216540a98b8f006e0294065818702a6008401182170b32064c34e84ab01fa053c68e8a5524ce0c6c18c8aad1f02041406784c51bf62b720c9c037014a032c0c38153042e042c0c98575046e1f8c0a793990d8e17145564193a18e008c63b854f061e1d4c812418789d613949ce890882a7029433e8037090a054c0c984eb09ca061a0c9c153019602940118217006e34740d2845d039603f40a7841900420c4c097866507a2106c0c941cb80424e64812841b0ea604bc2ab41a5821600dc356874303b6075439e859723ce2e644938bad218e23b40d241538196085c01b8d93174a40943a685af09d616541558b9a8197029433e80370b2a032c27584e519e2))) (q (q (ReplayFast.packedGroup 6 0x139c003c00708563a3478b8f1502fe3962034c61501ba008403480230d9a1df410b8685152a02a40a783e3161e173c06590f527321d4c26f930b01fa0a642a1863d098a033c75f40cb8196184c70d8373023d02a603486cd08de008c48686a70c2602a420e8223114e02dc5d58b73131e298c5ca8bb3178203241e240b79d7e147c038898716d62e3452d8bad041240248518d9e80d301a404bc91302a101a674f80690d4e02dc0948097051a0a1c86e933c816f48a474f80690d4e48ac0818129051a0a1c86e8b2f0a5614945dc407f817a202a034c18701aa01fc007801719560344387814f0266008438780690c2a102c06580dd016e0dcc08f816905363a04917407f81aa0374010870f00fe4094709848708360d7a03fc6130c2a0354387812109fe102c065802100fe32ac0738669051e05ac941868d08be07c4182412189fe053c01089db0936137c090812d06ea106c2ae8487176e3c7a06ac0d5029e1c3a06ac0d501ba064c286407fa23a01fc1c040d5831a0084334846d03e6034406a870f0a12039c1b98724831b080c06580dd031a287c95e8c3511e1064e2438e12831b18543098021031a415431d8be5093a107a0c6c0dd1d0248bc0998e9a830f168405440b7a37a3a0c05b417f9c52170c78940b78c2a3e5c06580b7023d05560af884282a7000405d414580624a0209bc0271c81025e8d282871f6e037413680971d0224f459388a1099e24fc7088e8f1d2e365440c8823188a114453e84251d1902e680a8d94812f46947db861501ba184c01080410e6602ec4878d131f3602e447089532336025c7f183a10dee265c0544129a34a0a347db80dd04da04a47388f3b1b4d04a682588f8822b3edc06e826d1d2204547ac8129008604dc76d8f531f3639ea09bc26d1f6e04540948f0701ba18542589371096a3c748d8831910c504a67838e911c9224fa08ac0dd1e423edc74886150c2609b401086772106102c8438e2b1cb612c49108dd50b76188431286270f82176478c8ec7107e314c29c84a1092e3c7207fc4cd1c61032e06582810c2a0a1c06e80ff08163aba07fc0ff022a185496c828701523674917411593ae03fe30a92d9050e037409980fe820b185420540ff9d3627641f78759081629e46018eea81f3085c6a540cb8176185496c861301f206fc9c680ca81f306a40d98049004203e407f937502b20f4207fced100d6474a07cc1b303520e740108d8301f219ac18840f98092360c1358d771e9e00a207bcda711f103c6287810281b32e0c2988b848197040c0968a2280cf008445e404d85860cbc339404ba22a4bea000c04b0b061b0c000911c804f391473082bb1ca9000606c804b0d760f04065820f0256000418e8027009a019c2bc8fc8809b04ac10783c121e20ffc7d48931209e0c942cd8041119e018c1a34027878204ac000820f01b2012c39383ff209e01040cc4001809600842b2804b05f605141b488fd0256083c0ad80d90d860f04065804d032e009c38f83ff1f52061419284ad000232e46c285c92092487a013c04b05f6051447e812b041e056c06c86c30782032c0cb80f70d5643c47d483cf085e00068cd80f9004e3a4c77d8f271dbe00047644027a33603fc0138e451d1239fc0788e8481ff398477f8ee31d9a03c625f837b158d009e2f080271ca239540008e4c804f03c401340f99d2a3c947958ecb1dfa0a5c77040f781b20da4026820f0b06032c1e0804b0d860bec0a281af0e2a0b9c07c8305145246448cd851081b3012c36183c10196160c06c820f02563f5c83d88ab245d036602583c1009a022406c8727039a0c4c07d40d980960f0406588a30b063daa065c04d0bf2012a026c04b0d860132009c0131f0502f600987948167004c436409d802621aa04cce81037a466a026c583009a4472049c09322363a2a049c03f0076395a026c3c111ae04ac026804b0e56083c0dd8cd1013901361638373009a341c0bb404d858e083c1b9806700961c7c38a82d30bd606bc6898021009a1a7c7e482f30bb23e6c150804107d50136025872b0639012e049804b02561614251404b8166013402583c1013208f490e83bf0166024c2c2804d0132467c1e08173115e3ca42ac8583017a032c049874d0096013404c823b0b0a0f042be80210b06055446c8f49029a0652065ca69165e441205ec0bd0096013404c823d078202cc04985850afa160c06587310de2097c7a440cba3e60fa408140bd877e02cc0498585009a02648cf83c102e622bc7948583206611f45978eee8167012c02680990126161432b409987820c9a049c09525e901361e0804d001202cc4518093039a16140258583013102ce0268093039a037429d409d83ea0fc2026c0b301260f040b9804b06ce032c02680bd013a4e92065c5830096348402583730126160c40a40bd809a3e6c2ea8fc8816703743bb804b0042095408a884481330dcc294409581ba3c6a030c061223d024e025858306e6441a034c1290529019e957814d00820f9a025c06700960f040bf846300cf12bc03383c100960024451812b0272160c294406780120d2c02583c1077e160c0e681730ab21614457806700d2228c431908708de3ca4568406981ba019e1e081730096073445780090b061c040cb806720c211f404a4067878205cc02581cd115e00242c18701032e) (ReplayFast.packedGroup 6 0x102482541a1802a42da0cec4cd1de5066601f8d72832b00f401d9016831b15cc0e0407b80f6257c4e0405b8b921704054402b829e4392007c2d30151001e007800702ad003e0c680078bda420c41c800f000e025405485c925b2381c8ce82a71d024b2c9694007812a46742f6840b2106001c995830d03f5001e02885ed01521a34169883905ea01a430292d9012a00ac007919d2312102c84191231d02001c4ae8d8f1b9235e46b08dcb1b4a36fc6db8da92202016a003c5ed080e4674205800683271814054418da33a17b48c492ac830f1344822870b12ad060e4d481c682e312044b240cb8e7e2b4a054c61b00d2185a003c069234a420c70090650bda186c30190f50c0235fc6c392ef272212c40ad80510042001c05484db01f6037458986cd01960bd4279901d127a38c455582a513fe0de402e40a9800e01a42f6861b0c064bbc832805125ee1b5c97b90830c0618042f680a9079a1952054ce7b1d0205c45db40078bda01a430d86031afe4bbc832805121061a2434682d3000e2a5436b87491d01001e034868920ca469426d80071c29014684185ed00a2060c03480dd0c36404c83288a30c0643d4054920a830701442f6861d0c2e4b2c3038183234a3fa20c1cfd522060a3a028c5ed00a2037476b4051a10617b4028867700d246948098d7f114625746e58dc91b1e36ec6b08faf0f8a21d432186250c4e37044508da880a3187484180690bda185c70a805311460144301860503f6421c26d8507258105fe06e919a82df10445448a6e82d70924147414d9e1a395c76c8e8b1862389a09fc0690112053409f86cd012d04fe00a89ef00d24d84977866b11ca214448b868d029a00540048089272205bc8d2816d01ba00848ae91e905b63fec09f92e304e207dc89e927911460dfc2588afb06922b4a0a6c01500d20024044939102b605bc33588e5234a05b4873834b01ba008481d814d0d1a245c42892ef0c3600dc2ed8e1d02d643d46c1826927321d4c8378fb5223204fc2478183090e3e240bd8adf0d521e6a0bdc379012649d4593893d1c62238c201416b8d1a01a4044816f0cd6239465593410b7e287c06b8263071a18aa0a6c01500d2022433590e701ba384c0bd401580d205343a6868d02d603ec00a814f02f714348628a7c802b19ac03480fb11ca04540b5814d0eee1dfc3a680dd00424a6c3038f5d222e005492c817b11462fdc8cd417b829a1df490541759d322c5c787416b80d2118a0a6c66b00d205340d885ef233a40fa0a6c0690cd6053409680430ea105360a6832300d219ac2f5816b011235fc87782da82d717ac0ab8069207d055e8d2812c829b01a40a680fb00d24aac044414d8cd601a4096891701121d440a692ef008605d40f3888d211a0cfc138838b055105461d593b88287054c32940918422024209fcffb0d123ed497786f5076e04fc8d7403984fa00e458980fa827f00dc18486070dea4b8a01cc8e51bdd00ce01c8033007e3572096c06901f504a60c581f881bf031c12181470fee1fd43d287d50fce037c13b82af059104860908a5b0a3e298a090c12d1362298c0948121149504b629b8a6282530dc41f7812882430484094c53114bd04864ac8129121a295c096812100f201a4518412d86960d447f68a3c825304a468c852b02662962094ca61042e1dbc4ac814f06961d74407881310222254404888102521174240867f1a9a1d143a0867b0dca28e429580d714b20c144538d1f02fa299452e87070a7a123c1b9860f05b504a64ac8a6106961d74408888114ae11ec8494121819211d49d78a62822b341c07d40e78042053c7f5902502ea019448b80e68227164457e4105890e022448b8023225503468418ebe816f140c2658e5680b301a405b89c701120374977936101a204fc02c925706ee04143bf80dd1446008474d8ebf0bda22f41dd88e92106092c55a41059d364a142158dec80b302244e380d1027e0374511860520ca186c0bd85eb085a08fc02c91ef06ee479405d8eaf1d35016688e8a2305f20bd427b84f525aa140402c845f07a602ea068d11d1afe17b42f580dd011204140898f6f0b7e3a6c757806b252e034407d41139afe17b40448ebe820b288c5bf8ce324ae40f2068c30d06163cfa05bc0690012118a03bc05f08d901a67db80690e1e034403480cf00ee045406a407781ba01a405b877d019e3f3c3ac80d10c2a184c010826d051a3afc20e8143117a47fc347846f00ed02de0828069019e044c05b828d01ba01a4387877d1f9e3edc06886150c2609b4237836f00ef1c3c3ac80210cee03540a185d90c42048429b898f00ee363c34d8dc88243253c5088a0513f626c43b780c9120e274a06ac1210a6e182a05bc0dd00d21c3c3ac877d1f9e3edc06886150c2609b40e7811308de045420e80d5043a1b0c05b8bab0a42284206ac6850e1e1df4010867706460b142ec862101aa1b7417583f3234a0d4c090ca110a3e282208ac1cf01ba1d647db80690c2a184c010867704da050c2ec862101aa25e436e411381ba01a438787590efa18540108115123622f40a192b308ea45da06ace231de2488474340d180d2033c034870f0efa085438740cf86ae264a02cc421249a055c02c40cb8f1a044a034c069234a1854034840b245502a6366877d234a420c8e7919d152a101c41c83f509b6)) (q (ReplayFast.packedGroup 6 0x2bcc55b87fd1fba0b72094c7670a622b644b58b0d15963f6c8b1855b018204a458340459262011489e41a3841a082c4bf41a188fa00120c3c0230175052e6c78dc9135637020a2c7370b222baa08dcae712ca2acc3b68ae8820301a408d40b5829602d2077c10101dd00fe01f8144822b002408a417583c6111a092c5eb076103be28090632585038e3a5891a81ab1ddc751868f0d7249f204ec12101de3d5c5d1409181aa284c04e8a0f01c605d404889fb018a28340c387dd1022220404e867b141d038e32089d28123274c0628a0d01aa284c04e8a0f129e038c0908641012227d41d186eb10c2156448a818b221e248450340918342279c4e980c5141a0354509809d141e253c07181211196068c14f81ad0ab2158c0488cb1140e243c09241ad93a6031450680d514260274507894f0c82401a0d1c9d3018a283406a8a13013a283c4a780e3024219048a78915200d06864e980c5141a0354509809d141e253c0718121261e190432f85d710fe169414889f5229e2452062c0cf01aa284c04e8a0f02ea253c0d089fb0276274a039c073018a458a0d0c78103423f3c09041a1929e027450780d51426274c0cb8641015e44820c3c0d514260ea44e94175813a283c240894e81ab274c06a89fb013a283c3878583024236ac40987b9074e07fc0ba81870ee6366c964846f129e02bc48381d90346042c0b28b4c82eb447450381870b0604840d0855f141623d431f809d141e274c06a89fb02420e9c2398a051b562044440880d0fbe1dcc4a7848102ea45f4148908b13cd06864e980d513f602745078583024236ac40983a7129e12040578fe4830f1b0c06740d5877a0274806930f017b1234002409d830e253c0d0807b0a66283496e82190b6633c44f3917b08de033c2ac85810afe15cc50880d50796031c50281211426282c33192df0ec61ba40c080e50f42212404e80bd222641a20d0c18723fe01620c3c187141a14c4508418793f601a449d894f0412284460788130f4a27043cc8659140905d61d380af058105960038004826f15349904117a0ce073409041078d8604e41e0817281df15a42b08b9a81db2dc4240897a81d736f43688d8e81d3068408f40338ea60bfc1a2402d806600b45aa8d9680c3059403040e781ba194206dc289172611d44c640a188de11f49cb8bb6810b005c00681b7035a0aca041c001024101fe3b7876b15ad01f60ba813715f61c2474b914d1e1901de00488a280cb17ac054403d80ca01da00cc14f01ce1432002c019234a370c0028f230bee10ac0dc40198106396c941801902b60584044828d1ddd00d60c9844a80333c1c01a8e910bce4a0c0418e49000a3c8c72d8019051a0bec1868edd1df203bc632844b184a38aa00cc0351d22001479185eb2506020c72d8f07007a392477780190f56045c5f7800301d203bc78e8edd06023be4822819b1e3e38ac9b48041020e1cd200cc7c70f9a09b400c907c806b341c9414005800a4a0c03e826d000a3c1c01a8e910106396c2258605184a453482d8e7a80fb00140418e5b006a13443064005a34a020c72d80851dde058437180351d22179401d84d1199a370c37c80051f8e01f41b187c90f8e03b4075820921061eb44388e2b000616d406d807f1b3d02160418e5b006a3a44042826d1b661f243d691a51b8602847cf8ef901de06ba042c0851dba0bd477c80a1234a370a050c0831cb600d474884d102be420c0f48e2a810b00d474880831cb603bc04287ab0f8e36cc44191a5210617b411f8e7b01ba3762042c0831cb600d474884d11f3e27cc4998dc2806b476401a827f1d6900d60418e5b010a00f401a8f07234638aa042c0831cb6002477781610dc61ea476e82fd1df2061c78f80851b8606ec5f78f1d14f602820ddc0831cb6002477786e3010a370c26887ad111e16d43848f21254e02865b2844a810b01c48ec40838382020c5b291a52481020e0428f1d010612d425981c71e0d020e0428f1d1d2206ec77780831e461a4c2f286e301421acc6e18891008646943e58f070f9a112c13690a0810717ac0418f07084a06e2041c0831e3e13ac2f59326838f471c78f41bb8682370c0418f1f0862471c7834083a39e06ec04141b983263c42041d1cf1e0e021478e8e91097606e473d90fb01062f2477c41b981ba071c2f591cf1e0e3a440dc893e838f3a448e78f07010a3c747918693038e3bbc3718938838f0d040e0d1cf1eb102862f286e323163f1a042ce9101423c7c0428f2103823bbc0e38f2309921b8c38385b5111e207c0e482831e0d072601f8896838f028478f84e50bd6072426381c6839317ac2728e91010a0c6477c90fb162e071e9938f0683830a0c0ddc341250502162f48085068210547ac4085850617a404241b984da376483e41b181ba0292050c1b10bd21f640dc808580424a0c225804300ca29f4042916921c202847c241b98fb206e20d8c1b1238e06e678383410862370a0d8c4df0362471478341b183623c8c74880fd099a24fc58b826d0df241f473d80830112010c30388c1167506c607e869d04a217ac7bc92830896010c53e802111a906be17a8edc835717bc0c9408f811e29520d2c5a312fa294200cc0631bb204fc85b4011802217ac30380a8802300644c8911722ba09b40088e5301d23a1c77985e506a6463a008c4b10022) (ReplayFast.packedGroup 6 0x2acc4b28a7300f207f406380e50f462044580900d0afe2b3c1ee8aea80a300dc05d8069001203740658039000e019c0a2868d08de002c1a58677205a1214028802d00ae08a40a5807d94e601e44b24057a01a2acc4b28a7315d62b3c0668b2c80a301a403389671c3a2b7a01cc0370176002406e80cb00d200e48438067028a3a8c2c792830efa28ea01cc03901ba008406a84b1006e02ec00480cb00d2019c575928312ce01f201cc0370176002406e91cf03f6139c0284037806e002406e80cb1d361b244eb4037801203740658037029e008c905403786d2212c1078037064a2a5c01bc069234a04ac107800900ce4d847f0400b80d2002433590e701ba04fc065800b006e1a3405f803921d63ef47c8827d00ce015c425837680af3ef419e8271014607e41079295036a051201cc0370d1a04fc335806900724ddc13e83651ede3afa01cc00b027e03741618009018636ec77f8e891c4a00e419480d116123ac46ea80570f9e094a068c13f00d209f4922403980d204fc3358038818704fc3358069018600e65898f6f00723afa061c0bf006e1a3433580c301a20ce4138863907164b8a068c0c31f2207b400580dd0cd6439c03490e322be1d4c698839300ce46bc0a040c38cd604c405f80370d1a002c00480dd019604fc034827d067a0cdc033827101463afc6558145090a162c4c040bf827e19ac03482d705b2422c13e80d31d4900de00480dd019600140e88e130dce11c40349131211644642348ff5137d002e01b80bf0016422a05fcf610cd6439c09a80bf0d1a002406e80cb027e19ac87380690176243c000921f128e32ac94a850d0bd60ebc3648df2817f19ac16b800b80b6002a01bc00901ba032c0028e1303a21b9c0d3800901ba074470986e7000a032c0618037017d030e00480dd03a2384c37380050196002c05fd08b08e1002e034800b22323e4497080d310a2034201bc09b05a202fc31886390c76032c0618469000a384c3738470801701ac04d82d10c0e01a40108cb901b2002c05d8f63006e05ca06cc00d04c2450c7bb90eb06ed032e451919b00b626d433590e71972026c034813f017604d48758189243e0ddc91192b724f217ac96c40c380d21a34138890f1f71019e2f581b100ce1ddc0618715001d030e004830d062607ea033c2fb0bd606c41868313001207ec75c80670d1a1a141eb84b101863a2c72b8e2703c23ccc6548f0c818706c44518b171c8a3a2474b8e931d0a38442ef80f5033618b2033c5eb0626002418681fb1d72228c03386bd15be3974986406783a2384c2f58009061a228c03382710efa120c03240a38c72028a055c11b012102663ed8ed080e7180c08e4045a0361c9407c403b9c0638cc26c8e26806b146c29b80ca805700ac1428049145a0a4c01581bd037e06cc00080690ca6420c18982f90272048c01a85af0e9e3d8c47791912336293c0894035837a006c0df81a9036604ac024852910fa026404d8554805706fc0158cf11e6d00ae01a81b3035204ac0de801b037e01241bb8e3b05f204e44d4802b073a2d0c81c874d0956426459a4035837a026c149803502fe4a2c8cd4035836600d409581bd037e18749c6868d07da0ddc0158df2806b04e40958d59223900ae0de801b0366360c0ac8325044900761b9836900120dc41a5812b041e00d40a681af00e2059c022891701b20074292853106e24e140958369041e0dcc7e8804520be0d2c45485590076266487982f3020e269c2ad89a1031600aa01dc37306963f6440987a51152156448b820f02560114038929918d6038405581cd061a040c58c812908023fe200ec12b041e01c4022891701b23f44011801d1542268c5c38b5f04120e6c1ec88130f4a1e6440b8bd122322c7a00ec01d00462dba00ec52b0256083c0388045122e03647e88023032e1dbc00e8aa7132a24d449b8b3916a64ebc039839b25a2037c0ec81dd0186203c1e083330fa63954170827b007616da00ec76f041e04ac022905f00e2008c87982f3020e051c0b78ab112c2432c54683db003a4f0440581d9018e2a943fe838315020a4416e4147820e1dbc48b804500e2008406f88b912de25cc4bb89a50d9e0f6c375880f1016075c3e988950ffa0b84171827b04f21b94117822d0d5a05cc0f78247070642f40be899f056615ec0c140df84124ebc60780c103b2203c409880b03f21f4c3d287fd031609ec07082af05722d3c1c190bd0dd62fa206cc023041e2aac06c81ad01be147c0db8b8316b2203c409880b275e0e6c3e987a50ffa030413d80e103f20abc0c590bd17bd037e0118be3170e2cfc5af820901be0e6c58f83d9101e204c3f987a5028e03941208103818219ba06cc1030a3214c406c8b3d16b6068c4ce8fd907364a6440980c103b2077443281f90666062c16f8be1020e1b520d7c12b0046083c0d741b78a3e2e0c1048c0e829b04ac011820f029a06be8b38096835b268c28f899a829b0d2c1b8837300120da401a812b0046083c022814d176d04a60b3834302510536216846f06e60da452192fb025300248d292cb01ba47c201ac12b0046083c0ad922f241612c487992051fa2417c02282f3020e04a42378df108e210b43bd88511bde05342f480348253008c917920b240a01c40a7820f025225a45858ad51592007444f839f0dd6076406480c71016)))) (q (q (q (ReplayFast.packedGroup 6 0x3674885853b231a192c046858d0db211143aa8144811b18740118133001a36748c68217025e04dc022901b011a19d4813831507d5023688591e91442027c1d68a9a80af0c6c00c8133241204940228217023e023c034814c803305b40ba401396e60cec00c80130dbe4e1c4bd8b73209a360c0568fc300ae090453c8b15121a031c1668b708033413400986df270e085c00c405780d203b2009c08d002601a45b840138cee03b433b8057002605ec9c388a71b41004e9c38b7300262db40c680b280272c9436786770ed22dd402b8b150cbe0f24374801280af02349c3897b00d22dc4058877916ea2dcc29b8057024205ec0c6814916d902ce29580668163053c046806916e225ec07680b316e61dac0648b6701ae02c20a7c08d00d2053c29184890009053e059843701ae11a423780b116e505263888ace81634e1c04685370122085c1828149016248620a4d387042e0c140be8121011a25ec4c083731a323674567810b00e2326a059d3871f9e015c2968066811b41349c3817b029e07149c3817b042e2c941a58081001204cc7e8808d069a4b2a046ca91270e02345b98dc700e2229c5ba87630d9e008c09081ff031a19c410b8b6d09f225ec0a486cd1f1a03b43a680b3204905265489387011a2dcc6e38071114e2dd43b186cf004604840ff818d0ce2085c5b684f912f611bc05988b322f62dc495f831e81671ba40c084b10792123c26e84db24e63a84426884f10a6202441787d30f461eec059827b04f2402496b85fd162e38241228149086905ee358806682eb03340304171805605da0a0c2a3028100360068017163a085c09b416fa26e280c26c8ece80ff19dc03f413b825604ea046c023011905ae06e8c6e82b303742fa415791763aca05ec97d0b4602f40d2414da09238f2078c12115d202bc4c740eb81ba02fa069d08901d502f6104895a807f066401f80d2805702ec01590830036070c94f80bc80430084078414b80421292058c0210161051e01083fc828b00842ab414380423b9a093c021024d050601086be827f008471d413b804238b209cc02111d504de01088da826b00844584029804200a2098cee91d1609d46de412982ae0182092c5eb2559020e0888082824703740a1410781ca0334083820f157d04767718e21056e3af2089c31912790396083815b01ba01a468391a5122e044c02d80e500c6181c6bf808700ca176c021811b9d022c9c49e8e31055213640bd40e58226016c03489171a0e033406e810501ca3a02089c0691231041e034808881bf13c406f4105976e121c00240cd819a01a43668088819b01a448b8485020a11bc1f780dd00e2016c6838015054e3a0456e8acf12ca2ba40668a7282074ecc574401986d20062078c0f12239038e3aa80e2820338646f584d11b0103f62ac8bc1110e224a07cc0091d5d03d61209119163503ce5c4813681cb4464153407f8ee601fc56c40a98bda02a2070c0812039037e1fd806681b3016c152403782be394a01ad28d044e11aa00dc0d92596006c00485eb01521814695830d010200d4361916f13ad00d6186800b0c3a0dbc00d85eb015200dc3028d2b006a3bda00dc30d0036038400380de81c317ac054860100b604942738a5481bf037c2f580a90c0a3a6c6be89d881bf00dc18680090102022e451808b23350366186800a81ab4a3c7224037861a00dc00088b50bd602a43028d2b06260c3406a9083017e084c4968581030a0ffc81d899681ab0c4c18681cd09ce3afa064c0c90cba20f422a40d3832a391a068cc870fca03f494f40cd81920d6c9d740cb80d2045205ec4f700cd023610b808c8103037483081a10bd2418432980810b0602ec6378005016a002410340b582e22b9a040c6530ef21cb483085aa80f317b40c9406d8256083c05a89010102239a033c079173e43f40338b690ee6261424089930046048456f806d027615648298ba280cf43f43c080670f66264a03cc06900cf2a645d080bd130a032c00280790a622e742428b8b0192033c9c88b6900ce4eba065c985019611d45c540cb819602f432c846f117e11e205ec0bd14d202f423780cb2056264a05ec0cf019602f48f18b68817b261405e8023024207f45d08b9f0ed62a6403393b109f6197c5c58b192232090403c83e0819718743be90fc813f027c053846c816f140c05b8f0a818b01a403040038f5e133c00140c38d5e05aa052c0690149018605f80c300c20a3430e40c38176243c011895280c302fc06583ef1a0e025403880611f1e031433a80c2818b492c0684061817e032c300874f07de341c04a8071042e40ac30e8489050e446433680c51d0203cc91c806100ca44ca065c0cb1f1e2a5c06180bf07de032c15a91191a0e025403880cd01a33a0406240cd856a44647c7805b054d032e05f83ef1a0e025401080710046085c05d91d70196031495e8e81114605d480c80c30c3a020447f846d060a1aba061c4890185032e7039119018503165738acf15661e9c4b240c381b6001205fc47d0179028e1de900e80cf2a641ad8ba080af008c062405180a2002c02b805b00d2422c89884690c22029c83280650616417202bc06900ae0ddc17a8005176e00e48fc40578efe22fc028cbb7000900e603482670201002e0288037017601a400480dd019600e40038067028a11bc519800b0696) (ReplayFast.packedGroup 6 0xb4010809502a600bc4518649164e019c26984d50077044c718402f80420254017831b062a1cda017c02102a600b408b8067062e4a7a016c0010176010c04a80210076005401786c30962005c3808e31005a2c9c0488897103a21c41cb4043812a008401d86c320a2420c02184e300f2141a021c095004200ec00a802f1d0224f402193a3076e1b0c659905101b201e45664043812a0054010803b005e39dc6d3815d012100be9d183b70d8632cc258870100120c5417e84f700a6404c1409083005e03644778fff093e0422017c017140604740478ecf200600bc2ee8660807700d4010809501221b0c3bc872f0de24e8c1db8001017600ec152815700c6011a01dc0e11d020c5417e808e804300842bf804300b5008600080bb012a013c39580211c62019c26684d101122c9a010c04f004215d401d404f812a000405d8077114600248178013012204841ae83a700a10086027802100cd013e04a800100b602ec03b846f0ab21cac4518009205e27e409088fb002500860008097021602ec04a85890112013c18a8020809f1bcc0008b1d012a228c4dd8303009e249492d85d080ef4bfc1de8076812f000405d80951c3a467c96d408fa24e280c767811d02ba4ae48018a37226d016e0478005012a000405d8bb70122016c4518e81076e012a02dc001017604840028bb7002e002497f801300b61cac1db831505fa012c08e912714063b3c0878083043d016e00080bb205e0d7402d408f800215fc2ba80bb01220484033808f0076403400983a70a5e01460788e248077019c04880010242044404480bb012a1cac18a816f00760a4405783bd076e01444bd89750dda2622047c57f012a000405d806701220484088808911462c9c39580fe8113000405d8095233e471c49e40738ef217a4073807306d9011e0238004810f001494180790851002e00580b480fb002c092407b801602aa03ac00b15cd01c60058f2e80d3002c95640658016145a031c00b01b50186005910a80bf002c965405b8016187a02cc00b0f050156005895080a3002c4c6404780161222021c00b091900f60058bbc8073002c30e4035801602fa00cc5671ca9005e00a8dc908623c342198164802b0184005c0190016001c07180050bda005403c800f0efa0282005c0dd00d200540598035022a002c1cc803d0072007403d8e77002d00f601a800b016601a406e939100ea01ec73b403981ba01a400a80b3024207fc01a834b00260f6440987a50cee00e4539896500fa1e645388dc91b8206446de403981ba02cc757402181fe2c9a00bc0b301ba19dc6e48dc11b1e189468589c4801b00340bb40158042005c00c8069002a00f401c8267000e3afa01ec021002e0064334811f000e01e423580170032008408f91cf02ee079c8bd805880430084003801708ae006475f4021800a00843418017121a005c32c8050802f00f402180170032001c752404380d24bbc226403d804202c40024021819602cc06e8e81006a006c00c802125ce40d44818c530c0a0a740548e0d18a61bfc7c480a7016601a402a8637027e1bbc3bd814b00523e64177818e806b01a400c80fa8043006403480fb003202cc06e800701f100660568069122e006402180470042016c00d80c88043017c01e80210a620272010c035020a017c01e846f08d201a446680892722004c01080bd069601c45dc8b1b0ede0f8412189ef166500f603480892722004c0108035017a0d2c038803d00c622a201ec013020a01a45dc8a9d131600f43b780c701ea0f82031c55900d202249c880130042048401a810502ce0d2c00c804700864d9404b80df00ce106427f80f3028213da02fc06901124e440098021024200d40828669069601c4050846d018207b401e88a902a214c407e403d97724ebc4c5403580d20224366846f121a4e441a58019008e010c0ad8d07122e01c405980dd00b6006c750811b1c3a019c56e801312ca229c29393c0804301a4062401980d2021c031808927224284683801900ca006c3338603019a041401a810d0041006602d91a500d2428448b8089003205b470e803d000a1b340508ed500cd00f68d280dd00d2022400c816d1a0e3a840ad89170166016c08d834b272201c4237803d090a2b74009810312c900f63428069011200640b6808700b6469448b8105019200f200cc05b234a01a4043905f0112017c48b8135214203340828669007a050c22780c902d20bdc047854b09de0062064ced5145e019a059c069123202ca062c089003a041a059c12d0056002c09640b1a3ee2592056c0cd01ca2c0204ec47f131d008603880c51b7205d404e80eb015a02c430e8da70cee1a14346810508a2388c778819100ce3bb4059845700b617ac01040b3833a0272058cdb900c236e448b8107225502b66dc80ad1d0e03ac6d384b1162e027604e8ee8815b018408380ba813f341c6dc409da34a36e2047cce107ca4c540fc4057801a015c965408d8ee613f202bc00d0616002a00cc7e500cd00360979209026600646ce821700461c940bc901b008a04dc006834d20a62a5497b85ad19e21d2c3a78057011a154c04e8dd308623cf2046c33101de1b6202bcb2f22160dfc068400d8032008c099800d2412015c03480e880af00640998023001a48246ce8547091200640998217025e04dc02b8023001a)) (q (ReplayFast.packedGroup 5 0x15fc2c1809519e216bc0f2872f0e6e229c231826d017612c400384f7062a00cc36e80f68007000400140058b06019c04881210222004c4c0852f007a263c5ae808c8007002c0024001803e00045128003003a008c8cd809b152e008c00e800323363e6c0248027003e005c048801902be0aec6c740238006008c25890cf003e000c01184b1215a3f8c05b402380063f8c0118003213e248c0334023803e008c853800280470074186807c803f010c0158129000600ec00b801d0086010401180850056007c014809b23e2177c0178093009e133c2018819104604e40f7826d127e39fc74784251abe408c6f6401f803e04ec8de402b800600ac011404f803a0352021c003004600bc0b84023803a010c45180bb004600d2021c0030077061c075402f803a04ac017803b0086048c103404382564434001403b803a0972017d09f000500b63718f0e803b000c68391a303563afa001c051144a014400b8071007600bc001804f1c62005c371837122a5000e01d8053164e392c0278e31099a00bc0ad801700a2010c00186e322a600741e1830b05ea0de449e805d0059000e01d8053164e392c0278e31099a005c2ee802f02b601440218403104220744389187005a49d417f83c3127a065c00140538bda469401d802f00a60dc4034405380763a0401780510086014c8d285ed035e0f0c1c4800e80a700ec017805100861d3402c8023078649648d2803b002e49d401680431d020e1c1bc802f02b6013c7188053061624f496d8e0100b9014e10b814701f60a7c1f54051806a013c01d804300020144453806700ae4b6a028ce0f01d5010e027803b11460204075804300ae0c9a027c03b009e228c10385f102d5013e18683190076010c025c01502ed00ee0048d0700760c6c027403b822a341c2f78051007648a4993800900a20c5402540519a0e0024027c1770075012e683811514e200ec03681770266012c94884cd04e5012e3fc8ef502b23b0a01dc001008600ec6838a25002e46740258a71062a0afc922404b9af210c472b4047988a3c12021c001008500ee000803b00872894017403b812205840af8009013d00be4518021002e0004593802f1b4e010c708803b008e24f40b080b9015e25543208054808f010c7088021164e005c01d8d95103a21c40178da70bbe0c6471886e3230e0bfc742403b804200ec59340438042010a01dc4cd099e00ea021c017057a0054538402f9a560084757402d9d0a0af47104021800e46940434001805a00848cf8021012a0004045800101760edc017802d012a3a0449e8043000a012c032808300cd010e0038020805f008401691c48043) (ReplayFast.packedGroup 4 0x8c1158327000a00541478259000200a46998119024e275a015c3ef05aa37ca014c005045600541478257004601844db402785e24ad402682a11d6e1bf2002c039000a0be417d8e1d00ce001417d84b104da000404080230039001600280270256000403d4027802a05dc1a98090800b001400a80fa800b008c00a822b051e181c00285eb1e960054115828f004e0004136822b002a0014183803f04621f1443a828f0c0e1a7c2f592b50c4205dc05282df05d228cc00b83530bc227444e787e10c8d00161158015051e008c002802704563f5400a8001008a48ba002c00507de1c3a002c005045600541478027a3a63afa002c023045600549cd870f000a04f2011c2ff06020bd404a801500462c0c00fc431003d008e00a822b026208ac7508015000200fc11a87c70ff608ac00a8039051e00041a98ee91cae00b4787889906c23afc78483290131007e00a8101127d007649f822b002e3c3c1198afa803312040cf401380022aca007c26d0071002e0b18036800f197c4424005800a015c0034005800a001e00580ce800b017c02580030016004c051800f000e15d42ac80191e5246040b983b7000900660058066801f1b0400987150ef2003a009c00b20a6033a005c6c30ef215fc04a800b000616bc39b830b000e2d32005c0030ef2))) (q (q (ReplayFast.packedGroup 3 0xa3a001c0170042002c0078005002a08ac00d8605051e030c037802514f23eb4135806b00060d64018826d24fe1f04411843108a2011c713401b8042005475f400b801e00540bb800b0121004600a822b00f9003e04080170042003c008826d002a006c1899089127d006e21880118042003c185826d06260dcc77a80011e1e08cc25889d6801f0014007801b02e5003e010826d061a007c00a80211b7a0004186826d004200140078ed91c3a0552007c0211cad0016010800f0072008c00282f905f602040008e1d00390016000800500460054115828f04b6095c01483070bd605dc013929d2352004401586dc8053) (ReplayFast.packedGroup 2 0x2a000c001147e276400890dd0482001a005c00b1dd2341c3914007800201d403f89490902001c06387a5059a00644ee40119f46004a001c0031d15003e0018d8e8017000c7434005800248ba001c039001e00840088001000609b400a822b01a5000e00d800301d601cc002800f045617a46398015004a)) (q (ReplayFast.packedGroup 1 0xe01a83ef000300e400a800106e6003400083730006341c90b8004800700840018015000d0006000800900420a3400180078862003a000c0010042) (ReplayFast.packedGroup 0 0x4001836f0071))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26119 : (runProg 6 (evenMask 217) (s26119,get4 s26119 0) p26119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h44 h72 h86 h88 h90 h100 h102 h108 h116 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26119 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z762 15),(R Z5010 u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1712,Z5991,Z1712,Z1712⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6884,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨Z181,Z3829,Z181,Z181⟩,⟨(R u116 Z1000 116),Z5218,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u36 Z2049 36),Z6186,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R Z2885 u24 24) u52 52),Z7191,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4302 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1321 90),(R (R Z5406 u86 86) u124 124),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2230,Z6486,Z2230,Z2230⟩,⟨Z3177,(R (R Z7521 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z622 15),(R Z4858 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1470,Z5737,Z1470,Z1470⟩,⟨Z2387,Z6738,Z2387,Z2387⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5040 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1814 u100 100),Z6035,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2700,(R (R Z6946 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z233 65),Z3879,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1064,(R (R (R Z5283 u38 38) u102 102) u124 124),Z1064,Z1064⟩,⟨Z2115,Z6279,Z2115,Z2115⟩,⟨(R u113 Z2952 113),Z7255,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z489,Z4538,Z489,Z489⟩,⟨(R u90 Z1337 90),(R (R Z5589 u38 38) u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6546,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3217,(R (R Z7550 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨Z691,(R (R Z4896 u72 72) u124 124),Z691,Z691⟩,⟨Z1508,(R (R (R Z5800 u38 38) u102 102) u124 124),Z1508,Z1508⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6762,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3701,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,Z5127,Z917,Z917⟩,⟨Z1897,Z6078,Z1897,Z1897⟩,⟨Z2768,Z7000,Z2768,Z2768⟩⟩,⟨⟨Z300,(R Z4058 u86 86),Z300,Z300⟩,⟨(R Z1100 u24 24),(R (R Z5350 u86 86) u124 124),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2144,(R (R Z6359 u24 24) u88 88),Z2144,Z2144⟩,⟨(R u90 Z3009 90),(R (R Z7400 u24 24) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4714 u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1388,(R Z5652 u124 124),Z1388,Z1388⟩,⟨Z2327,Z6607,Z2327,Z2327⟩,⟨(R u63 Z3238 63),Z7695,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z716,(R (R Z4928 u38 38) u102 102),Z716,Z716⟩,⟨(R u90 Z1545 90),(R (R (R Z5816 u38 38) u102 102) u124 124),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2526 113),(R (R Z6798 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z960,(R (R Z5162 u38 38) u102 102),Z960,Z960⟩,⟨Z2015,Z6130,Z2015,Z2015⟩,⟨(R u63 Z2824 63),(R (R Z7093 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z376 u24 24),Z4146,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1247,(R (R (R Z5384 u38 38) u86 86) u102 102),Z1247,Z1247⟩,⟨Z2170,Z6402,Z2170,Z2170⟩,⟨(R Z3068 u124 124),(R (R Z7497 u24 24) u88 88),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4780 u72 72),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1418 u26 26),Z5704,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2358,(R (R Z6717 u24 24) u88 88),Z2358,Z2358⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z741 15),Z4953,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1631 u24 24),(R Z5855 u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2548 49),Z6840,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u15 Z766 15),(R (R Z5023 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5999,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2632 113),Z6891,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z3842,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨(R u116 Z1011 116),Z5247,(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z6199,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u116 Z2897 116),(R (R Z7204 u24 24) u88 88),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z455,(R (R Z4334 u38 38) u102 102),Z455,Z455⟩,⟨(R u90 Z1325 90),(R (R Z5413 u86 86) u124 124),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R Z2237 u108 108),Z6495,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3195,(R (R Z7525 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4871 u38 38) u72 72) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1482,(R Z5752 u124 124),Z1482,Z1482⟩,⟨(R Z2396 u102 102),Z6746,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5051,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R (R Z6046 u24 24) u88 88),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u49 Z2719 49),(R (R Z6950 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z244,Z3884,Z244,Z244⟩,⟨(R Z1074 u86 86),(R Z5296 u124 124),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2131,Z6302,Z2131,Z2131⟩,⟨(R u113 Z2958 113),(R (R Z7293 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z496,(R (R Z4597 u38 38) u102 102),Z496,Z496⟩,⟨Z1341,Z5604,Z1341,Z1341⟩,⟨(R u44 Z2255 44),Z6563,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3221,(R (R Z7556 u24 24) u88 88),Z3221,Z3221⟩⟩,⟨⟨Z702,(R Z4905 u86 86),Z702,Z702⟩,⟨Z1515,(R (R Z5804 u38 38) u102 102),Z1515,Z1515⟩,⟨Z2495,(R (R Z6779 u24 24) u88 88),Z2495,Z2495⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z927,Z5137,Z927,Z927⟩,⟨(R Z1918 u102 102),Z6094,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2781,Z7047,Z2781,Z2781⟩⟩,⟨⟨(R u15 Z309 15),Z4078,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1150 u24 24),(R Z5359 u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u44 Z2148 44),(R (R Z6370 u24 24) u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3018,(R (R Z7405 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4735 u72 72) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1393,(R Z5661 u124 124),Z1393,Z1393⟩,⟨Z2338,Z6631,Z2338,Z2338⟩,⟨(R u63 Z3247 63),Z7752,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z720,(R Z4935 u124 124),Z720,Z720⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5820,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z967,Z5177,Z967,Z967⟩,⟨Z2027,Z6139,Z2027,Z2027⟩,⟨(R u127 Z2840 127),Z7108,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z406,Z4186,Z406,Z406⟩,⟨(R u90 Z1262 90),(R (R (R (R Z5388 u38 38) u86 86) u102 102) u124 124),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2180,Z6423,Z2180,Z2180⟩,⟨(R u63 Z3127 63),(R (R Z7502 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z602,(R (R Z4795 u72 72) u86 86),Z602,Z602⟩,⟨(R u90 Z1423 90),(R (R Z5718 u38 38) u102 102),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2367,Z6723,Z2367,Z2367⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z745 79),Z4979,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1654 u88 88),Z5865,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6846,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z787 79),(R (R (R Z5027 u38 38) u102 102) u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1770 36),Z6007,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2636 113),(R (R Z6903 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3849,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1023,(R (R Z5259 u38 38) u102 102),Z1023,Z1023⟩,⟨Z2104,Z6210,Z2104,Z2104⟩,⟨Z2912,(R (R Z7208 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨Z472,(R Z4462 u124 124),Z472,Z472⟩,⟨(R u90 Z1329 90),Z5447,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u44 Z2243 44),Z6507,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3201,(R (R Z7532 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4875 u38 38) u72 72) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1495,(R (R Z5792 u38 38) u102 102),Z1495,Z1495⟩,⟨Z2401,Z6751,Z2401,Z2401⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z885 u26 26),(R (R Z5064 u38 38) u102 102),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6058,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u113 Z2733 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z3986 u72 72) u86 86),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1083,Z5309,Z1083,Z1083⟩,⟨Z2136,Z6323,Z2136,Z2136⟩,⟨(R Z2988 u26 26),(R (R Z7309 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z500,(R (R (R Z4616 u38 38) u102 102) u124 124),Z500,Z500⟩,⟨Z1363,(R (R Z5620 u38 38) u102 102),Z1363,Z1363⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6575,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3225,Z7578,Z3225,Z3225⟩⟩,⟨⟨Z707,(R (R Z4912 u38 38) u102 102),Z707,Z707⟩,⟨(R u90 Z1527 90),(R (R Z5808 u38 38) u102 102),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2504,Z6783,Z2504,Z2504⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z937,Z5144,Z937,Z937⟩,⟨Z1977,Z6107,Z1977,Z1977⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z7082 u24 24) u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z341 79),Z4100,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1168,(R Z5366 u86 86),Z1168,Z1168⟩,⟨(R u44 Z2152 44),(R (R Z6375 u24 24) u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3035 63),Z7442,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4748 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1401,Z5681,Z1401,Z1401⟩,⟨Z2343,Z6666,Z2343,Z2343⟩,⟨(R u127 Z3252 127),Z7765,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4941 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5833 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2535 113),Z6816,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3508⟩⟩,⟨⟨⟨Z141,Z3774,Z141,Z141⟩,⟨Z973,(R Z5197 u86 86),Z973,Z973⟩,⟨(R u36 Z2035 36),Z6155,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2849 127),Z7133,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4250,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1268 90),(R Z5392 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2184 u108 108),Z6450,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3152 127),(R (R Z7510 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z612,(R (R Z4836 u72 72) u124 124),Z612,Z612⟩,⟨(R u90 Z1432 90),(R (R Z5722 u38 38) u102 102),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R Z2374 u38 38),Z6730,(R Z2374 u38 38),(R Z2374 u38 38)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z750 79),(R Z4989 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5958,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2572 113),Z6852,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z794 79),Z5035,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1808,Z6027,Z1808,Z1808⟩,⟨(R (R u116 Z2695 116) u124 124),Z6917,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨(R u65 Z225 65),Z3866,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1032,(R (R Z5278 u38 38) u102 102),Z1032,Z1032⟩,⟨Z2109,Z6227,Z2109,Z2109⟩,⟨(R u113 Z2940 113),(R (R Z7214 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z484 u26 26),Z4498,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1333 90),(R (R Z5474 u38 38) u102 102),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6536,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3212,(R (R Z7539 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨Z676,(R (R Z4887 u72 72) u124 124),Z676,Z676⟩,⟨Z1500,(R (R Z5796 u38 38) u102 102),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6755,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3668,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z889 u26 26),(R (R Z5093 u38 38) u102 102),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1892 u38 38),Z6067,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2744 113),Z6986,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R Z4035 u72 72),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1093,(R Z5340 u86 86),Z1093,Z1093⟩,⟨(R u44 Z2140 44),Z6346,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2997,(R (R Z7319 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u90 Z504 90),Z4678,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1371,Z5634,Z1371,Z1371⟩,⟨Z2295,Z6587,Z2295,Z2295⟩,⟨Z3229,Z7645,Z3229,Z3229⟩⟩,⟨⟨Z712,Z4920,Z712,Z712⟩,⟨Z1536,(R (R (R Z5812 u38 38) u102 102) u124 124),Z1536,Z1536⟩,⟨(R u49 Z2515 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3746,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z949,(R (R Z5158 u38 38) u102 102),Z949,Z949⟩,⟨Z2006,(R (R Z6115 u24 24) u88 88),Z2006,Z2006⟩,⟨(R u63 Z2808 63),(R (R Z7086 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z349 u72 72),Z4122,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1179 u88 88),(R (R Z5371 u86 86) u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2156,(R (R Z6394 u24 24) u88 88),Z2156,Z2156⟩,⟨(R u127 Z3057 127),(R (R Z7491 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4759 u38 38) u72 72) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1411,Z5694,Z1411,Z1411⟩,⟨Z2348,Z6710,Z2348,Z2348⟩,⟨(R u127 Z3257 127),Z7842,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4946 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1627 u24 24),Z5847,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2540 113),Z6835,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3816,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R (R Z995 u24 24) u52 52),(R Z5202 u86 86),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z2039,Z6174,Z2039,Z2039⟩,⟨(R (R Z2881 u24 24) u52 52),Z7173,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4278 u38 38) u86 86) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1317 90),(R Z5399 u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2189,Z6463,Z2189,Z2189⟩,⟨(R u127 Z3163 127),(R (R Z7515 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4848 u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1447,Z5726,Z1447,Z1447⟩,⟨Z2380,(R (R Z6734 u24 24) u88 88),Z2380,Z2380⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z757 79),Z5001,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5974 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2576 113),Z6867,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z763 15),Z5011,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1737 u38 38),Z5994,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z6887 u24 24) u88 88),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R Z188 u72 72),Z3830,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1004,Z5236,Z1004,Z1004⟩,⟨Z2050,Z6194,Z2050,Z2050⟩,⟨(R u116 Z2886 116),Z7200,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4306 u86 86) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1322 90),(R Z5407 u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2231,Z6487,Z2231,Z2231⟩,⟨Z3182,(R (R Z7522 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4868 u38 38) u72 72) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1471,Z5739,Z1471,Z1471⟩,⟨Z2390,Z6739,Z2390,Z2390⟩,(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5043,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1815 u100 100),Z6039,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2701 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3880,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1070 u86 86),(R (R Z5284 u38 38) u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2121,Z6287,Z2121,Z2121⟩,⟨(R u113 Z2953 113),Z7256,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4546 u124 124),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1338 90),Z5591,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u44 Z2252 44),Z6547,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3218,(R (R Z7551 u24 24) u88 88),Z3218,Z3218⟩⟩,⟨⟨Z692,(R (R Z4899 u72 72) u124 124),Z692,Z692⟩,⟨Z1509,(R (R Z5801 u38 38) u102 102),Z1509,Z1509⟩,⟨Z2454,Z6764,Z2454,Z2454⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3703,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z922,(R (R Z5129 u38 38) u102 102),Z922,Z922⟩,⟨Z1911,Z6079,Z1911,Z1911⟩,⟨Z2775,Z7026,Z2775,Z2775⟩⟩,⟨⟨(R u15 Z302 15),(R Z4060 u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1129,(R Z5352 u86 86),Z1129,Z1129⟩,⟨Z2145,(R (R Z6362 u24 24) u88 88),Z2145,Z2145⟩,⟨(R u90 Z3010 90),(R (R Z7401 u24 24) u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z519 15),Z4718,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1389,(R (R Z5654 u38 38) u102 102),Z1389,Z1389⟩,⟨Z2328,Z6615,Z2328,Z2328⟩,⟨(R u63 Z3239 63),Z7734,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z717,Z4930,Z717,Z717⟩,⟨(R Z1550 u86 86),Z5817,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2527 113),(R (R Z6799 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z964,(R (R (R Z5163 u38 38) u102 102) u124 124),Z964,Z964⟩,⟨Z2016,Z6131,Z2016,Z2016⟩,⟨(R u63 Z2826 63),(R (R Z7094 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4154 u38 38) u102 102),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1248,(R (R (R Z5385 u38 38) u86 86) u102 102),Z1248,Z1248⟩,⟨Z2171,Z6406,Z2171,Z2171⟩,⟨(R u44 Z3087 44),(R (R Z7499 u24 24) u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4788 u72 72) u86 86),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1420 u26 26),Z5706,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2360,Z6718,Z2360,Z2360⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z742 79),Z4954,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1644,(R Z5858 u124 124),Z1644,Z1644⟩,⟨(R u49 Z2549 49),Z6841,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z767 15),(R (R Z5024 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6003,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2633 113),Z6893,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3845,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨(R u116 Z1012 116),(R (R Z5249 u38 38) u102 102),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R (R Z2080 u72 72) u102 102),Z6202,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨Z2899,(R (R Z7205 u24 24) u88 88),Z2899,Z2899⟩⟩,⟨⟨Z459,Z4422,Z459,Z459⟩,⟨(R u90 Z1326 90),(R Z5414 u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2238 u108 108),Z6498,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3196,(R (R Z7527 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4872 u38 38) u72 72) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1491,(R (R Z5789 u38 38) u102 102),Z1491,Z1491⟩,⟨(R Z2398 u102 102),Z6748,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3323⟩⟩,⟨⟨⟨Z35,Z3649,Z35,Z35⟩,⟨Z864,(R Z5052 u124 124),Z864,Z864⟩,⟨(R u44 (R u36 Z1827 36) 44),(R (R Z6047 u24 24) u88 88),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2727 113),(R (R Z6952 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z247,Z3885,Z247,Z247⟩,⟨Z1075,Z5299,Z1075,Z1075⟩,⟨Z2133,Z6310,Z2133,Z2133⟩,⟨Z2961,Z7296,Z2961,Z2961⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z4600 u38 38) u102 102),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1343,(R Z5606 u124 124),Z1343,Z1343⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6566,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3222,(R (R Z7562 u24 24) u88 88),Z3222,Z3222⟩⟩,⟨⟨Z704,Z4908,Z704,Z704⟩,⟨Z1516,(R (R (R Z5805 u38 38) u102 102) u124 124),Z1516,Z1516⟩,⟨(R Z2501 u108 108),Z6780,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z934,(R (R Z5139 u38 38) u102 102),Z934,Z934⟩,⟨(R Z1919 u102 102),Z6095,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2790,(R (R Z7054 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4086 u38 38) u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1153 u24 24),(R (R Z5361 u86 86) u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 Z2149 44),(R (R Z6371 u24 24) u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3023 63),(R (R Z7407 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4738 u72 72),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1394,Z5662,Z1394,Z1394⟩,⟨Z2339,Z6639,Z2339,Z2339⟩,⟨(R u127 Z3248 127),Z7755,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z721,(R Z4937 u86 86),Z721,Z721⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5822,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3769,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z969,(R Z5192 u124 124),Z969,Z969⟩,⟨Z2028,Z6143,Z2028,Z2028⟩,⟨(R u127 Z2841 127),Z7112,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4190 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1264 90),(R (R (R Z5389 u38 38) u86 86) u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2181,Z6435,Z2181,Z2181⟩,⟨(R u63 Z3128 63),(R (R Z7503 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z603,(R (R (R Z4797 u72 72) u86 86) u124 124),Z603,Z603⟩,⟨Z1425,(R (R Z5719 u38 38) u102 102),Z1425,Z1425⟩,⟨(R Z2369 u38 38),Z6725,(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z747 79),Z4980,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1655,(R Z5869 u124 124),Z1655,Z1655⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6847,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z788 79),(R (R Z5028 u38 38) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u36 Z1773 36),Z6014,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u116 Z2680 116),Z6906,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u1 Z201 1),Z3854,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1025,Z5261,Z1025,Z1025⟩,⟨Z2105,Z6211,Z2105,Z2105⟩,⟨(R u49 Z2920 49),(R (R Z7209 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z480 u26 26),Z4466,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1330 90),Z5453,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6510,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3208,(R (R Z7533 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z659 79),(R Z4876 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1496,(R (R Z5793 u38 38) u102 102),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6752,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z886 u26 26),(R (R (R Z5079 u38 38) u86 86) u102 102),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6059,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u113 Z2738 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4002 u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1084,(R (R (R Z5318 u38 38) u86 86) u102 102),Z1084,Z1084⟩,⟨(R u44 Z2137 44),Z6326,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z2989 u26 26),(R (R Z7310 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4618 u38 38) u102 102),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1364,(R (R Z5621 u38 38) u102 102),Z1364,Z1364⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6576,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3226,Z7591,Z3226,Z3226⟩⟩,⟨⟨Z708,Z4913,Z708,Z708⟩,⟨Z1529,(R (R (R Z5809 u38 38) u102 102) u124 124),Z1529,Z1529⟩,⟨(R Z2505 u108 108),Z6784,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3741,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z938,(R Z5146 u124 124),Z938,Z938⟩,⟨Z1978,Z6110,Z1978,Z1978⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z7083 u24 24) u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z343 79),Z4106,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1171,(R Z5367 u86 86),Z1171,Z1171⟩,⟨Z2153,(R (R Z6378 u24 24) u88 88),Z2153,Z2153⟩,⟨(R u63 Z3036 63),Z7451,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4749 u72 72) u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1402,Z5689,Z1402,Z1402⟩,⟨Z2344,Z6667,Z2344,Z2344⟩,⟨(R u127 Z3253 127),Z7768,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4943 u38 38) u86 86) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5839,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2536 113),Z6825,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3510⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3810,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z978,(R (R (R Z5199 u38 38) u86 86) u102 102),Z978,Z978⟩,⟨(R u36 Z2036 36),Z6162,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z2850 127),Z7135,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4262 u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1287,(R Z5393 u86 86),Z1287,Z1287⟩,⟨(R Z2185 u108 108),Z6451,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3153 127),(R (R Z7511 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4838 u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u90 Z1434 90),(R (R (R Z5723 u38 38) u102 102) u124 124),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2375,Z6731,Z2375,Z2375⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z751 79),Z4991,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5959,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2573 113),Z6854,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5036,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1809,Z6030,Z1809,Z1809⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R Z6932 u24 24) u88 88),(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1046,(R (R Z5279 u38 38) u102 102),Z1046,Z1046⟩,⟨Z2110,(R (R Z6238 u24 24) u88 88),Z2110,Z2110⟩,⟨(R u113 Z2943 113),Z7246,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z485 u26 26),Z4510,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1334 90),(R (R Z5477 u38 38) u102 102),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u44 Z2248 44),Z6539,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3213,(R (R Z7544 u24 24) u88 88),Z3213,Z3213⟩⟩,⟨⟨Z688,(R Z4890 u72 72),Z688,Z688⟩,⟨Z1502,(R (R Z5797 u38 38) u102 102),Z1502,Z1502⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6756,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3670,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z904 90),Z5116,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R Z1893 u38 38),Z6070,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2745 113),Z6990,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R Z4046 u72 72),(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1094,(R Z5341 u86 86),Z1094,Z1094⟩,⟨Z2141,(R (R Z6350 u24 24) u88 88),Z2141,Z2141⟩,⟨(R u90 Z2998 90),Z7360,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4686 u124 124),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1375,(R Z5636 u124 124),Z1375,Z1375⟩,⟨Z2300,Z6595,Z2300,Z2300⟩,⟨(R u63 Z3234 63),Z7646,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z713,(R Z4921 u86 86),Z713,Z713⟩,⟨(R u90 Z1538 90),(R (R Z5813 u38 38) u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2518 49),(R (R Z6795 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3747,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z950,(R (R Z5159 u38 38) u102 102),Z950,Z950⟩,⟨Z2007,Z6118,Z2007,Z2007⟩,⟨(R u63 Z2811 63),(R (R Z7088 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z354,(R Z4126 u86 86),Z354,Z354⟩,⟨(R Z1180 u88 88),(R Z5372 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2167,(R (R Z6395 u24 24) u88 88),Z2167,Z2167⟩,⟨(R u127 Z3061 127),(R (R Z7492 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z565,(R Z4764 u72 72),Z565,Z565⟩,⟨Z1412,(R Z5696 u124 124),Z1412,Z1412⟩,⟨Z2351,Z6713,Z2351,Z2351⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z734 15),(R Z4948 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1628 u24 24),(R Z5848 u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2541,Z6837,Z2541,Z2541⟩,Z3524⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3817,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R (R Z996 u24 24) u52 52),(R (R Z5206 u86 86) u124 124),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨Z2040,Z6175,Z2040,Z2040⟩,⟨(R (R Z2882 u24 24) u52 52),(R (R Z7174 u24 24) u88 88),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4290 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1318 90),(R (R Z5401 u86 86) u124 124),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u44 Z2191 44),Z6470,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3164 127),(R (R Z7516 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z617 u108 108),(R (R (R Z4850 u38 38) u72 72) u102 102),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1452,Z5731,Z1452,Z1452⟩,⟨Z2381,Z6735,Z2381,Z2381⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z759 15),(R (R Z5003 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5975 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2577 113),Z6879,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3598,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z764 15),(R (R Z5021 u38 38) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1758,Z5995,Z1758,Z1758⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6888,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3831,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u116 Z1005 116),(R (R Z5238 u38 38) u102 102),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2064,Z6195,Z2064,Z2064⟩,⟨(R u116 Z2891 116),(R (R Z7202 u24 24) u88 88),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4308 u86 86) u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1323 90),(R Z5408 u86 86),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2235,Z6490,Z2235,Z2235⟩,⟨Z3188,(R (R Z7523 u24 24) u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4869 u38 38) u72 72) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1478,(R Z5741 u124 124),Z1478,Z1478⟩,⟨Z2393,Z6740,Z2393,Z2393⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5045 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6042,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u49 Z2706 49),(R (R Z6948 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3881,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1071 u86 86),Z5288,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2122,(R (R Z6294 u24 24) u88 88),Z2122,Z2122⟩,⟨(R u113 Z2955 113),Z7282,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z492,(R (R Z4594 u38 38) u102 102),Z492,Z492⟩,⟨(R u90 Z1339 90),(R (R Z5599 u38 38) u102 102),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6555,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3219,(R (R Z7553 u24 24) u88 88),Z3219,Z3219⟩⟩,⟨⟨Z694,(R Z4900 u72 72),Z694,Z694⟩,⟨Z1510,(R (R Z5802 u38 38) u102 102),Z1510,Z1510⟩,⟨Z2478,(R (R Z6765 u24 24) u88 88),Z2478,Z2478⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3704,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z925,Z5131,Z925,Z925⟩,⟨Z1912,Z6086,Z1912,Z1912⟩,⟨(R Z2776 u38 38),(R (R Z7039 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u15 Z305 15),Z4070,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1141,(R (R (R Z5354 u38 38) u86 86) u102 102),Z1141,Z1141⟩,⟨Z2146,(R (R Z6363 u24 24) u88 88),Z2146,Z2146⟩,⟨(R u90 Z3011 90),(R (R Z7402 u24 24) u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z530 15),Z4726,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1390,Z5655,Z1390,Z1390⟩,⟨Z2329,Z6623,Z2329,Z2329⟩,⟨(R u63 Z3241 63),Z7739,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z718,Z4931,Z718,Z718⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5818,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2528 113),(R (R Z6800 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z965,(R (R Z5164 u38 38) u102 102),Z965,Z965⟩,⟨Z2024,Z6134,Z2024,Z2024⟩,⟨(R u127 Z2834 127),Z7097,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4174,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1259 u26 26),(R (R (R Z5386 u38 38) u86 86) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2172,Z6411,Z2172,Z2172⟩,⟨(R Z3093 u52 52),(R (R Z7500 u24 24) u88 88),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z593,(R (R (R (R Z4790 u38 38) u72 72) u86 86) u102 102),Z593,Z593⟩,⟨(R u90 Z1421 90),(R Z5707 u124 124),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2361,Z6720,Z2361,Z2361⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z743 79),Z4955,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1645,(R Z5862 u124 124),Z1645,Z1645⟩,⟨(R u49 Z2550 49),Z6842,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z768 15),(R (R Z5025 u38 38) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1763 u102 102),Z6004,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2634 113),Z6901,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z194,Z3847,Z194,Z194⟩,⟨(R u116 Z1016 116),Z5254,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),Z6203,(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R u116 Z2902 116),(R (R Z7206 u24 24) u88 88),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨Z460,Z4426,Z460,Z460⟩,⟨(R u90 Z1327 90),(R (R Z5417 u86 86) u124 124),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R Z2240 u108 108),Z6499,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3197,(R (R Z7529 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4873 u38 38) u72 72) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1493,(R (R Z5790 u38 38) u102 102),Z1493,Z1493⟩,⟨(R Z2399 u102 102),Z6749,(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z876,(R Z5054 u124 124),Z876,Z876⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6050,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2731 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z255,(R Z3978 u72 72),Z255,Z255⟩,⟨Z1081,(R Z5301 u124 124),Z1081,Z1081⟩,⟨Z2134,Z6311,Z2134,Z2134⟩,⟨Z2965,(R (R Z7307 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z498,(R (R Z4602 u38 38) u102 102),Z498,Z498⟩,⟨Z1355,Z5607,Z1355,Z1355⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6567,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3223,(R (R Z7563 u24 24) u88 88),Z3223,Z3223⟩⟩,⟨⟨Z705,Z4909,Z705,Z705⟩,⟨Z1520,(R (R Z5806 u38 38) u102 102),Z1520,Z1520⟩,⟨(R Z2502 u108 108),Z6781,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z935,Z5140,Z935,Z935⟩,⟨(R Z1920 u102 102),Z6102,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2800 u102 102),(R (R Z7068 u24 24) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4088 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1154 u24 24),(R Z5362 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2150 44),(R (R Z6373 u24 24) u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3024 63),(R (R Z7409 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4740 u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1399,(R (R Z5674 u38 38) u102 102),Z1399,Z1399⟩,⟨Z2340,Z6647,Z2340,Z2340⟩,⟨(R u127 Z3249 127),Z7757,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z722,(R Z4939 u86 86),Z722,Z722⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5824,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2533 113),Z6807,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3771,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z970,(R Z5195 u86 86),Z970,Z970⟩,⟨Z2029,Z6147,Z2029,Z2029⟩,⟨(R u127 Z2846 127),Z7129,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4206,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1265 90),(R Z5390 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2182,Z6442,Z2182,Z2182⟩,⟨(R u63 Z3140 63),(R (R Z7504 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z605,(R Z4827 u72 72),Z605,Z605⟩,⟨Z1428,(R (R Z5720 u38 38) u102 102),Z1428,Z1428⟩,⟨(R Z2370 u38 38),Z6727,(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z748 79),(R (R Z4982 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1656 u88 88),Z5955,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6848,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z790 79),Z5029,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1785,Z6015,Z1785,Z1785⟩,⟨(R u116 Z2686 116),Z6907,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u1 Z213 1),Z3860,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1026,(R Z5266 u124 124),Z1026,Z1026⟩,⟨Z2107,Z6219,Z2107,Z2107⟩,⟨(R u49 Z2921 49),(R (R Z7211 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z482 u26 26),Z4470,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1331 90),(R (R Z5455 u38 38) u102 102),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u44 Z2245 44),Z6519,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3209,(R (R Z7537 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z660 79),(R Z4885 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1497,(R (R (R Z5794 u38 38) u102 102) u124 124),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6753,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3342⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z887,(R Z5082 u86 86),Z887,Z887⟩,⟨(R (R u36 Z1841 36) u52 52),Z6062,(R (R u36 Z1841 36) u52 52),(R (R u36 Z1841 36) u52 52)⟩,⟨(R u113 Z2739 113),Z6961,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4006 u72 72),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1085,(R Z5320 u86 86),Z1085,Z1085⟩,⟨(R u44 Z2138 44),Z6327,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2990 u26 26),(R (R Z7313 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u90 Z502 90),Z4657,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1366,(R (R (R Z5623 u38 38) u102 102) u124 124),Z1366,Z1366⟩,⟨(R u44 Z2261 44),Z6578,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3227,Z7595,Z3227,Z3227⟩⟩,⟨⟨Z710,Z4914,Z710,Z710⟩,⟨(R u90 Z1532 90),(R (R Z5810 u38 38) u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2511 49),Z6791,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3454⟩⟩,⟨⟨⟨Z87,Z3742,Z87,Z87⟩,⟨Z941,Z5147,Z941,Z941⟩,⟨Z2001,Z6111,Z2001,Z2001⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z7084 u24 24) u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4114 u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1176 u88 88),(R Z5369 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2154,(R (R Z6379 u24 24) u88 88),Z2154,Z2154⟩,⟨(R u63 Z3037 63),(R (R Z7489 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4750 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1403,(R Z5691 u124 124),Z1403,Z1403⟩,⟨Z2345,Z6670,Z2345,Z2345⟩,⟨(R u127 Z3254 127),Z7778,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4944 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1606,(R Z5841 u124 124),Z1606,Z1606⟩,⟨(R u113 Z2537 113),Z6827,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3512⟩⟩,⟨⟨⟨Z158,Z3813,Z158,Z158⟩,⟨Z984,(R Z5200 u86 86),Z984,Z984⟩,⟨(R u36 Z2037 36),Z6163,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z2852 127),Z7143,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4266 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1315 90),(R (R Z5395 u86 86) u124 124),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2186 u108 108),Z6454,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3154 127),(R (R Z7512 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z614 u108 108),(R (R (R Z4840 u38 38) u72 72) u102 102),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1437,(R (R Z5724 u38 38) u102 102),Z1437,Z1437⟩,⟨Z2377,Z6732,Z2377,Z2377⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z752 79),(R (R Z4993 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5963,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2574 113),Z6861,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5038,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1812 u100 100),Z6031,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u124 124),Z6935,(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3874,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1048,(R (R Z5281 u38 38) u102 102),Z1048,Z1048⟩,⟨Z2112,Z6255,Z2112,Z2112⟩,⟨(R u113 Z2946 113),Z7248,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z486,(R (R Z4518 u38 38) u102 102),Z486,Z486⟩,⟨(R u90 Z1335 90),Z5493,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u44 Z2249 44),Z6543,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3214,(R (R Z7546 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨Z689,(R (R Z4892 u72 72) u124 124),Z689,Z689⟩,⟨Z1503,(R (R Z5798 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6757,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z905 90),(R (R Z5118 u38 38) u102 102),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z1894 u38 38),Z6071,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2750,Z6995,Z2750,Z2750⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4050,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1095,(R (R (R Z5343 u38 38) u86 86) u102 102),Z1095,Z1095⟩,⟨Z2142,(R (R Z6354 u24 24) u88 88),Z2142,Z2142⟩,⟨(R u90 Z3001 90),(R (R Z7398 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z507,Z4706,Z507,Z507⟩,⟨Z1376,(R Z5641 u124 124),Z1376,Z1376⟩,⟨Z2318,Z6598,Z2318,Z2318⟩,⟨(R u63 Z3235 63),Z7648,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z714,Z4924,Z714,Z714⟩,⟨(R u90 Z1539 90),(R (R (R Z5814 u38 38) u102 102) u124 124),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2524 49),(R (R Z6796 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3460⟩⟩,⟨⟨⟨Z113,Z3749,Z113,Z113⟩,⟨Z951,(R (R Z5160 u38 38) u102 102),Z951,Z951⟩,⟨Z2009,Z6122,Z2009,Z2009⟩,⟨(R u63 Z2814 63),(R (R Z7089 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z366,Z4138,Z366,Z366⟩,⟨Z1181,(R (R (R Z5382 u38 38) u86 86) u102 102),Z1181,Z1181⟩,⟨Z2168,(R (R Z6398 u24 24) u88 88),Z2168,Z2168⟩,⟨(R u127 Z3062 127),(R (R Z7494 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z579,(R (R Z4768 u72 72) u86 86),Z579,Z579⟩,⟨Z1413,(R Z5700 u124 124),Z1413,Z1413⟩,⟨Z2352,Z6714,Z2352,Z2352⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z735 15),(R (R Z4950 u86 86) u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1629,(R Z5850 u124 124),Z1629,Z1629⟩,⟨(R u49 Z2546 49),Z6838,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3527⟩⟩,⟨⟨⟨Z162,Z3823,Z162,Z162⟩,⟨Z998,(R Z5207 u86 86),Z998,Z998⟩,⟨(R u36 Z2047 36),(R (R Z6178 u24 24) u88 88),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2883 u24 24),Z7177,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4294 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1319 90),(R Z5402 u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u44 Z2193 44),Z6471,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3165 127),(R (R Z7518 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z618,(R Z4855 u72 72),Z618,Z618⟩,⟨Z1464,Z5732,Z1464,Z1464⟩,⟨Z2384,Z6736,Z2384,Z2384⟩,(R u127 Z3298 127)⟩,⟨⟨(R u15 Z760 15),Z5006,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5985,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2607 49),Z6880,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3602,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z765 15),(R (R Z5022 u38 38) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5996,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6890,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3832,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u116 Z1006 116),(R Z5245 u124 124),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),Z6198,(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R u116 Z2896 116),(R (R Z7203 u24 24) u88 88),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4310 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1324 90),(R (R Z5410 u86 86) u124 124),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2236 u108 108),Z6494,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3194,(R (R Z7524 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4870 u38 38) u72 72) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1481,(R Z5748 u124 124),Z1481,Z1481⟩,⟨(R Z2395 u102 102),Z6744,(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5047,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1822 36),Z6043,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2707 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3882,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1072 u86 86),Z5294,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2130,Z6298,Z2130,Z2130⟩,⟨(R u113 Z2956 113),Z7292,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4596 u38 38) u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1340 90),Z5601,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u44 Z2254 44),Z6562,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3220,(R (R Z7555 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨Z695,(R (R Z4903 u72 72) u124 124),Z695,Z695⟩,⟨Z1514,(R (R Z5803 u38 38) u102 102),Z1514,Z1514⟩,⟨Z2494,Z6766,Z2494,Z2494⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3706,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z926,(R Z5136 u124 124),Z926,Z926⟩,⟨Z1913,Z6087,Z1913,Z1913⟩,⟨(R Z2778 u38 38),Z7043,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u15 Z308 15),Z4074,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1142,(R Z5356 u86 86),Z1142,Z1142⟩,⟨(R u44 Z2147 44),(R (R Z6367 u24 24) u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3012 u124 124),(R (R Z7404 u24 24) u88 88),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4730 u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1392,Z5656,Z1392,Z1392⟩,⟨Z2330,Z6630,Z2330,Z2330⟩,⟨(R u63 Z3244 63),Z7746,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z719,Z4933,Z719,Z719⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5819,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),(R (R Z6802 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z966,Z5166,Z966,Z966⟩,⟨Z2025,Z6135,Z2025,Z2025⟩,⟨(R u127 Z2837 127),Z7098,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4182 u124 124),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1260 u26 26),(R (R (R Z5387 u38 38) u86 86) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2179,Z6415,Z2179,Z2179⟩,⟨Z3124,(R (R Z7501 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z599,(R (R Z4791 u72 72) u86 86),Z599,Z599⟩,⟨(R u90 Z1422 90),(R (R Z5717 u38 38) u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2364,Z6721,Z2364,Z2364⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z744 79),(R (R Z4957 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1653 u88 88),(R Z5864 u124 124),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2551 49),Z6844,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z785 79),(R (R Z5026 u38 38) u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1765,Z6006,Z1765,Z1765⟩,⟨(R u113 Z2635 113),Z6902,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3848,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1017 u88 88),Z5257,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2083,Z6207,Z2083,Z2083⟩,⟨(R Z2909 u88 88),(R (R Z7207 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z470,(R (R Z4434 u38 38) u102 102),Z470,Z470⟩,⟨(R u90 Z1328 90),Z5436,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2241,Z6503,Z2241,Z2241⟩,⟨Z3200,(R (R Z7530 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R (R Z4874 u38 38) u72 72) u102 102) u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1494,(R (R Z5791 u38 38) u102 102),Z1494,Z1494⟩,⟨(R Z2400 u102 102),(R (R Z6750 u24 24) u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3654,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z877,(R Z5056 u124 124),Z877,Z877⟩,⟨(R u36 Z1831 36),Z6055,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2732 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z261,(R Z3982 u72 72),Z261,Z261⟩,⟨Z1082,(R Z5308 u124 124),Z1082,Z1082⟩,⟨Z2135,Z6315,Z2135,Z2135⟩,⟨Z2977,(R (R Z7308 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4606 u38 38) u102 102),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1356,(R (R Z5618 u38 38) u102 102),Z1356,Z1356⟩,⟨(R u44 Z2258 44),Z6571,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3224,(R (R Z7566 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨Z706,Z4910,Z706,Z706⟩,⟨(R Z1525 u26 26),(R (R Z5807 u38 38) u102 102),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R Z2503 u108 108),Z6782,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3738,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z936,Z5141,Z936,Z936⟩,⟨(R Z1922 u102 102),Z6103,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2801 u86 86),Z7072,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z340 79),Z4098,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1167,(R (R (R Z5364 u38 38) u86 86) u102 102),Z1167,Z1167⟩,⟨(R u44 Z2151 44),(R (R Z6374 u24 24) u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3025 63),(R (R Z7410 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R (R Z4742 u38 38) u72 72) u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1400,(R (R Z5676 u38 38) u102 102),Z1400,Z1400⟩,⟨Z2342,Z6659,Z2342,Z2342⟩,⟨(R u127 Z3250 127),Z7758,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z723,(R Z4940 u86 86),Z723,Z723⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5827,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),Z6808,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z972,(R Z5196 u86 86),Z972,Z972⟩,⟨Z2030,Z6154,Z2030,Z2030⟩,⟨(R u127 Z2847 127),Z7131,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4246 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1267 90),(R Z5391 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2183 u108 108),Z6446,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3151 127),(R (R Z7505 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z608,(R Z4834 u72 72),Z608,Z608⟩,⟨(R u90 Z1431 90),(R (R Z5721 u38 38) u102 102),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2371,Z6729,Z2371,Z2371⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z749 79),Z4987,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1657 u88 88),Z5957,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6849,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z791 79),Z5030,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1791,Z6023,Z1791,Z1791⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u124 124),Z6915,(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1031,Z5267,Z1031,Z1031⟩,⟨Z2108,Z6226,Z2108,Z2108⟩,⟨(R u49 Z2932 49),(R (R Z7213 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4478 u38 38) u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1332 90),Z5463,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u44 Z2246 44),Z6535,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3211,(R (R Z7538 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z671,(R Z4886 u72 72),Z671,Z671⟩,⟨Z1499,(R (R Z5795 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6754,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3345⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3666,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z888 u26 26),(R (R Z5086 u86 86) u124 124),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1871,Z6063,Z1871,Z1871⟩,⟨(R u113 Z2743 113),Z6982,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R (R Z4014 u38 38) u72 72) u102 102),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1086,(R Z5323 u86 86),Z1086,Z1086⟩,⟨(R u44 Z2139 44),Z6335,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z2991 u26 26),(R (R Z7314 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z503,Z4659,Z503,Z503⟩,⟨Z1369,Z5625,Z1369,Z1369⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6579,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3228,Z7643,Z3228,Z3228⟩⟩,⟨⟨Z711,(R Z4919 u124 124),Z711,Z711⟩,⟨(R u90 Z1533 90),(R (R Z5811 u38 38) u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2512 49),(R (R Z6793 u24 24) u88 88),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3745,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z948,(R (R Z5157 u38 38) u102 102),Z948,Z948⟩,⟨Z2004,(R (R Z6114 u24 24) u88 88),Z2004,Z2004⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z7085 u24 24) u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z346 79),Z4118,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1177 u88 88),(R Z5370 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2155,(R (R Z6386 u24 24) u88 88),Z2155,Z2155⟩,⟨(R u127 Z3056 127),(R (R Z7490 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4757 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1404,Z5692,Z1404,Z1404⟩,⟨Z2347,Z6695,Z2347,Z2347⟩,⟨(R u127 Z3256 127),Z7839,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4945 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1618,Z5843,Z1618,Z1618⟩,⟨(R u113 Z2538 113),Z6829,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3814,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z991 u24 24),(R Z5201 u86 86),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2038,Z6166,Z2038,Z2038⟩,⟨Z2859,Z7159,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z434 65),(R Z4270 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1316 90),(R Z5397 u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2188 u108 108),Z6455,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3162 127),(R (R Z7513 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4845 u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1445 u124 124),Z5725,(R Z1445 u124 124),(R Z1445 u124 124)⟩,⟨Z2378,Z6733,Z2378,Z2378⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z754 79),(R Z5000 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5970,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2575 113),Z6865,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5039,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1813 u100 100),Z6034,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u124 124),Z6944,(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1063,(R (R Z5282 u38 38) u102 102),Z1063,Z1063⟩,⟨Z2113,Z6271,Z2113,Z2113⟩,⟨(R u113 Z2947 113),Z7251,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u90 Z488 90),Z4530,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1336 90),(R Z5504 u124 124),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6544,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3215,(R (R Z7548 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨Z690,(R Z4894 u72 72),Z690,Z690⟩,⟨Z1504,(R (R Z5799 u38 38) u102 102),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6760,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3697,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z913 u86 86),(R Z5125 u124 124),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1896 u38 38),Z6075,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2753,Z6999,Z2753,Z2753⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z4054,(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1096,(R Z5345 u86 86),Z1096,Z1096⟩,⟨Z2143,(R (R Z6358 u24 24) u88 88),Z2143,Z2143⟩,⟨Z3008,(R (R Z7399 u24 24) u88 88),Z3008,Z3008⟩⟩,⟨⟨Z512,Z4710,Z512,Z512⟩,⟨Z1382,(R Z5648 u124 124),Z1382,Z1382⟩,⟨Z2326,Z6603,Z2326,Z2326⟩,⟨(R u63 Z3237 63),Z7653,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z715,Z4926,Z715,Z715⟩,⟨Z1542,(R (R Z5815 u38 38) u102 102),Z1542,Z1542⟩,⟨(R u113 Z2525 113),(R (R Z6797 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z952,(R (R Z5161 u38 38) u102 102),Z952,Z952⟩,⟨Z2010,Z6123,Z2010,Z2010⟩,⟨(R u63 Z2815 63),(R (R Z7091 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4142,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1235,(R (R (R Z5383 u38 38) u86 86) u102 102),Z1235,Z1235⟩,⟨Z2169,(R (R Z6399 u24 24) u88 88),Z2169,Z2169⟩,⟨(R u127 Z3063 127),(R (R Z7495 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u44 Z580 44),(R (R (R Z4775 u38 38) u72 72) u102 102),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1414,(R Z5703 u124 124),Z1414,Z1414⟩,⟨Z2355,Z6716,Z2355,Z2355⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z739 15),(R Z4951 u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1630 u24 24),Z5853,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2547 49),Z6839,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3528⟩⟩,⟨⟨⟨Z175,Z3826,Z175,Z175⟩,⟨Z999,(R (R Z5213 u38 38) u102 102),Z999,Z999⟩,⟨(R u36 Z2048 36),(R (R Z6179 u24 24) u88 88),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R Z2884 u24 24) u52 52),(R (R Z7188 u24 24) u88 88),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4298 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1320 90),(R Z5404 u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2229,Z6479,Z2229,Z2229⟩,⟨(R u127 Z3166 127),(R (R Z7520 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4857 u72 72) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1465,(R Z5736 u124 124),Z1465,Z1465⟩,⟨Z2386,Z6737,Z2386,Z2386⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z761 15),Z5008,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5987,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),Z6883,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3591⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26119 ok26119)
