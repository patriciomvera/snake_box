import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s39337 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227907) (lf 13288128560) (lf 57349)) (node (lf 1269911) (lf 963862690173468712) (lf 1269911) (lf 1269911)) (node (lf 5973352457) (lf 963883575726948376) (lf 5973352457) (lf 5973352457)) (node (lf 66528037642281) (lf 990873288258060308) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 92368641532038) (lf 3506491) (lf 990895278289190972) (lf 92368641532038)) (node (lf 31338833174537) (lf 981886984287633466) (lf 31338833174537) (lf 31338833174537)) (node (lf 63228026200147) (lf 8265123215508996046876) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175194343) (lf 1098993770618060882) (lf 16175194343) (lf 16175194343))) (node (node (lf 82209907429028706310520840) (lf 3342701) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 7583703081) (lf 819734300642705424) (lf 7583703081) (lf 7583703081)) (node (lf 66526963769369) (lf 8855364992568851546158) (lf 66526963769369) (lf 66526963769369)) (node (lf 7986896951) (lf 846753699786588172) (lf 7986896951) (lf 7986896951))) (node (node (lf 84628054252200188107210760) (lf 1080971122617221136) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103916399648923) (lf 981863889644453904) (lf 103916399648923) (lf 103916399648923)) (node (lf 106390194929471084095537184) (lf 1135020364117213262) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 114852675792889672121417788) (lf 14496235556) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1335431) (lf 3178773) (lf 1044953867785797680) (lf 1335431)) (node (lf 270361) (lf 837765192095219747) (lf 270361) (lf 270361)) (node (lf 14698537163) (lf 1008926169741606936) (lf 14698537163) (lf 14698537163)) (node (lf 1117024664621449384) (lf 129749620613168) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 13624500363) (lf 3162443) (lf 14093533264) (lf 13624500363)) (node (lf 15570641062) (lf 1008919579315667022) (lf 15570641062) (lf 15570641062)) (node (lf 64327403610195) (lf 7600878305864728363048) (lf 64327403610195) (lf 64327403610195)) (node (lf 62129454063665) (lf 74770549080072) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5570207763) (lf 3539321) (lf 5570207763) (lf 5570207763)) (node (lf 8929061901273685835922) (lf 8043483056850111528976) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439179) (lf 9150593962542034059310) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528306077753) (lf 91269397528596) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698111115) (lf 113260637044760) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860061) (lf 9298239956233342550032) (lf 68723570860061) (lf 68723570860061)) (node (lf 942183) (lf 1008923970718318676) (lf 942183) (lf 942183)) (node (lf 9445872513900345000124) (lf 972868784883105830) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10000343173) (lf 3473695) (lf 13288128568) (lf 10000343173)) (node (lf 1466531) (lf 1080959575597105187) (lf 1466531) (lf 1466531)) (node (lf 129757137682572) (lf 8855193845887406506012) (lf 129757137682572) (lf 129757137682572)) (node (lf 15772246187) (lf 1044938474623066172) (lf 15772246187) (lf 15772246187))) (node (node (lf 10537246853) (lf 3277139) (lf 129757942218856) (lf 10537246853)) (node (lf 15906349227) (lf 136352529055828) (lf 15906349227) (lf 15906349227)) (node (lf 103367511432038389123694614) (lf 8855364989270316662824) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986896947) (lf 972852292208689160) (lf 7986896947) (lf 7986896947))) (node (node (lf 46731190542357) (lf 3539327) (lf 46731190542357) (lf 46731190542357)) (node (lf 30239992635415) (lf 6715398548333900709904) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605909) (lf 1080963973643927606) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153058410315284712) (lf 120956211920916) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121508719730843) (lf 878294296783290396) (lf 121508719730843) (lf 121508719730843)) (node (lf 1441184869865881632) (lf 837761893560287256) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1990819) (lf 9298140915524447191126) (lf 1990819) (lf 1990819)) (node (lf 2105591) (lf 11408900138) (lf 2105591) (lf 2105591)))) (node (node (node (lf 7305658333200028598407) (lf 3359023) (lf 990907372917112888) (lf 7305658333200028598407)) (node (lf 127005875314855) (lf 963877534855512118) (lf 127005875314855) (lf 127005875314855)) (node (lf 1071978770998018190) (lf 9297978754052024352796) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175177957) (lf 14967079004) (lf 16175177957) (lf 16175177957))) (node (node (lf 13892706443) (lf 3342685) (lf 13892706443) (lf 13892706443)) (node (lf 11142328842871013457934) (lf 1117012565295038554) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 66526426882133) (lf 9150666016837537234984) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306045013) (lf 115457848393736) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12282159239) (lf 878297594512916496) (lf 12282159239) (lf 12282159239)) (node (lf 8120639543) (lf 9150404794865009737744) (lf 8120639543) (lf 8120639543)) (node (lf 139103322218653) (lf 1008908577555513402) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846250203) (lf 5369102372) (lf 16846250203) (lf 16846250203))) (node (node (lf 270363) (lf 1008913529384468508) (lf 270363) (lf 270363)) (node (lf 5839052807) (lf 1116988373152940056) (lf 5839052807) (lf 5839052807)) (node (lf 7986798663) (lf 1564767) (lf 7986798663) (lf 7986798663)) (node (lf 8658034801) (lf 846774590507466800) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 548869) (lf 3326211) (lf 14496235568) (lf 548869)) (node (lf 1237135) (lf 1008898686447255592) (lf 1237135) (lf 1237135)) (node (lf 1477237857751449608) (lf 1117005965339246616) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 136905372803303) (lf 12819152934) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1812045835) (lf 3408193) (lf 13288210502) (lf 1812045835)) (node (lf 26940786647049) (lf 1080966176089964602) (lf 26940786647049) (lf 26940786647049)) (node (lf 102158438002440724053245970) (lf 8855446047466539712540) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040943791) (lf 1062977062656868447) (lf 16040943791) (lf 16040943791))) (node (node (lf 79724190736521) (lf 3457393) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 963849490866044944) (lf 1466419) (lf 1466419)) (node (lf 15034163414) (lf 981880382318870574) (lf 15034163414) (lf 15034163414)) (node (lf 16712130803) (lf 108861046964236) (lf 16712130803) (lf 16712130803))) (node (node (lf 3959660571) (lf 1135014318145765392) (lf 3959660571) (lf 3959660571)) (node (lf 102816351084699) (lf 1134986279256752144) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890961569) (lf 9150548944137946316878) (lf 123709890961569) (lf 123709890961569)) (node (lf 139105067245789) (lf 16375513124) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1597579) (lf 3408153) (lf 1099008059235991600) (lf 1597579)) (node (lf 794657) (lf 927837191689322542) (lf 794657) (lf 794657)) (node (lf 14698504331) (lf 1080987063388209176) (lf 14698504331) (lf 14698504331)) (node (lf 7315742763) (lf 1044932977064927282) (lf 7315742763) (lf 7315742763))) (node (node (lf 1206980094371930122) (lf 3293515) (lf 15838576720) (lf 1206980094371930122)) (node (lf 1400875) (lf 1135020366734786638) (lf 1400875) (lf 1400875)) (node (lf 64327135158293) (lf 8855256902879259574312) (lf 64327135158293) (lf 64327135158293)) (node (lf 111225898279995991730552880) (lf 1044909887320260616) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12013707411) (lf 3391869) (lf 12013707411) (lf 12013707411)) (node (lf 16443220117) (lf 9297861653864642740240) (lf 16443220117) (lf 16443220117)) (node (lf 121510733373595) (lf 9298276001523035996206) (lf 121510733373595) (lf 121510733373595)) (node (lf 113643749955258445950943288) (lf 846758097833099284) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 33537050976269) (lf 117658683621400) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091067) (lf 819740897712504856) (lf 16980091067) (lf 16980091067)) (node (lf 1925349) (lf 1080983764853276756) (lf 1925349) (lf 1925349)) (node (lf 1056891) (lf 1044926379994841126) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2617319431) (lf 3195173) (lf 14496235576) (lf 2617319431)) (node (lf 10773348921001831055364) (lf 1116988373152940067) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535523139655) (lf 6862972507520915324956) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930661) (lf 13556768842) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1140973579) (lf 3490133) (lf 1098987168514834502) (lf 1140973579)) (node (lf 15839232170) (lf 1008923977362178134) (lf 15839232170) (lf 15839232170)) (node (lf 135804250415303) (lf 1008898681950863400) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662547) (lf 846751500763332616) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981046450943836164) (lf 119857706909763) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11437512781245968695318) (lf 7895990169053459496976) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 53332555767837) (lf 8855401025763917086774) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153058410180968664) (lf 972858889278717972) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 103914654638221) (lf 878301993364799516) (lf 103914654638221) (lf 103914654638221)) (node (lf 1597507) (lf 1008898681950502936) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 9298239994716249522262) (lf 7852597349) (lf 7852597349)) (node (lf 2056439) (lf 93463857528874) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1677795333) (lf 3244337) (lf 1062970465587003448) (lf 1677795333)) (node (lf 8486322024707362447522) (lf 1008913531129298998) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5436465169) (lf 7896134290838605381660) (lf 5436465169) (lf 5436465169)) (node (lf 1974509) (lf 15838576735) (lf 1974509) (lf 1974509))) (node (node (lf 7600842263877932630150) (lf 3440993) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403384971431) (lf 1080987066810892384) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332287348761) (lf 819750795330633774) (lf 53332287348761) (lf 53332287348761)) (node (lf 139104933028083) (lf 129751499767816) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 48929945346069) (lf 878304191582781456) (lf 48929945346069) (lf 48929945346069)) (node (lf 8120639529) (lf 8264979093723850162192) (lf 8120639529) (lf 8120639529)) (node (lf 794719) (lf 8265105217603160948794) (lf 794719) (lf 794719)) (node (lf 2072701) (lf 134148203610148) (lf 2072701) (lf 2072701))) (node (node (lf 221207) (lf 1134996726765027356) (lf 221207) (lf 221207)) (node (lf 1035945575865442498) (lf 100061195714584) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638257863) (lf 12818907144) (lf 15638257863) (lf 15638257863)) (node (lf 1056881) (lf 103358120001584) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 16375513136) (lf 77978150488493595035746308)) (node (lf 1826959) (lf 1116985074618007587) (lf 1826959) (lf 1826959)) (node (lf 1663051) (lf 123151745450008) (lf 1663051) (lf 1663051)) (node (lf 132506789388457) (lf 972870984376451114) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2885902347) (lf 3522881) (lf 127556637229126) (lf 2885902347)) (node (lf 57727112224777) (lf 1135014320964337722) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410953375891) (lf 6862972514117985091624) (lf 120410953375891) (lf 120410953375891)) (node (lf 8855513644349823500462) (lf 7969624018563054534664) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 79724123619464) (lf 3178869) (lf 79724123619464) (lf 79724123619464)) (node (lf 12550856883) (lf 1116971880478343184) (lf 12550856883) (lf 12550856883)) (node (lf 16644833497) (lf 1135002771931168814) (lf 16644833497) (lf 16644833497)) (node (lf 16577880279) (lf 127552744914956) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107389979) (lf 107213658325016) (lf 6107389979) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 8265123208911926280208) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1013431976714764448) (lf 9298140911126400680014) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 141304224719069) (lf 1098997064119549988) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1089541) (lf 3522841) (lf 118759201898546) (lf 1089541)) (node (lf 123156108116112) (lf 107214061338670) (lf 123156108116112) (lf 123156108116112)) (node (lf 8634058124478159274122) (lf 1135039055815114776) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040960235) (lf 118760074313784) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731940491) (lf 3457359) (lf 127557442535506) (lf 9731940491)) (node (lf 11745452171) (lf 119857706909780) (lf 11745452171) (lf 11745452171)) (node (lf 64327672045589) (lf 8043618178033072422952) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153054011731837160) (lf 93467615510536) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12013756563) (lf 3506557) (lf 12013756563) (lf 12013756563)) (node (lf 16376021140) (lf 7600815242275805528080) (lf 16376021140) (lf 16376021140)) (node (lf 8191345281055680184474) (lf 8855274924974350483510) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 113643749955257345633878072) (lf 990873288056438804) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85837127537679366701088780) (lf 123156241842200) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 2072765) (lf 963856087935844376) (lf 2072765) (lf 2072765)) (node (lf 1925351) (lf 1117015860944044116) (lf 1925351) (lf 1925351)) (node (lf 1007735) (lf 11140726822) (lf 1007735) (lf 1007735)))) (node (node (node (lf 10134560903) (lf 3326245) (lf 16375513144) (lf 10134560903)) (node (lf 88858040197222780681601030) (lf 1135002774548742190) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100949364644900102929465358) (lf 8264925057125391384604) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1639378441399517284) (lf 14094426194) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 5301723147) (lf 3424599) (lf 990910671452045392) (lf 5301723147)) (node (lf 15839232140) (lf 1135024764781297750) (lf 15839232140) (lf 15839232140)) (node (lf 9076798002144061571270) (lf 8265105207707556298792) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846315731) (lf 972852292208754696) (lf 16846315731) (lf 16846315731))) (node (node (lf 85771907383428) (lf 89619861536784) (lf 85771907383428) (lf 85771907383428)) (node (lf 135801968320663) (lf 9150368766067990708240) (lf 135801968320663) (lf 135801968320663)) (node (lf 12839366271999406669852) (lf 9150566945342316298294) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8389615675) (lf 11140382756) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730837) (lf 927848736091652124) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630403) (lf 819750793317302296) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 9150666044325327929434) (lf 7852564517) (lf 7852564517)) (node (lf 1958111) (lf 11409162282) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2751668233) (lf 3326259) (lf 108864268189756) (lf 2751668233)) (node (lf 1384489) (lf 1135007172595253302) (lf 1384489) (lf 1384489)) (node (lf 7584096337) (lf 9150512887853136592924) (lf 7584096337) (lf 7584096337)) (node (lf 2072813) (lf 990900776048754758) (lf 2072813) (lf 2072813))) (node (node (lf 26939175837705) (lf 3539297) (lf 26939175837705) (lf 26939175837705)) (node (lf 1071961176664227982) (lf 1117024662070427760) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510288981) (lf 9297978763947629002798) (lf 6510288981) (lf 6510288981)) (node (lf 16980582645) (lf 972852292208951304) (lf 16980582645) (lf 16980582645))) (node (node (lf 48929945329673) (lf 107212048072720) (lf 48929945329673) (lf 48929945329673)) (node (lf 33539064487979) (lf 927820693713305616) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843423) (lf 8855446063959214129210) (lf 1843423) (lf 1843423)) (node (lf 70926889558125) (lf 118753161838628) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 778263) (lf 783718698635870248) (lf 778263) (lf 778263)) (node (lf 8486466157489704943750) (lf 1116992771199516696) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 12818939916) (lf 16577781959) (lf 16577781959)) (node (lf 17249050849) (lf 118753161838640) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1335429) (lf 3375377) (lf 127550328799280) (lf 1335429)) (node (lf 2214830097) (lf 1134999476013858856) (lf 2214830097) (lf 2214830097)) (node (lf 12175256455500754599946) (lf 981902372551442456) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9150666052579048063144) (lf 778288) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11476770955) (lf 3375433) (lf 115462277578826) (lf 11476770955)) (node (lf 57728185999369) (lf 963883583041880142) (lf 57728185999369) (lf 57728185999369)) (node (lf 1089988771729391762) (lf 8264925063722461151272) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 62129722695761) (lf 81372987424776) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1204243) (lf 3408249) (lf 1204243) (lf 1204243)) (node (lf 16308986035) (lf 6715317483540607893520) (lf 16308986035) (lf 16308986035)) (node (lf 51133398212635) (lf 8265123225404600696878) (lf 51133398212635) (lf 51133398212635)) (node (lf 16577650871) (lf 8117540246923703418892) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698127515) (lf 107214061027352) (lf 14698127515) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 8855446040869469945872) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 9150666037728258162766) (lf 843877) (lf 843877)) (node (lf 139104664527037) (lf 91263223595046) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1409392645) (lf 3522845) (lf 990895278289027128) (lf 1409392645)) (node (lf 352291) (lf 1008901980485435427) (lf 352291) (lf 352291)) (node (lf 15906611341) (lf 7600815248872875294748) (lf 15906611341) (lf 15906611341)) (node (lf 16040943819) (lf 127550328922168) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731940485) (lf 3293521) (lf 127557845188696) (lf 9731940485)) (node (lf 15771984011) (lf 123151745450051) (lf 15771984011) (lf 15771984011)) (node (lf 65426781003799) (lf 9297996775047603634216) (lf 65426781003799) (lf 65426781003799)) (node (lf 140753663525096) (lf 9127198728) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1220629) (lf 3408255) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 8264898028930557345808) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 8855364996966898057270) (lf 1810525) (lf 1810525)) (node (lf 141303956283625) (lf 111060607123476) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85837127663781805736230924) (lf 136352529055768) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564847) (lf 1116978477548142616) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 1135043453861691476) (lf 1990891) (lf 1990891)) (node (lf 974943) (lf 134151559610406) (lf 974943) (lf 974943)))) (node (node (node (lf 13355835527) (lf 3162411) (lf 118753162035256) (lf 13355835527)) (node (lf 100617059377319) (lf 927841589735833654) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532684431) (lf 819740899725983772) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175177963) (lf 14496292952) (lf 16175177963) (lf 16175177963))) (node (node (lf 9731956871) (lf 3473755) (lf 1099008059235991632) (lf 9731956871)) (node (lf 61026184060971) (lf 1080983764853276707) (lf 61026184060971) (lf 61026184060971)) (node (lf 9076798001593970114710) (lf 9150566937645734903848) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007157) (lf 8117414143935113560072) (lf 2007157) (lf 2007157))) (node (node (lf 5838659591) (lf 878287698908119056) (lf 5838659591) (lf 5838659591)) (node (lf 1107989974220062870) (lf 819734302656217104) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16980353243) (lf 9298239977124063477814) (lf 16980353243) (lf 16980353243)) (node (lf 16980599003) (lf 93463857414180) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117414157133615939732) (lf 963877533110681628) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5839118407) (lf 963865983540641816) (lf 5839118407) (lf 5839118407)) (node (lf 134156258181349) (lf 9298240000213807661152) (lf 134156258181349) (lf 134156258181349)) (node (lf 8658067577) (lf 134151828045866) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 756683911430455428) (lf 3277113) (lf 127555966140476) (lf 756683911430455428)) (node (lf 57727112241189) (lf 102265520816186) (lf 57727112241189) (lf 57727112241189)) (node (lf 12396716473473078771728) (lf 1116978477548601372) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7449927759) (lf 134155384815696) (lf 7449927759) (lf 7449927759))) (node (node (lf 26940249612297) (lf 3211625) (lf 26940249612297) (lf 26940249612297)) (node (lf 3288719377) (lf 1135043458626453624) (lf 3288719377) (lf 3288719377)) (node (lf 5973385241) (lf 9150422825756193669166) (lf 5973385241) (lf 5973385241)) (node (lf 2023543) (lf 9395535884) (lf 2023543) (lf 2023543))) (node (node (lf 84626873552489231146975240) (lf 981891930814890000) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11585104750433446281258) (lf 8855364976076177129488) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1843297) (lf 981897974504915022) (lf 1843297) (lf 1843297)) (node (lf 68726792364093) (lf 1044938474622779428) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319063) (lf 837761900606865448) (lf 1319063) (lf 1319063)) (node (lf 7047159879) (lf 981886979388424216) (lf 7047159879) (lf 7047159879)) (node (lf 1908841) (lf 12819005460) (lf 1908841) (lf 1908841)) (node (lf 1157563659344281824) (lf 972880879511109680) (lf 1157563659344281824) (lf 1157563659344281824)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 13556596784) (lf 90117)) (node (lf 1269903) (lf 963877533915988008) (lf 1269903) (lf 1269903)) (node (lf 7047094281) (lf 981897974504865816) (lf 7047094281) (lf 7047094281)) (node (lf 7584161833) (lf 1044916484390510612) (lf 7584161833) (lf 7584161833))) (node (node (lf 92368641532036) (lf 3522875) (lf 1062952873400860732) (lf 92368641532036)) (node (lf 57728185999399) (lf 981891933633462330) (lf 57728185999399) (lf 57728185999399)) (node (lf 63227623530515) (lf 8855419025868775440412) (lf 63227623530515) (lf 63227623530515)) (node (lf 16175194319) (lf 990910671653404760) (lf 16175194319) (lf 16175194319))) (node (node (lf 82209907429036952849072140) (lf 3285391) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 62125695639569) (lf 837748699420622864) (lf 62125695639569) (lf 62125695639569)) (node (lf 8120901657) (lf 9150512897748741242926) (lf 8120901657) (lf 8120901657)) (node (lf 7986798679) (lf 9395699724) (lf 7986798679) (lf 7986798679))) (node (node (lf 84628054252200188107194376) (lf 1116982327450206224) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001394393267) (lf 1008885487811330064) (lf 138001394393267) (lf 138001394393267)) (node (lf 106390194929471084095471648) (lf 8043744299713359953998) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 114852565098911132447113276) (lf 14764703780) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1597575) (lf 3277077) (lf 1098997064119550000) (lf 1597575)) (node (lf 6509830169) (lf 837765199141748782) (lf 6509830169) (lf 6509830169)) (node (lf 15772278987) (lf 1080983764853276696) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 12819251250) (lf 1925227) (lf 1925227))) (node (node (lf 7453250302387237781643) (lf 3195211) (lf 14496235600) (lf 7453250302387237781643)) (node (lf 127554691580040) (lf 1080977171206242382) (lf 127554691580040) (lf 127554691580040)) (node (lf 48933972369429) (lf 819747496795750440) (lf 48933972369429) (lf 48933972369429)) (node (lf 111225898279995991999184976) (lf 846751500763168776) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5570453523) (lf 3187075) (lf 5570453523) (lf 5570453523)) (node (lf 12685041813) (lf 8264843985735028801552) (lf 12685041813) (lf 12685041813)) (node (lf 138003542139091) (lf 9298167915131978907694) (lf 138003542139091) (lf 138003542139091)) (node (lf 66528305946681) (lf 81367618945044) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698373275) (lf 113262784528408) (lf 14698373275) (lf 14698373275)) (node (lf 8389107741) (lf 9298275985030361579536) (lf 8389107741) (lf 8389107741)) (node (lf 942187) (lf 1080981565829988436) (lf 942187) (lf 942187)) (node (lf 9445872513899808129212) (lf 1044926379994775590) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 10000375941) (lf 3490079) (lf 13556596792) (lf 10000375941)) (node (lf 1315073083908046852) (lf 1080959579020197934) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 129757137682572) (lf 9150341751067296202780) (lf 129757137682572) (lf 129757137682572)) (node (lf 9224444023324234301610) (lf 13289119814) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155205) (lf 3293523) (lf 134155988795496) (lf 1155205)) (node (lf 15906201741) (lf 138551552344148) (lf 15906201741) (lf 15906201741)) (node (lf 119311441748167) (lf 9150512894450206359592) (lf 119311441748167) (lf 119311441748167)) (node (lf 7718199347) (lf 1044909887320358920) (lf 7718199347) (lf 7718199347))) (node (node (lf 46730922074117) (lf 95668450910254) (lf 46730922074117) (lf 46730922074117)) (node (lf 65424633258023) (lf 6862972500923845558288) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398294557) (lf 1116992771199762486) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153058410315284696) (lf 127553281785876) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 88521223348365) (lf 783715955829489692) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441222253529727008) (lf 927833887449874456) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 8929278100447367282850) (lf 8855446079352376918102) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105583) (lf 93463857463338) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1122313) (lf 3440943) (lf 1044953867785797688) (lf 1122313)) (node (lf 100617059360903) (lf 981884785264377910) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092016033906830) (lf 837755298235498524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177957) (lf 15570821224) (lf 16175177957) (lf 16175177957))) (node (node (lf 11745222791) (lf 3318163) (lf 11745222791) (lf 11745222791)) (node (lf 11142328842871013425166) (lf 1117012567442522202) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 48934106603545) (lf 9298239969427482083368) (lf 48934106603545) (lf 48934106603545)) (node (lf 13724936103172250681444) (lf 118756383326216) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14429642887) (lf 819744752043212816) (lf 14429642887) (lf 14429642887)) (node (lf 31339772715033) (lf 9297978747454954586128) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980353181) (lf 1080966172667183162) (lf 16980353181) (lf 16980353181)) (node (lf 16846250171) (lf 118753161773092) (lf 16846250171) (lf 16846250171))) (node (node (lf 270359) (lf 1080953531236483100) (lf 270359) (lf 270359)) (node (lf 98531217821735768159698950) (lf 1135002771930857496) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6912794663) (lf 115461539487826) (lf 6912794663) (lf 6912794663)) (node (lf 8658034785) (lf 11945787440) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 90119) (lf 3211529) (lf 14764703792) (lf 90119)) (node (lf 1564823) (lf 1008913530189774888) (lf 1564823) (lf 1564823)) (node (lf 1477237858288320520) (lf 1135020364117164056) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 132506789404841) (lf 11140849702) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2885787659) (lf 3440961) (lf 115462009143366) (lf 2885787659)) (node (lf 57727649128485) (lf 1080971125435793466) (lf 57727649128485) (lf 57727649128485)) (node (lf 102158438020455122562727954) (lf 9298167905236374257692) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040911055) (lf 630578717843881992) (lf 16040911055) (lf 16040911055))) (node (node (lf 88520417976457) (lf 3482023) (lf 88520417976457) (lf 88520417976457)) (node (lf 32439284424723) (lf 981863889643962384) (lf 32439284424723) (lf 32439284424723)) (node (lf 136354476007638) (lf 1008901980485746734) (lf 136354476007638) (lf 136354476007638)) (node (lf 16712130791) (lf 9395896332) (lf 16712130791) (lf 16712130791))) (node (node (lf 6107144219) (lf 89620666875928) (lf 6107144219) (lf 6107144219)) (node (lf 138001260109995) (lf 8043744265628499492880) (lf 138001260109995) (lf 138001260109995)) (node (lf 141302345474209) (lf 9298122896727891165262) (lf 141302345474209) (lf 141302345474209)) (node (lf 139105067245757) (lf 118753162035236) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1335443) (lf 3424537) (lf 11945836594) (lf 1335443)) (node (lf 10805813393) (lf 927848737299611694) (lf 10805813393) (lf 10805813393)) (node (lf 129207314800843) (lf 1117015860944044056) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960523) (lf 1564728) (lf 7449960523) (lf 7449960523))) (node (node (lf 1206980094170578948) (lf 3342667) (lf 16375513168) (lf 1206980094170578948)) (node (lf 10994736874783047434250) (lf 1135020368882270286) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 64327672078421) (lf 9150404808059149271080) (lf 64327672078421) (lf 64327672078421)) (node (lf 132507192107241) (lf 747672308155727880) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161191059) (lf 3416479) (lf 14161191059) (lf 14161191059)) (node (lf 12617924756) (lf 6420223621556246741008) (lf 12617924756) (lf 12617924756)) (node (lf 138003542139035) (lf 837769591886659638) (lf 138003542139035) (lf 138003542139035)) (node (lf 113643749955258445950812216) (lf 9932570644) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51129237020685) (lf 117660831105048) (lf 51129237020685) (lf 51129237020685)) (node (lf 12685107357) (lf 837755296490422296) (lf 12685107357) (lf 12685107357)) (node (lf 1990885) (lf 1117012562409111636) (lf 1990885) (lf 1990885)) (node (lf 1056887) (lf 1062940778772758566) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4764803079) (lf 3227941) (lf 14764703800) (lf 4764803079)) (node (lf 1315106069256880132) (lf 1116988376039227438) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 61028331806795) (lf 7600842270470639566876) (lf 61028331806795) (lf 61028331806795)) (node (lf 13429788193594314408036) (lf 1564752) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1140973575) (lf 3539285) (lf 8117540278809540624454) (lf 1140973575)) (node (lf 15839084684) (lf 1080981569252753494) (lf 15839084684) (lf 15839084684)) (node (lf 119311441649815) (lf 1080956277062533160) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662515) (lf 9127264264) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981046451145187332) (lf 123158389325859) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11437512781245968597014) (lf 8043564121643404345360) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 68725987057693) (lf 9298122883533751631926) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056315) (lf 8117540251321749930004) (lf 2056315) (lf 2056315))) (node (node (lf 121508719763613) (lf 837759151358033948) (lf 121508719763613) (lf 121508719763613)) (node (lf 581699) (lf 1080956277062172696) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 8855446081551400173658) (lf 7047258149) (lf 7047258149)) (node (lf 2056431) (lf 972870983906426922) (lf 2056431) (lf 2056431)))) (node (node (node (lf 22541666230281) (lf 3326257) (lf 1098999263142838328) (lf 22541666230281)) (node (lf 8486285992611741450374) (lf 1080963977066709046) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62128917192783) (lf 8043708243428550230044) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484325) (lf 16376127604) (lf 16980484325) (lf 16980484325))) (node (node (lf 1187857) (lf 3473761) (lf 1187857) (lf 1187857)) (node (lf 855780147877691534) (lf 1080987068958376032) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8120901719) (lf 8264961095818015064110) (lf 8120901719) (lf 8120901719)) (node (lf 16712114419) (lf 134149546344456) (lf 16712114419) (lf 16712114419))) (node (node (lf 31337759301641) (lf 927831143100301328) (lf 31337759301641) (lf 31337759301641)) (node (lf 8120639513) (lf 8855274904083629555728) (lf 8120639513) (lf 8120639513)) (node (lf 778331) (lf 8265123232001670463546) (lf 778331) (lf 778331)) (node (lf 68727732084845) (lf 103358120001572) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 221199) (lf 1135014318951071772) (lf 221199) (lf 221199)) (node (lf 963883583311200390) (lf 981884780365135896) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638257831) (lf 9127583752) (lf 15638257831) (lf 15638257831)) (node (lf 1056865) (lf 458800) (lf 1056865) (lf 1056865))))) (node (node (node (node (lf 1106053) (lf 3260685) (lf 972886377069330480) (lf 1106053)) (node (lf 8191210140627507527822) (lf 1116985077504344104) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 58829979639883) (lf 131948912214040) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835899561) (lf 1044928579018416170) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5033517067) (lf 3547567) (lf 129755660517446) (lf 5033517067)) (node (lf 31339370061833) (lf 113260637093966) (lf 31339370061833) (lf 31339370061833)) (node (lf 133605092909203) (lf 7600842277067709333544) (lf 133605092909203) (lf 133605092909203)) (node (lf 1974385) (lf 666607514057605128) (lf 1974385) (lf 1974385))) (node (node (lf 87970662170764) (lf 3277173) (lf 87970662170764) (lf 87970662170764)) (node (lf 12282388627) (lf 1134986279256260624) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 8043744282121173909550) (lf 1794139) (lf 1794139)) (node (lf 16577880247) (lf 129751768203276) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361555) (lf 95660598911000) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 8855419019271705673744) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9445746397716005191840) (lf 8855446074954330406990) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 141304224719037) (lf 1099005860212703268) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 872488965) (lf 3375389) (lf 12616958008) (lf 872488965)) (node (lf 1335331) (lf 963877534318641198) (lf 1335331) (lf 1335331)) (node (lf 15906611403) (lf 1135043453861691416) (lf 15906611403) (lf 15906611403)) (node (lf 16846266603) (lf 118753631862840) (lf 16846266603) (lf 16846266603))) (node (node (lf 10537246859) (lf 3490127) (lf 129756465823826) (lf 10537246859)) (node (lf 15772016811) (lf 119859854393428) (lf 15772016811) (lf 15772016811)) (node (lf 12544308438262711230546) (lf 8264979106917989695528) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 132507124990184) (lf 801715503818473480) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14161240211) (lf 3539325) (lf 14161240211) (lf 14161240211)) (node (lf 134153036513428) (lf 756683907872915472) (lf 134153036513428) (lf 134153036513428)) (node (lf 9224371956933029675162) (lf 9150422830154240180278) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775554793) (lf 103364025614356) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85837127663781805736280084) (lf 123158389325848) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091037) (lf 981870486713761816) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 1135030259721961556) (lf 1990887) (lf 1990887)) (node (lf 1007727) (lf 115459861659686) (lf 1007727) (lf 1007727)))) (node (node (node (lf 11208302727) (lf 3162407) (lf 108857020432440) (lf 11208302727)) (node (lf 88859811120685952419553314) (lf 1135014320159031342) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 100949364644900102929432590) (lf 8855220867485170778140) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1639378441600868452) (lf 14093639762) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 5301723143) (lf 3490135) (lf 1062968266563715152) (lf 5301723143)) (node (lf 1433647) (lf 1135024766928781398) (lf 1433647) (lf 1433647)) (node (lf 8191327264458147414166) (lf 8855401018067335692328) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846315699) (lf 1044909887320424456) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 79169333690384) (lf 1237015) (lf 1237015)) (node (lf 855784546461073558) (lf 9297942718657935556624) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305051) (lf 8855446061760190873654) (lf 15101305051) (lf 15101305051)) (node (lf 8255135803) (lf 91264834125860) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719730829) (lf 89620667334684) (lf 121508719730829) (lf 121508719730829)) (node (lf 1663171) (lf 837765192095219736) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 9298239996915272777818) (lf 15906709733) (lf 15906709733)) (node (lf 1958079) (lf 118758665027626) (lf 1958079) (lf 1958079)))) (node (node (node (lf 79790579942186610048679940) (lf 3359031) (lf 12617121852) (lf 79790579942186610048679940)) (node (lf 26940786663461) (lf 1135014320695902262) (lf 26940786663461) (lf 26940786663461)) (node (lf 6510223377) (lf 981870486714220572) (lf 6510223377) (lf 6510223377)) (node (lf 1957999) (lf 972888576562495562) (lf 1957999) (lf 1957999))) (node (node (lf 44531361882121) (lf 3162467) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781505959233624260750) (lf 1135039058432458864) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 66526963769429) (lf 837765193840148526) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712114405) (lf 8117540244724680163336) (lf 16712114405) (lf 16712114405))) (node (node (lf 48932092846101) (lf 963859940119330832) (lf 48932092846101) (lf 48932092846101)) (node (lf 32439015923739) (lf 7896134284241535614992) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827035) (lf 9298167921729048674362) (lf 1827035) (lf 1827035)) (node (lf 68727329366109) (lf 120952453529636) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 778255) (lf 878297596123529256) (lf 778255) (lf 778255)) (node (lf 5973352519) (lf 1135007169977434136) (lf 5973352519) (lf 5973352519)) (node (lf 16577781927) (lf 9396019212) (lf 16577781927) (lf 16577781927)) (node (lf 17249018097) (lf 120952453529648) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1597573) (lf 3457297) (lf 129749620490288) (lf 1597573)) (node (lf 270365) (lf 1135014319756378152) (lf 270365) (lf 270365)) (node (lf 12175328513094792527882) (lf 1008923970718318616) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1080992019110461608) (lf 111057050353712) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624254603) (lf 3424585) (lf 118760812511306) (lf 13624254603)) (node (lf 89464347826477860678582280) (lf 981897979403911246) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1089990970752647314) (lf 8855220874082240544808) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 62129722695729) (lf 666607517010395144) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1543675923) (lf 3424633) (lf 1543675923) (lf 1543675923)) (node (lf 16308920467) (lf 6862891436130552741904) (lf 16308920467) (lf 16308920467)) (node (lf 50033349713947) (lf 8855419035764380090414) (lf 50033349713947) (lf 50033349713947)) (node (lf 2039929) (lf 81367618846740) (lf 2039929) (lf 2039929))) (node (node (lf 12550627475) (lf 107214597963800) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 9150593946049359642640) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 9298239990318203011150) (lf 876645) (lf 876645)) (node (lf 139104127525053) (lf 846767993437683750) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 2483134469) (lf 3359007) (lf 1044938474622779448) (lf 2483134469)) (node (lf 417827) (lf 1008901984982138926) (lf 417827) (lf 417827)) (node (lf 15839494346) (lf 756690504942682140) (lf 15839494346) (lf 15839494346)) (node (lf 16040943787) (lf 12819333180) (lf 16040943787) (lf 16040943787))) (node (node (lf 10537279629) (lf 3162451) (lf 129756868477016) (lf 10537279629)) (node (lf 102816082649227) (lf 123158389325908) (lf 102816082649227) (lf 102816082649227)) (node (lf 103366625961301253300994070) (lf 7896134297435675148328) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1990771) (lf 891787497708060680) (lf 1990771) (lf 1990771))) (node (node (lf 15944596496403) (lf 3441023) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772796951) (lf 8855193839290336739344) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332555817045) (lf 9150512902146787754038) (lf 53332555817045) (lf 53332555817045)) (node (lf 141303956283609) (lf 9932767252) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 86322065875085) (lf 138549404860440) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094107697) (lf 1134992876326060056) (lf 4094107697) (lf 4094107697)) (node (lf 1925315) (lf 8265123247394833252438) (lf 1925315) (lf 1925315)) (node (lf 909407) (lf 1044926379995037734) (lf 909407) (lf 909407)))) (node (node (node (lf 11208417415) (lf 3195179) (lf 127550328799288) (lf 11208417415)) (node (lf 96218610196615) (lf 927848737836482614) (lf 96218610196615) (lf 96218610196615)) (node (lf 1071978770998051014) (lf 7896026204447548293148) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980484331) (lf 14967046232) (lf 16980484331) (lf 16980484331))) (node (node (lf 11745239183) (lf 3490139) (lf 8707854113463434182744) (lf 11745239183)) (node (lf 61026049810471) (lf 1080983768276009050) (lf 61026049810471) (lf 61026049810471)) (node (lf 1777753) (lf 8855446054063609479208) (lf 1777753) (lf 1777753)) (node (lf 68727329415253) (lf 8560136001704948105224) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5838921751) (lf 756694357259911184) (lf 5838921751) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 8043600150440423374864) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853149) (lf 927843783457488954) (lf 14832853149) (lf 14832853149)) (node (lf 16980598971) (lf 3758489636) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117414157133615939724) (lf 981874339434151964) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 6912860231) (lf 981880382318559256) (lf 6912860231) (lf 6912860231)) (node (lf 1892455) (lf 9298276037806919712880) (lf 1892455) (lf 1892455)) (node (lf 8658067569) (lf 7969903260431649685546) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 79174032212100) (lf 3359035) (lf 129754989428796) (lf 79174032212100)) (node (lf 31339370061863) (lf 107214866645050) (lf 31339370061863) (lf 31339370061863)) (node (lf 1728595) (lf 1134992876326518812) (lf 1728595) (lf 1728595)) (node (lf 7449927727) (lf 972892974609006674) (lf 7449927727) (lf 7449927727))) (node (node (lf 44533509398537) (lf 3178861) (lf 44533509398537) (lf 44533509398537)) (node (lf 7583703087) (lf 702640708586242064) (lf 7583703087) (lf 7583703087)) (node (lf 66526426865689) (lf 9297996778346138517550) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121147479) (lf 76969572433932) (lf 8121147479) (lf 8121147479))) (node (node (lf 84628054144109948558278664) (lf 1008895936393117712) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11585104750433446281242) (lf 9150512881256066826256) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 53332555800657) (lf 1008919572671791182) (lf 53332555800657) (lf 53332555800657)) (node (lf 114852675792889672658419804) (lf 13288128548) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319055) (lf 878304193193394216) (lf 1319055) (lf 1319055)) (node (lf 5973270537) (lf 1080966172666970136) (lf 5973270537) (lf 5973270537)) (node (lf 8121032807) (lf 9932890132) (lf 8121032807) (lf 8121032807)) (node (lf 3162371) (lf 990895278289027120) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155653) (lf 3293443) (lf 655408) (lf 155653)) (node (lf 1564827) (lf 981877088682983464) (lf 1564827) (lf 1564827)) (node (lf 7047159817) (lf 1008919572671741976) (lf 7047159817) (lf 7047159817)) (node (lf 8121032745) (lf 1564708) (lf 8121032745) (lf 8121032745))) (node (node (lf 1138699) (lf 3350935) (lf 1098981670956695612) (lf 1138699)) (node (lf 57727112241161) (lf 1008908582051905594) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438020456222141603906) (lf 9150566931048665137180) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194287) (lf 1044953867785855064) (lf 16175194287) (lf 16175194287))) (node (node (lf 82209907429036952849072136) (lf 3375473) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7583703057) (lf 927820693310210064) (lf 7583703057) (lf 7583703057)) (node (lf 136904298930391) (lf 9298086850338686091310) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986798647) (lf 76971183112204) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 1116999919636250640) (lf 1269787) (lf 1269787)) (node (lf 138001394393259) (lf 1080943082922999824) (lf 138001394393259) (lf 138001394393259)) (node (lf 106390194929471083827036192) (lf 8265105228598277226574) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 114852675792886373586534460) (lf 15570108452) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1204363) (lf 3293461) (lf 1062970465587003440) (lf 1204363)) (node (lf 270353) (lf 837765192699297838) (lf 270353) (lf 270353)) (node (lf 13893197963) (lf 1117012562409111576) (lf 13893197963) (lf 13893197963)) (node (lf 8255283307) (lf 11946156082) (lf 8255283307) (lf 8255283307))) (node (node (lf 1155085) (lf 3244363) (lf 14764703824) (lf 1155085)) (node (lf 127554691580040) (lf 1080977173353726030) (lf 127554691580040) (lf 127554691580040)) (node (lf 64327672045651) (lf 7896026211044618059816) (lf 64327672045651) (lf 64327672045651)) (node (lf 111225898279995991999184944) (lf 9127100424) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 16443220147) (lf 8855139796094808195088) (lf 16443220147) (lf 16443220147)) (node (lf 121510733439131) (lf 9150666020136072118318) (lf 121510733439131) (lf 121510733439131)) (node (lf 66527500640313) (lf 9932505108) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8043618171440365453450) (lf 5637693464) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548475) (lf 756690501989793816) (lf 1548475) (lf 1548475)) (node (lf 106994141370981130044981282) (lf 1117010363385823316) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9335178535360133824700) (lf 11140530214) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 81373256810629) (lf 3522847) (lf 655416) (lf 81373256810629)) (node (lf 1315106069458231330) (lf 1080959575597277230) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 15839494284) (lf 9297915703657241051164) (lf 15839494284) (lf 15839494284)) (node (lf 1941613) (lf 13288333382) (lf 1941613) (lf 1941613))) (node (node (lf 1286285) (lf 3342675) (lf 134156257230956) (lf 1286285)) (node (lf 15906349197) (lf 981902379597906006) (lf 15906349197) (lf 15906349197)) (node (lf 135804250415315) (lf 9298086847040151207976) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577896691) (lf 1098953083654111240) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981046451145187346) (lf 13086916643) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 65424633258007) (lf 7600842263873569800208) (lf 65424633258007) (lf 65424633258007)) (node (lf 68725718605853) (lf 1135007169977679926) (lf 68725718605853) (lf 68725718605853)) (node (lf 1121531563521933528) (lf 129752305074196) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 103914654638229) (lf 878297595318222876) (lf 103914654638229) (lf 103914654638229)) (node (lf 1441222253529661472) (lf 92364614205464) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 1876069) (lf 9150593984532266614870) (lf 1876069) (lf 1876069)) (node (lf 2105567) (lf 8117369126630537445418) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1677795335) (lf 3457327) (lf 1062968266563715128) (lf 1677795335)) (node (lf 127005875364007) (lf 981891933365026870) (lf 127005875364007) (lf 127005875364007)) (node (lf 6510223439) (lf 8264979100320919928860) (lf 6510223439) (lf 6510223439)) (node (lf 16980517101) (lf 15570108511) (lf 16980517101) (lf 16980517101))) (node (node (lf 13892706439) (lf 3375457) (lf 13892706439) (lf 13892706439)) (node (lf 11142328842320922066958) (lf 1135026963804553306) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 6510288983) (lf 9298275998224501112872) (lf 6510288983) (lf 6510288983)) (node (lf 13724918087124272316500) (lf 120955406614536) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14429905047) (lf 878301992559493136) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136281) (lf 7600896307069098344464) (lf 66524279136281) (lf 66524279136281)) (node (lf 1135030266232520860) (lf 1135009369000935482) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846119099) (lf 120952453464100) (lf 16846119099) (lf 16846119099))) (node (node (lf 270351) (lf 1080971123422527516) (lf 270351) (lf 270351)) (node (lf 127008023109831) (lf 837769590141796376) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040927463) (lf 118760074371160) (lf 16040927463) (lf 16040927463)) (node (lf 1056889) (lf 97861903990832) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 155655) (lf 3293449) (lf 15570108464) (lf 155655)) (node (lf 1826967) (lf 1080956280485314600) (lf 1826967) (lf 1826967)) (node (lf 12101532535098593296392) (lf 117653516222488) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 136904835915945) (lf 12819185706) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5033271307) (lf 3473729) (lf 118760544075846) (lf 5033271307)) (node (lf 31338833158153) (lf 1116994973108994106) (lf 31338833158153) (lf 31338833158153)) (node (lf 102158438020456222074355730) (lf 9298239962830412316700) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040911023) (lf 630578718380752904) (lf 16040911023) (lf 16040911023))) (node (node (lf 720655664502898824) (lf 3506545) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11289920813158002606098) (lf 1008885487810838544) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16644776150) (lf 1080959575597416494) (lf 16644776150) (lf 16644776150)) (node (lf 16712130775) (lf 118756651761676) (lf 16712130775) (lf 16712130775))) (node (node (lf 3959644179) (lf 107212852920344) (lf 3959644179) (lf 3959644179)) (node (lf 138001260109979) (lf 8265105194513416765456) (lf 138001260109979) (lf 138001260109979)) (node (lf 141302345441441) (lf 8265123242996786741326) (lf 141302345441441) (lf 141302345441441)) (node (lf 139105067180253) (lf 127550328799268) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1597587) (lf 3473689) (lf 846774591849726002) (lf 1597587)) (node (lf 15100813469) (lf 95663149137955) (lf 15100813469) (lf 15100813469)) (node (lf 120410416439435) (lf 1135030259721961496) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449960491) (lf 778296) (lf 7449960491) (lf 7449960491))) (node (node (lf 1206980094371930116) (lf 3359055) (lf 118761349382226) (lf 1206980094371930116)) (node (lf 10994736881380117200906) (lf 117658683621460) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51133264076821) (lf 9297978760649094119464) (lf 51133264076821) (lf 51133264076821)) (node (lf 141303419347177) (lf 747672308692598792) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013723795) (lf 3441021) (lf 12013723795) (lf 12013723795)) (node (lf 16376103090) (lf 6715371526736136437776) (lf 16376103090) (lf 16376103090)) (node (lf 138003407855819) (lf 7896044233139708969014) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643491687329514818043960) (lf 891794094777892884) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 51131384569869) (lf 119857706909720) (lf 51131384569869) (lf 51131384569869)) (node (lf 16980091067) (lf 927827290380009496) (lf 16980091067) (lf 16980091067)) (node (lf 1876163) (lf 1135026961187029076) (lf 1876163) (lf 1876163)) (node (lf 1056879) (lf 103365233573926) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4765048839) (lf 3260709) (lf 15570108472) (lf 4765048839)) (node (lf 1368103) (lf 1116988373153112110) (lf 1368103) (lf 1368103)) (node (lf 61028197556295) (lf 783712102706954268) (lf 61028197556295) (lf 61028197556295)) (node (lf 1639371844329750628) (lf 778320) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 3154255887) (lf 3359063) (lf 8560280150977884684358) (lf 3154255887)) (node (lf 129754989936780) (lf 1080981571400237142) (lf 129754989936780) (lf 129754989936780)) (node (lf 135804116164807) (lf 1116985074618368040) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880275) (lf 891787497708126216) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312403) (lf 138551552344099) (lf 10537312403) (lf 10537312403)) (node (lf 100617327796375) (lf 8264925050528321617936) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718556701) (lf 8265123229802647207990) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615731) (lf 91262686642212) (lf 8389615731) (lf 8389615731))) (node (node (lf 103914386137229) (lf 878304192388087836) (lf 103914386137229) (lf 103914386137229)) (node (lf 614467) (lf 1116985074618007576) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 9150593986731289870426) (lf 7852630117) (lf 7852630117)) (node (lf 2056415) (lf 990885382684344362) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1677860873) (lf 3162419) (lf 1062977062656868408) (lf 1677860873)) (node (lf 8486322021408760414342) (lf 1080971125167358006) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 53331750412305) (lf 8265069172313467502620) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980484325) (lf 16375513183) (lf 16980484325) (lf 16980484325))) (node (node (lf 9346855575561) (lf 3490145) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071961176664260774) (lf 1135030262339436640) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5973401625) (lf 8855256906177794457646) (lf 5973401625) (lf 5973401625)) (node (lf 16980549875) (lf 891787498379329544) (lf 16980549875) (lf 16980549875))) (node (node (lf 31338296188949) (lf 927848735286345744) (lf 31338296188949) (lf 31338296188949)) (node (lf 11511308765289750265880) (lf 9150422809263519252496) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 778327) (lf 8855419042361449857082) (lf 778327) (lf 778327)) (node (lf 68727732084797) (lf 458788) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 778267) (lf 783718697226534947) (lf 778267) (lf 778267)) (node (lf 1035941177349128326) (lf 1008906378532012056) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911047) (lf 972852292678778888) (lf 16040911047) (lf 16040911047)) (node (lf 17249050873) (lf 111055640920112) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1138821) (lf 3293453) (lf 972888576092618800) (lf 1138821)) (node (lf 1318945) (lf 1116985074618228776) (lf 1318945) (lf 1318945)) (node (lf 58829979607051) (lf 136347495596056) (lf 58829979607051) (lf 58829979607051)) (node (lf 136905372803241) (lf 103360468844592) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9597722763) (lf 3162439) (lf 134153707094086) (lf 9597722763)) (node (lf 57728186064937) (lf 113262784577614) (lf 57728186064937) (lf 57728186064937)) (node (lf 1089990970954113218) (lf 783718699776720936) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 62129856946281) (lf 666607514862911496) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 87970662170760) (lf 3252619) (lf 87970662170760) (lf 87970662170760)) (node (lf 16308953267) (lf 6198808649475800924176) (lf 16308953267) (lf 16308953267)) (node (lf 51133398278219) (lf 8855401021365870575662) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577781975) (lf 134149814779916) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361547) (lf 95668450738200) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 9150566924451595370512) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153045214564941984) (lf 9150593980134220103758) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224653533) (lf 765703199876530214) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1409359877) (lf 3391773) (lf 103359462211640) (lf 1409359877)) (node (lf 303139) (lf 981880387217866798) (lf 303139) (lf 303139)) (node (lf 14832722061) (lf 6420223628153316507676) (lf 14832722061) (lf 14832722061)) (node (lf 15906726091) (lf 122610042732600) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155211) (lf 3539279) (lf 134154512400466) (lf 1155211)) (node (lf 12550758539) (lf 123151745450019) (lf 12550758539) (lf 12550758539)) (node (lf 102762974726248130400632852) (lf 8855274917277769089064) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140753663541484) (lf 74770549178376) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161436819) (lf 3359103) (lf 14161436819) (lf 14161436819)) (node (lf 16376103060) (lf 7895963147455695224848) (lf 16376103060) (lf 16376103060)) (node (lf 9224371956933029609626) (lf 7896134305132256542774) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775554777) (lf 7969840197942238478356) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85837127663781805736280076) (lf 131952334995480) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564859) (lf 1008892084880637976) (lf 1564859) (lf 1564859)) (node (lf 1892547) (lf 1117024657037197396) (lf 1892547) (lf 1892547)) (node (lf 1007711) (lf 118758396592166) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13355786375) (lf 3211559) (lf 972886377069330488) (lf 13355786375)) (node (lf 88859811084653856798556166) (lf 837769597188259894) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131405532717255) (lf 9150368772665060474908) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104396091627) (lf 14966997074) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5301985295) (lf 3359067) (lf 1062970465587003472) (lf 5301985295)) (node (lf 26941189349415) (lf 1008926174237950042) (lf 26941189349415) (lf 26941189349415)) (node (lf 9076798002144061571222) (lf 8265123222106065813544) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16309182643) (lf 103363220307976) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691192343) (lf 107212047581200) (lf 3691192343) (lf 3691192343)) (node (lf 1107989974220161190) (lf 6863008529720864587792) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 139103322218715) (lf 9150593966940080570422) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599027) (lf 1044926379994693668) (lf 16980599027) (lf 16980599027))) (node (node (lf 6936696433977169445004) (lf 107212853379100) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1728707) (lf 927837185984806936) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 9298276025712291807322) (lf 16443580645) (lf 16443580645)) (node (lf 9445859000902036996286) (lf 120957688315946) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 92918464454791) (lf 3424567) (lf 118759872987196) (lf 92918464454791)) (node (lf 31338833174565) (lf 927843788759089210) (lf 31338833174565) (lf 31338833174565)) (node (lf 7583965201) (lf 1008892084881096732) (lf 7583965201) (lf 7583965201)) (node (lf 7584211023) (lf 1044946171204460618) (lf 7584211023) (lf 7584211023))) (node (node (lf 26940249612301) (lf 3309923) (lf 26940249612301) (lf 26940249612301)) (node (lf 3288719401) (lf 1135039060579942512) (lf 3288719401) (lf 3288719401)) (node (lf 53332287332377) (lf 8264979110216524578862) (lf 53332287332377) (lf 53332287332377)) (node (lf 16980549861) (lf 8707836055084459556872) (lf 16980549861) (lf 16980549861))) (node (node (lf 31338296188937) (lf 963877532305375248) (lf 31338296188937) (lf 31338296188937)) (node (lf 67623924949035) (lf 8043708236831480463376) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827031) (lf 9298239979323086733370) (lf 1827031) (lf 1827031)) (node (lf 68727329366077) (lf 127550328602660) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10551960966120767406094) (lf 819747502097350696) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 7047094343) (lf 927843783054671896) (lf 7047094343) (lf 7047094343)) (node (lf 15503777959) (lf 972854491702034444) (lf 15503777959) (lf 15503777959)) (node (lf 17249018081) (lf 127550328602672) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1138823) (lf 3490065) (lf 972892974139195440) (lf 1138823)) (node (lf 6509830173) (lf 819750800632234030) (lf 6509830173) (lf 6509830173)) (node (lf 12175328519691862294538) (lf 1080981565829988376) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1117020816129425576) (lf 118753631862832) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11476787339) (lf 3457353) (lf 120959835799626) (lf 11476787339)) (node (lf 128104447402121) (lf 981897981551394894) (lf 128104447402121) (lf 128104447402121)) (node (lf 8929206034056095482002) (lf 9150368779262130241576) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926084186161) (lf 747672307484622856) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (node (lf 133602945163411) (lf 7600761199080276983824) (lf 133602945163411) (lf 133602945163411)) (node (lf 104576584825608357357961242) (lf 9150566940944269787182) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528440295481) (lf 9932406804) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14698111123) (lf 102265520603160) (lf 14698111123) (lf 14698111123)) (node (lf 4094124061) (lf 9298167898639304491024) (lf 4094124061) (lf 4094124061)) (node (lf 942181) (lf 9298276019115222040654) (lf 942181) (lf 942181)) (node (lf 9445872513900345131228) (lf 11140464678) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2483200005) (lf 3408159) (lf 1062952873400696888) (lf 2483200005)) (node (lf 1368227) (lf 1008901980485607470) (lf 1368227) (lf 1368227)) (node (lf 14765605004) (lf 8043537106642709839900) (lf 14765605004) (lf 14765605004)) (node (lf 16846250187) (lf 12617244732) (lf 16846250187) (lf 16846250187))) (node (node (lf 10537279629) (lf 3195219) (lf 134154915053656) (lf 10537279629)) (node (lf 8633913991695749628042) (lf 131952334995540) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 103367511432038939215151126) (lf 8043708250025619996712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852679251) (lf 74772159791112) (lf 7852679251) (lf 7852679251))) (node (node (lf 46730922074131) (lf 3473791) (lf 46730922074131) (lf 46730922074131)) (node (lf 65424767508531) (lf 9150341744470226436112) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725987057755) (lf 981884780365381686) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905641238745) (lf 115458653700116) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 103914386186389) (lf 138551552344088) (lf 103914386186389) (lf 103914386186389)) (node (lf 3825606689) (lf 783718697226534936) (lf 3825606689) (lf 3825606689)) (node (lf 1925283) (lf 8855419057754612645974) (lf 1925283) (lf 1925283)) (node (lf 14093889000144529899614) (lf 93462246850602) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 13355901063) (lf 3309867) (lf 129749620490296) (lf 13355901063)) (node (lf 127005338443943) (lf 100066497560630) (lf 127005338443943) (lf 127005338443943)) (node (lf 999912930287337614) (lf 8855256896282189807644) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980484331) (lf 14765514844) (lf 16980484331) (lf 16980484331))) (node (node (lf 13892722831) (lf 3539291) (lf 13892722831) (lf 13892722831)) (node (lf 11142049619144025096206) (lf 1080983764853276739) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 53332287348821) (lf 9150593959243499175976) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727597867109) (lf 108860778528776) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12282159251) (lf 878294295977984016) (lf 12282159251) (lf 12282159251)) (node (lf 3825655849) (lf 8264961079325340647440) (lf 3825655849) (lf 3825655849)) (node (lf 16980386013) (lf 7896134307331279798330) (lf 16980386013) (lf 16980386013)) (node (lf 16846315739) (lf 103358119936036) (lf 16846315739) (lf 16846315739))) (node (node (lf 8117414155484147122316) (lf 981891931620196380) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5302181895) (lf 1008901980485435416) (lf 5302181895) (lf 5302181895)) (node (lf 7047274567) (lf 105015306608690) (lf 7047274567) (lf 7047274567)) (node (lf 8658067553) (lf 972870983906623530) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 756683911430455428) (lf 3391803) (lf 134153036005436) (lf 756683911430455428)) (node (lf 26940786663433) (lf 963872585778118714) (lf 26940786663433) (lf 26940786663433)) (node (lf 50033618231379) (lf 8043744272225569259548) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449731119) (lf 990907373118521426) (lf 7449731119) (lf 7449731119))) (node (node (lf 82208726765350394861289480) (lf 3244397) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 62125695688721) (lf 756683904919994384) (lf 62125695688721) (lf 62125695688721)) (node (lf 8120967257) (lf 927837186387722286) (lf 8120967257) (lf 8120967257)) (node (lf 8121147447) (lf 9395634188) (lf 8121147447) (lf 8121147447))) (node (node (lf 84628054252200188107210772) (lf 1008913528579162128) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11585104750433446215706) (lf 9298086833846011674640) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 106390194929471084095537232) (lf 1080977167783460942) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 114852675792889672658419772) (lf 655396) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1564833) (lf 927848736896958504) (lf 1564833) (lf 1564833)) (node (lf 7047012361) (lf 1116994970222805016) (lf 7047012361) (lf 7047012361)) (node (lf 8121032805) (lf 14966489108) (lf 8121032805) (lf 8121032805)) (node (lf 3187075) (lf 1062952873400696880) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 14093533232) (lf 286725)) (node (lf 1826971) (lf 981891932425502760) (lf 1826971) (lf 1826971)) (node (lf 1477229061658427400) (lf 1080977167783411736) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 108807751488355205487820840) (lf 778276) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1006739467) (lf 3375425) (lf 8117540273311982485564) (lf 1006739467)) (node (lf 31339370061861) (lf 1008913531397734458) (lf 31339370061861) (lf 31339370061861)) (node (lf 102157552558725185994768402) (lf 9298140883638609985564) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040943823) (lf 1044956066809110620) (lf 16040943823) (lf 16040943823))) (node (node (lf 82209907429036952849055752) (lf 3441009) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11216124826914795094032) (lf 79170474541072) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 136354476007638) (lf 963865983540953134) (lf 136354476007638) (lf 136354476007638)) (node (lf 7986667575) (lf 972854491232010252) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946378259) (lf 1134996725959720976) (lf 1946378259) (lf 1946378259)) (node (lf 138001394393243) (lf 1116971880478834704) (lf 138001394393243) (lf 138001394393243)) (node (lf 141302345474265) (lf 8855401038958056620110) (lf 141302345474265) (lf 141302345474265)) (node (lf 139105067245805) (lf 15838576676) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1335435) (lf 3375385) (lf 1098999263142838320) (lf 1335435)) (node (lf 6509830161) (lf 878304193596047406) (lf 6509830161) (lf 6509830161)) (node (lf 15772377291) (lf 1135026961187029016) (lf 15772377291) (lf 15772377291)) (node (lf 7315742795) (lf 972875382422962226) (lf 7315742795) (lf 7315742795))) (node (node (lf 1206973497100812292) (lf 3260747) (lf 15570108496) (lf 1206973497100812292)) (node (lf 15570641032) (lf 1117005970372755534) (lf 15570641032) (lf 15570641032)) (node (lf 51132995624981) (lf 8264961092519480180776) (lf 51132995624981) (lf 51132995624981)) (node (lf 111225898279995991998988336) (lf 972852292208590856) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10403094675) (lf 3375485) (lf 10403094675) (lf 10403094675)) (node (lf 16443138197) (lf 9150287701274697891856) (lf 16443138197) (lf 16443138197)) (node (lf 138003542139083) (lf 9298239972726016966702) (lf 138003542139083) (lf 138003542139083)) (node (lf 113643749955258445950943320) (lf 972858889278455828) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1286173) (lf 13086916632) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 783712100156669976) (lf 12685107357) (lf 12685107357)) (node (lf 1892581) (lf 1008926169741606996) (lf 1892581) (lf 1892581)) (node (lf 9445872510601273245884) (lf 91264834273318) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1105927) (lf 3178789) (lf 14093533240) (lf 1105927)) (node (lf 10773348921001831055364) (lf 1080971124630487086) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1695823) (lf 6715398554930970476572) (lf 1695823) (lf 1695823)) (node (lf 68727060930667) (lf 13557555274) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1171471) (lf 3424597) (lf 945864778902536262) (lf 1171471)) (node (lf 12617859212) (lf 1008923975214694486) (lf 12617859212) (lf 12617859212)) (node (lf 119311441748119) (lf 963862685006069800) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846332147) (lf 97865662087176) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981044251920580612) (lf 117658683621443) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 65424633159703) (lf 783705505637187600) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725987057749) (lf 8265105215404137693238) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153058410315186392) (lf 134150351650836) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 121506840682645) (lf 819744752848519196) (lf 121506840682645) (lf 121506840682645)) (node (lf 1441222253261226016) (lf 963862685005709336) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 7315726437) (lf 9298167937122211463254) (lf 7315726437) (lf 7315726437)) (node (lf 2105535) (lf 11408965674) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1140924421) (lf 3506479) (lf 1098997064119550008) (lf 1140924421)) (node (lf 6715398561535624495238) (lf 1008906383028650038) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7583965263) (lf 8855274910680699322396) (lf 7583965263) (lf 7583965263)) (node (lf 16980517101) (lf 15839256684) (lf 16980517101) (lf 16980517101))) (node (node (lf 13892968591) (lf 3408225) (lf 13892968591) (lf 13892968591)) (node (lf 96218744414351) (lf 1135026965952036954) (lf 96218744414351) (lf 96218744414351)) (node (lf 66526963769431) (lf 7600878309163263246382) (lf 66526963769431) (lf 66526963769431)) (node (lf 13724936101522781798484) (lf 127552476479496) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 963870385950048390) (lf 837759150552727568) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825541145) (lf 8043618164838932889616) (lf 3825541145) (lf 3825541145)) (node (lf 1826911) (lf 8043744288718243676218) (lf 1826911) (lf 1826911)) (node (lf 9298289549712696230074) (lf 127550328537124) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 778273) (lf 1116999920441557020) (lf 778273) (lf 778273)) (node (lf 118211393151111) (lf 927841584031383576) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577798375) (lf 120959097626716) (lf 16577798375) (lf 16577798375)) (node (lf 8657969249) (lf 972875381952888880) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 155659) (lf 3178765) (lf 15838576688) (lf 155659)) (node (lf 1564815) (lf 1080971124227833896) (lf 1564815) (lf 1564815)) (node (lf 1477237858288402440) (lf 119852807913496) (lf 1477237858288402440) (lf 1477237858288402440)) (node (lf 136905372803301) (lf 11409285162) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2885804043) (lf 3506497) (lf 120959567364166) (lf 2885804043)) (node (lf 57728185999397) (lf 1135009371618508858) (lf 57728185999397) (lf 57728185999397)) (node (lf 133605361377491) (lf 6715398561528040243240) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040714415) (lf 76974940848136) (lf 16040714415) (lf 16040714415))) (node (node (lf 720655664502898824) (lf 3539313) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11289920815357025861650) (lf 1080943082922508304) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 136354476007638) (lf 1116988373153251374) (lf 136354476007638) (lf 136354476007638)) (node (lf 16712130743) (lf 120955675049996) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959644171) (lf 92369915805720) (lf 3959644171) (lf 3959644171)) (node (lf 138001260044443) (lf 8855401004873196158992) (lf 138001260044443) (lf 138001260044443)) (node (lf 1153045214564942040) (lf 9150566958536455831630) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304224719085) (lf 1044953867785797668) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 7158066364012550996100) (lf 3490073) (lf 11946033202) (lf 7158066364012550996100)) (node (lf 15100813457) (lf 95668451049518) (lf 15100813457) (lf 15100813457)) (node (lf 129206509461643) (lf 1117024657037197336) (lf 129206509461643) (lf 129206509461643)) (node (lf 7181262891) (lf 6375997496) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731940491) (lf 3440975) (lf 120960372670546) (lf 9731940491)) (node (lf 12550791339) (lf 117660831105108) (lf 12550791339) (lf 12550791339)) (node (lf 64327403610133) (lf 837761895305265192) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153054011731837160) (lf 8560036922513145774088) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161207443) (lf 3473789) (lf 14161207443) (lf 14161207443)) (node (lf 134153036513428) (lf 6862945479326081286160) (lf 134153036513428) (lf 134153036513428)) (node (lf 9224371956933029675210) (lf 8043618185729653817398) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 113643749955258445145505848) (lf 81369229623316) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85835946946058649289785356) (lf 119859854393368) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548445) (lf 85767544340504) (lf 1548445) (lf 1548445)) (node (lf 1876131) (lf 1080987063388209236) (lf 1876131) (lf 1876131)) (node (lf 1056863) (lf 846767994779959334) (lf 1056863) (lf 1056863)))) (node (node (node (lf 9597689991) (lf 3309861) (lf 15838576696) (lf 9597689991)) (node (lf 30239724216359) (lf 1116999921649516590) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929465414) (lf 8043564128240474112028) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1639378441600868458) (lf 1826896) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 5301739535) (lf 3408215) (lf 9003002008747719229510) (lf 5301739535)) (node (lf 129754989936780) (lf 1117010368419266646) (lf 129754989936780) (lf 129754989936780)) (node (lf 118211661586583) (lf 1134999473396285480) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880243) (lf 74772159856648) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537312389) (lf 79167186206736) (lf 10537312389) (lf 10537312389)) (node (lf 135801968418983) (lf 8855220860888101011472) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839492374438441861204) (lf 8855419040162426601526) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389615707) (lf 91263223513124) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506572181645) (lf 927831143905607708) (lf 121506572181645) (lf 121506572181645)) (node (lf 680003) (lf 1134999473395925016) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 9298167939321234718810) (lf 7315693605) (lf 7315693605)) (node (lf 2023663) (lf 846770193803214890) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2751602697) (lf 3195187) (lf 1099008059235991608) (lf 2751602697)) (node (lf 8486322024707295297670) (lf 1116999922186387510) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62127843434513) (lf 8855364982673246896156) (lf 62127843434513) (lf 62127843434513)) (node (lf 1941733) (lf 972886377539240006) (lf 1941733) (lf 1941733))) (node (node (lf 26939175854089) (lf 3514795) (lf 26939175854089) (lf 26939175854089)) (node (lf 1071961176664260750) (lf 1135030264486920288) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 66526426882073) (lf 9150404811357684154414) (lf 66526426882073) (lf 66526426882073)) (node (lf 139104933028069) (lf 7748524298456525225992) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 31337759285257) (lf 89619862028304) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 9297996761853464100880) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 9150566947541339553850) (lf 778319) (lf 778319)) (node (lf 68727732019261) (lf 5369167908) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 188431) (lf 783718705078321192) (lf 188431) (lf 188431)) (node (lf 1035945575395639430) (lf 1080963973643681816) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 990866691188293640) (lf 16040911015) (lf 16040911015)) (node (lf 17249050865) (lf 5369167920) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 118753162035248) (lf 1204357)) (node (lf 2214830105) (lf 1116999921246863400) (lf 2214830105) (lf 2214830105)) (node (lf 12175328519692063694914) (lf 138546787287064) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1117024664621465828) (lf 1564720) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10403029131) (lf 3342663) (lf 13556645962) (lf 10403029131)) (node (lf 57727649128457) (lf 963883580894396494) (lf 57727649128457) (lf 57727649128457)) (node (lf 981902380672499858) (lf 7895990182247599030312) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 62129856946225) (lf 6936642379230459625480) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 87970662154376) (lf 3375481) (lf 87970662154376) (lf 87970662154376)) (node (lf 12550824083) (lf 6420169578360718196752) (lf 12550824083) (lf 12550824083)) (node (lf 67626206978123) (lf 9150548926545760272430) (lf 67626206978123) (lf 67626206978123)) (node (lf 16577781943) (lf 972854491232206860) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550643867) (lf 95662008287256) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 9298140877041540218896) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214564909216) (lf 9298167932724164952142) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 139104664527069) (lf 8117333095634495160358) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2483101701) (lf 3490077) (lf 972880879511109688) (lf 2483101701)) (node (lf 319523) (lf 981891932828155950) (lf 319523) (lf 319523)) (node (lf 15906463885) (lf 6862945485923151052828) (lf 15906463885) (lf 15906463885)) (node (lf 15906726059) (lf 120952655151160) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731940485) (lf 3211601) (lf 120960775323736) (lf 9731940485)) (node (lf 15772115115) (lf 123156241842260) (lf 15772115115) (lf 15772115115)) (node (lf 1761367) (lf 9150422822457658785832) (lf 1761367) (lf 1761367)) (node (lf 140753663541480) (lf 846751500763267080) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 8043537100045640073232) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 8265069186607118663734) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775456473) (lf 108861583835156) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85837127663780156267462668) (lf 131954482479128) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564855) (lf 1080949679992307736) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 1135039055815114836) (lf 1892515) (lf 1892515)) (node (lf 974959) (lf 127554489745446) (lf 974959) (lf 974959)))) (node (node (node (lf 11208351879) (lf 3424553) (lf 972888576092618808) (lf 11208351879)) (node (lf 88859811120682653817520134) (lf 878304194132918326) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113813078204559) (lf 9297942725255005323292) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175177963) (lf 14497079384) (lf 16175177963) (lf 16175177963))) (node (node (lf 9731956875) (lf 3391835) (lf 1098999263142838352) (lf 9731956875)) (node (lf 26941189349391) (lf 1008926176385433690) (lf 26941189349391) (lf 26941189349391)) (node (lf 9076798002144061472918) (lf 8855419032465845207080) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9224480056519836713138) (lf 7969840191345168711688) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838675991) (lf 734172510832263184) (lf 5838675991) (lf 5838675991)) (node (lf 1107989974220161174) (lf 7600878292670588829712) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709890977949) (lf 9150666024534118629430) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599019) (lf 11408850980) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117288054694580748428) (lf 963859940924637212) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630279) (lf 95663149137944) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 9150666047623862812768) (lf 16443613413) (lf 16443613413)) (node (lf 2105473) (lf 127554758180906) (lf 2105473) (lf 2105473)))) (node (node (node (lf 92918464454789) (lf 3506487) (lf 120958896275516) (lf 92918464454789)) (node (lf 22542605918217) (lf 927848738104918074) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192721) (lf 1080949679992766492) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584210991) (lf 122609640030288) (lf 7584210991) (lf 7584210991))) (node (node (lf 44533509398541) (lf 3342691) (lf 44533509398541) (lf 44533509398541)) (node (lf 26941189333009) (lf 1135043456478969976) (lf 26941189333009) (lf 26941189333009)) (node (lf 8120901717) (lf 8855274920576303972398) (lf 8120901717) (lf 8120901717)) (node (lf 1135043461982863588) (lf 81373255860236) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 48932092846089) (lf 981874338628845584) (lf 48932092846089) (lf 48932092846089)) (node (lf 11584825526706189451290) (lf 8265069165716397735952) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1827023) (lf 963883575726997582) (lf 1827023) (lf 1827023)) (node (lf 68727329235005) (lf 134148203675684) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1319067) (lf 878301994170105896) (lf 1319067) (lf 1319067)) (node (lf 5436399625) (lf 102260219002904) (lf 5436399625) (lf 5436399625)) (node (lf 9076870068535266164902) (lf 1044912086343999500) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17248952545) (lf 12616958000) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1204359) (lf 3522833) (lf 990910671452045360) (lf 1204359)) (node (lf 2214797329) (lf 878301994572759086) (lf 2214797329) (lf 2214797329)) (node (lf 99740291233317385788735498) (lf 1117010363385823256) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117024664621465768) (lf 120952655151152) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 11476885643) (lf 3539273) (lf 134153975529546) (lf 11476885643)) (node (lf 11342758024) (lf 1008919577168183374) (lf 11342758024) (lf 11342758024)) (node (lf 51133264076883) (lf 9297942731852075089960) (lf 51133264076883) (lf 51133264076883)) (node (lf 62129722499121) (lf 74770012209160) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3422724115) (lf 3506553) (lf 3422724115) (lf 3422724115)) (node (lf 133603213598867) (lf 702640712344371216) (lf 133603213598867) (lf 133603213598867)) (node (lf 104576584825608357357895706) (lf 8855446057362144362542) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528306077785) (lf 972858889278357524) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12550627467) (lf 107214866432024) (lf 12550627467) (lf 12550627467)) (node (lf 8389107771) (lf 9150666003643397701648) (lf 8389107771) (lf 8389107771)) (node (lf 876647) (lf 981902372551442516) (lf 876647) (lf 876647)) (node (lf 9445872513900345131196) (lf 91264834207782) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9463472261) (lf 3440927) (lf 1098981670956531768) (lf 9463472261)) (node (lf 1400995) (lf 1008913530592428078) (lf 1400995) (lf 1400995)) (node (lf 15839346828) (lf 8264898035527627112476) (lf 15839346828) (lf 15839346828)) (node (lf 16846250155) (lf 990895278490615868) (lf 16846250155) (lf 16846250155))) (node (node (lf 1187981) (lf 3227987) (lf 134155183489116) (lf 1187981)) (node (lf 12684976269) (lf 131954482479188) (lf 12684976269) (lf 12684976269)) (node (lf 103367511432038939215052822) (lf 8265069178910537269288) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7852679219) (lf 945830694041813000) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944596496389) (lf 3506559) (lf 15944596496389) (lf 15944596496389)) (node (lf 65424767508519) (lf 9297915697060171284496) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332555816989) (lf 1008906378532257846) (lf 53332555816989) (lf 53332555816989)) (node (lf 141303956185305) (lf 118757188632596) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 121506572230805) (lf 756694358065217564) (lf 121506572230805) (lf 121506572230805)) (node (lf 8657510449) (lf 819747494782369816) (lf 8657510449) (lf 8657510449)) (node (lf 1990851) (lf 9150566962934502342742) (lf 1990851) (lf 1990851)) (node (lf 2105595) (lf 846770192460939306) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13356032135) (lf 3326251) (lf 134148203872312) (lf 13356032135)) (node (lf 100616656707719) (lf 107214598209590) (lf 100616656707719) (lf 100616656707719)) (node (lf 1071978770998050958) (lf 9150404801462079504412) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1941739) (lf 14764728412) (lf 1941739) (lf 1941739))) (node (node (lf 11745222795) (lf 3244381) (lf 11745222795) (lf 11745222795)) (node (lf 11142328842871013457958) (lf 1080983770423492698) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 5973401685) (lf 9298167911833444024360) (lf 5973401685) (lf 5973401685)) (node (lf 68727597867093) (lf 9127460872) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429642899) (lf 783715955024183312) (lf 14429642899) (lf 14429642899)) (node (lf 3825655833) (lf 8855256889685120040976) (lf 3825655833) (lf 3825655833)) (node (lf 15101304989) (lf 8265069188806141919290) (lf 15101304989) (lf 15101304989)) (node (lf 16846315707) (lf 393252) (lf 16846315707) (lf 16846315707))) (node (node (lf 8117414157133615890572) (lf 1008895937198424092) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 6912925767) (lf 1080959575597105176) (lf 6912925767) (lf 6912925767)) (node (lf 7047274535) (lf 12818571320) (lf 7047274535) (lf 7047274535)) (node (lf 1056893) (lf 9003001993354556440618) (lf 1056893) (lf 1056893)))) (node (node (node (lf 92368171745412) (lf 3473723) (lf 7748524327043827548220) (lf 92368171745412)) (node (lf 57727649128487) (lf 963877535123947578) (lf 57727649128487) (lf 57727649128487)) (node (lf 47834460741651) (lf 8265105201110486532124) (lf 47834460741651) (lf 47834460741651)) (node (lf 16175194347) (lf 1044950569250971730) (lf 16175194347) (lf 16175194347))) (node (node (lf 82209907356971112272592904) (lf 3260781) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3288670225) (lf 783705503086870544) (lf 3288670225) (lf 3288670225)) (node (lf 6510288921) (lf 8265069182209072152622) (lf 6510288921) (lf 6510288921)) (node (lf 7986896983) (lf 972854491231944716) (lf 7986896983) (lf 7986896983))) (node (node (lf 84628054252196339615170568) (lf 1080953530431176720) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 103916399648939) (lf 963849490866536464) (lf 103916399648939) (lf 103916399648939)) (node (lf 106389051217826615441096736) (lf 1117005965339295822) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 114852675792889672658288700) (lf 14093533220) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1826977) (lf 107213658685480) (lf 1826977) (lf 1826977)) (node (lf 7047159889) (lf 113255335444504) (lf 7047159889) (lf 7047159889)) (node (lf 8121098345) (lf 972858889748545556) (lf 8121098345) (lf 8121098345)) (node (lf 3219847) (lf 1098981670956531760) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p39337 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd6e1db835a892b0f5424a4399876a0e621c9c3b507250e461da839084db08f41364269847a09a2137c23d04dd12761ea849c892f0f5424b4267847a099a1f7c3d107dd13662ba84d889af15d426b44d58aea13521a9c3b706a50d5e1db83568643090419042bd847e0af21f8c3d107e10fb61e883ec87d30f441f443eb87a20faa24dc3d5093513462ba84d089a715d426945938ae2164a902c68321ed14de2b985368a6715cc29945318ae614c229ac5730a6916462b885908b1f15c42c745958ae216528fcc3d123f146f61ea91bca25b15d48965137876e44da901c17d240323a4415c91d10550bbe133826d0bde0bba41ec83d03e9215e48e885691a723bc4694875923a21d28ffc6850d613ee615783909f673ecc7dc51fd80ae47dc13551fb8be617ac3a051f980be17d41f851f781c6037c01751f58b6a008c13551f38ad21fac2c050e9833e43a28f8c7eb09ea15240a091d322d247a28f7d1ef094212bc79e51efa15a12a479f449987aa12627d9cfb309523c828f6c549239547ae1dc80db222d47a610d839d23cf06240d951e5895242ba858c4a92161478e3f1856d23ba11f446a88d7126e24ac47288cf230a078c25e51e18ba618728efc21d11e206cc41cc8931071472e11491caa3bb06443a9847d0a39476e3ad83928b0b15a42c251d98bd61872270c4fb09e6138460d51d78d0219fc2e151d591d2246e48e891aa3a715a410e85490b012efe1b4836b06c22efa8e8c36906d626428e7c5eb0c3132ae7a390bd094642d224cc6d509312fc66558bf0a39b1fbc333879e893304d424c4a17942e0d9c4dc51cb8ad21fac2c0915d078947261e986410b850e561da8394a38f18a404585a5055623dc42fc88510bd32ae1b3835f19552fc65f8835d17994716095849aa387006c0118078a38301040a8801f00f146fe029826ca37b15cc2ba8494a37717cc2f787d4a3730abc1c9430d84760c328dbc4a31dc546d61ea812b093146ce3ad8394a2ab1fbc8aa51b187aa1262406c8e3101946be4fe8367134546b6020807ea3570d640b0807ea3530f442f483eca34f425484f84492155225611e85eb04d1218644a8860a34b03341714397876a0e5a8d1c3b50eb60e5a8d0c19703b5467e11580bb02250bc61dc82f0a33b0bb48cdc68d0d12170a8ccd0b907fa42328cbc859101d3a367468eb501e63bea746c0f701f63a32791cf231d6a05c47f851958f921efc3a351938fb61dfa8c8c3b50d8e1b2c1c9518f8472024c156518d824200f4254912f231744a40a3482591c620928c4c5b10b661d9a8c3c5a90b561d9a87cc5f521f14616279858088bf15c406e845ea30719dc17e80cd05c1460606d8112a2ff1f7c1e1517d8b9a00dc125517b8116452a460c5cd118145e642c8846a2ef3b7c34f8eb8a2eb459c3f687d4a2e705dc8b8c1711e5521b604982aa822f248c4364111822e07ec088516f81ba043a7c3cf870ba2173c8624f879f0e17347c4516d87a2016407383f0863b00bc87f831d06ad45ae49b8860a2d3239c41ac92b1069459e3ab87550b85459606d81149d7b3d847cf82771d79458e31c869084d708f413550f9847a43e28b0c18b0a3d44462bb80e72221457e2b4822922b6160c8aec88f11db23bc476515b84520f1a8acc043222600ba8abc75303220dea8aac67f0fa9077e2b983b50eca1f520eec1dd03ee077a8a3c5a5228e1942124c5cb0491202e42489251015454e34286b48e9308d442382488e8b1d243e08744a2a31fbc3ce514f91fa212a8a6c8cd126e209a8a5c03301e6029a8a4c28b048d451e47d892311e5451634d864ca2871dcc25886e6a28303ac03d4245846a091289ac235226944fe313864ca27b18a4326513b8eea193a47ec91511f9415682a83f520b144e60d38150a26f1c640b28356849708d412551358076092a899c01d002a01ea898c6ad0d561f520a4c4a902420522897c5d1049544b638c816509a944ae10e81f50b0220ec49b88e4a2532134411c9031045449e0fa88d7125620f2892c7330e721f52891c1570df644860c0911f8e5e447641788ef123d446e34186b4a23307ec0fc82f10f9e0d6288bc68505e11ae60aa86fd06961cbc4398937122d020e3ac85328103020c00980808b2f15c42cb46538e6e1cfc3ea464f8ca6166c32746b38d661f0c35c51158b861a4436387d4a227049c0928212a2231a3c22f510d87720bba3d3c5770d1e118a3d2c7a50f7e1e9a004c00900064432887c57708bd22863de86a9126a225649b89048ffb248c45040078ffa2252000c0070002177c12a48599246216247cc007000618a415548c18eea1942401c80311811ffe3ff88f8a21b189c20d510b914a245445f485590aa24944375109900e2172883c8a1124623ea454c92510a90bae1dc82ea900f201c454510590aa249442d48539246214a881c8eb1037242c40d510182be058c01750ff82c2057401750fd819a0be408250fb8d6a174c35b50f980be09b287bc5730842117a87ac87b126e249a879c07500ee00ba878c4f509e6137460f50efa092127c823506d8d421a7c83650ed83f208040ed50eb847a008c2da826e848f08d412350e98f8e1efc15a8396a1cf1f1c3df81970729438e8718a4705f22602872c2fb060a2d0a871c2fb060a2582870c05700b6084a86fc2fb060a2d4286ec2290785) (ReplayFast.packedGroup 6 0x4c269008182a60f1f043e487a2a60b205c48053038fbe0e7c9475301915a114297fc7110fa94bf633e8450a5f71d7c1ca86cf8d9e1f5297cc67d05c14bde3e182f0a5eb223c96bc8ed0b09210e0cb92d6900f201c42152f380aa01ea978c63f05794bbe32282cca5db1d642aa87a2a5d71fec974c8470495468e15792870406468a973c189073a06d2972c3a30fbe0f12971c8e925c3226c20652df84324b7433dc3a10cf54b762a587dd08354b6e15787bf0f860e5c1019286a5b315743d152d7855e4b5694387cb072d4b4e0c492d18ea20df2967c7f70b294b363fb91b8a5971f7c964c3c5258f1e04962c91311114b0e442851ca583227447552bf84b20d641049116a57b234425f52bb80da0412925c0c703d6492a95cc19924b54ade113806d09fe4ad62c2920103014ace2088450a563018c12682a2a55f1fc42ae9226a55b01b427f810722061612955c077016e0442954c3c3254f488c0c052a5a1fe0d62951c0d508a54a863b28536a53f05040be46638cc6170a94ec0b7015e00ba272c4e525370f64383929982b612fa94bc6690d6519ee3a881890a961f7410e856911ca239c43d883512260df41bd81b3036a1e043bf90fd011618a435f811f0c9a23ec42c81170b4a0aac18687050cf623ca94ac477060a48da938c7f7045e489c2a99270a46719d49195293819e114c1fe86a8a5230be4066928f878a490c081528b8ebe4a2a946c0d902294a2e0cd831f07314a1633b82fb25094a2606d9287855e4432942d24924521a9a938d2710cd202fc35a81130cfe035c941c431087d4a063c0927f907224ca93ec22f01ba045293dc1910ea60df228fc1910a3d49e615e82caa4ef0aa4165527581b6467a939c05304d549c634180dd2236044c21b910ea3bb477420d526f8bd609aa936d2430789158611685610b2949ae2ae8594a37308b48dc5225a44a05ea934c1990a69499e33a8450a4cb01bc082526389524282930c18b0a8a497e3a7851ea4bb2214498525b884214d292cd14f0ca1495e05e822b2489495621280a2a4a7108488852518842493e0d187650a6949360a081b2a4970df4154910ca493086c923c7e90789491606e8112a4872074447524181b6443291fc7eb078948f68b481b4a477199488d523981b6483a91bc7eb078a48d68ae841aa467033c22852318baa1872917c9090d51487e3f5921ea45b02fc222522b8cea0f6422952299122243a913c22f0b29489641a8828a44720bc447522187b2103290fc36721b948762af8592a437062c3a7847d0a3948662a98494a42f106c90ac8ed1219484e4568818a423036c157920f8d0a4432906c68f2219482e33e82e2a41317ac8df481f820a207c35451fd8e9e14728f1c58123bb1e048e8c91311cd471e8818104a373157c2ca485f90be21128d5c8f311c946760278051042546360fa88f6a30b040c353881f903e243a8b0c68308c1455634186aea2931d3c4775143819e0412897c7dd0a961602895c66922a5448e34282eca233220c47850fd8efe17343c04fb98472471a18ec3b7063932ae2b4912a85df08f41774bf18df6478a5dfc3b72355285e1dc919c928313bc891493f847a47f249ed1ef195524ee3f191848d730d9435c49378b9a450a495c3b51f7124a62b591dc924b1d5c8aa4923a3a2285a48ec3b9237124565df8bf0921708d48c6486d8c5e21b2477c56b22c1238e0fe911891b700f48974249846a0922449c5cb2291090e11a8242855b08e415642ab84720aaa20fc3cd083d160e11290fc883715a42c14257846e095a129c23704a5095611b825484a308dc128430f879a106a11dc23b061d12261e7848887c70f2c1f14485879e1212246c3cf0919121e1e784868a3f15ac28f44518ade114241fc893107d224644988909107224c4414831912620c240fc893103d07d647781f4919323bc464483791de20da459c8ef1165221647788da903b23bc40e482f91de20ba008c885002121ae442886a90a322144284817910a205a438c88510e1201647188049173238c45c481591c62052461c8e31185242648589089163242c458489d92162272432c90b10c9231e48e88c691a32474468489b923a226a489c92b1251235e49588d690fb24ac43e48f3926e23ca404c9371011235649b88d4919b24dc46648ad926e22b243dc93710f521ce49b88729207240c4894879920621e246fc91511bd229648a88a490d324544344811922a204245bc925116d169649185a48ff7248c3fd48bb924622ea3dec93d0f7924e64a087bc926b24e43de48f7927e1ef247ac93b0f7923ce49a87bc8b4b23cc2d2484591ee1692421c8f50b4907d642181f4908321040fa483f908a07d241dc83f03e9202641d81f4802320240084805900a0042400c80100211fee3fd80108a3b15ac28e44bd8ada12f2260c56d098112ee2b684ba897f15b425f444f8ade113a229c56f08a510661e68418883b0f3420e4417879a105a245c3cf091516062b485808afb15a42be457f8ad215fa8f9c22923e5476e1da91da810715cc04151bf847a46fa8e4c23f239146ce1da91b2a38b0f548e2515b8fd6456a8c7c62f231d481e2e79134a22f0ee488b42ed87720bb2179c3b905e5118e2bb84628a5f15cc297443187a610c222ec57708b9116e2bb845a88c315dc2304355876e0d521acc3b706b1)) (q (ReplayFast.packedGroup 6 0x173c7288e6b1cce0c9c3658e2b1bf209d401e8e8127ee211c42788bb104a520c25384a31cba1e5c72b54838912051c25b81731cae1cf4286547f80f60a7a740c1191d01515610781fd02251e5e3cb873d0ded08dea2a8df1046e37e2a3bc2731c2d08de70b82371c1a51dca3f8e670c463824139947128f71a7c72542379c12385c139803d28523944123884d1206213c412884711762164090823705520b544368e4728f612a435e81490dce122c2a284351cb951ee7358325086e0b22a2ace0928aa16e41918df11c5609d4122884710b2385ca3f8e0d1c1208dc16a82c910da51eaa40c36106d62f42a3fc3b507725132a3ec7210dc951ee21b8e46a8f30b5470b5477876a0ee431b944ca8eb16cc137547390a20912a38c24528c7453c3264e09a8c63824a1d8e4307ea392aa31d4631cc551be6f480331be151b6029936ea8d7203c3fe830ea8d31b248d85463876e38241dc8895053a37a4704943b28c6390aa33c3b507725172a32c5b90579518e1fb8e4aa8c31cf430b4e8182420ed41db942906421b2c740545f8116023470694471c8d517616882c70c6e0af2a2dc62f10be463aa2cce630b963812a2bc7ff0c0d51561da83b728a704a41905375a23a05f2430c2fd26ea21848d254518bae1e5c37b544f857a0b22a26c0990579512e04580a6a89316c41375447876a0ee4a22c6412887028415e4937a81e24daa20c84704894b5e317830e90ef4b5c43b543f8ade03540fa543d86c22c02461c8c3109d50ee1db83b9287317d402f826ea86f211c427884b0ffa205447e830f014e11bc3265435a63206caa19c4c3286301541f7441d812618bc20e542f909e2054055542d909a240c371542b8d921bdaa14c3b5076e509e09a86d5064150960529276a847090ca10d41d014d45162e39144a83f022c055541d9022212aa0dc03d028e44a41235419898646d2a0bc4c3282b17a41f754138d86048c244541184961b94a07c903109950361db83b92817014c13353758cee4dd2a04c75111e54d960fd820326c9501e4398886a80b1fa41128305251d500e2d983ed27fd500611f823d05d94ffe24984d8a7fb1fcc30a86b08d9f1b4c36753fb8ea21e029fcc31b026e1b241985343805e47dc9a153f7807a090a9fac21903694fce3fb9226a7e3443417882b304ba170a9f7c22f27db1fdc2cb53eb840214da97ec0d525f94fa63e087cf0d614db611380cf26da16129f3c0bd0456076a9f2c80b048d4f8e0d187650a654d7e3ee935ea7c31fd43a1530b844601b4239930aa7bf035c06c802ea4d71fc493553dda4860f1a9edc18927b31d441bd53d78aba1fc433883ad0f454f563ee853d08354f4e3f593d1844e11cc2c253cf8e0e056c1a553cd8a9606d29e5c85110894f2618486d906654f1e2a58ccea78b0a347b3528187424a029e1d3c3278a3dd41448ff4a78b0a5c1488f5aa7873ad4769828b1d414f0687f802f06260d5a8acc099047e45629dfc6fd06ca1ca29dec5450a8636ca9c5c47127154eee238846518dd4ee610e818b0a7e48f691e8580a7430d949d053b786ca055437e834aa70706241d0875127054ed62758c1aa76713b42818dc4a76313fc27e84f11829415682a9062a75f059426c52b584464ad29d6c53d17754eae3a791dca7531bec39553a182aa4e82099c133025e084a9d3ccb519c64b4c62053a5808205429d1c015003a01fa9d0c7e30446140495a539f8ea21d3c6b6539d832e0e9c0ea539b8e9e15048c95399876a065c10953978aae16526ccd39708d211d46cc5397973e119c5bd53958332109c29a539380da4c429c8c54709ea472a9c7c25905e54e362338d94a71711946cc53898d1e039c230525581c249529aac15b26a94e1e0c8837ca70b0df443ec87d111148fe114923ea70721ec1be53818ea6147a310c47308ca2dea30fc61f0b4e18828c2c7e7044e46129bfc0e304c60bc2987d30f02054df61138569020a206440d880911d605a42c253578d1e4d5a9bdc2eb04120d6a9bcc06d03014dde3a78780a6eb0bf4353537383024dc64178876a68f4d1c0d9536f808201ea9b6c45126d722c44755369818a0eac8d0536782ae07d29b2c0c503a94d862a3822326c14d8e0b284d6a6c313d49afc58123a21dfa9aec0cf019a340a8eec7dd23b94d6e8fb82f0a6b30f541e98530a6af039c17853558e0e0d22214c429034214d29a8c42126a14af695e88ae916b20fc45a535382b61c1c8c65213a42604129a8c7bf0f864d3e29a934d8406443a9a5c7510e9e35ba9a4d27f03694d1e41b8880a50306243a8928103694d1693f877ea6870ac4886534190f620241bd815306120d5a99fc18b0a394cf61018534a66f096417682eb0f9e4cda99dc45308a21774403841ca6730964178933784120d6299ac5f500be0fba906c2af10bb039c9064805900a2172999c4330d694cc611692cea65f02f48b752fb876a4bea996c041233a00ba995d1d10b014ca61018114a64f20ac44583c6a4b71d6492d53258cce1ad2984c21d09ea050498491d2a64720d40da53218332155c0ed5237845248da98fc1a307294c7646888e8a6370f140da9319906e223a8c2c675019e46122b0c7f10ac14c5e3fb912aa62b1f2c94352d183124b42989c193032a00ba968c3a125a14c460aa8180a61f206c420530d8c0601bc40f530b8b0a) (q (ReplayFast.packedGroup 6 0x13ec6d7557b8dfa24eaabcc05d09960fbaabbc69b21514ece9d98db0aabb1f2c3e1955caaeb0c942ec55738dfa05548c640ad844213fc23280acaae31f8c11185010b0955be27f92b484ab441412a556d845202b2970d2e1115d55ae1ec9221097e233444c5407a76e501c1e155698f861f3c37986130e81559e91092c1a5821612ab2c0351d49558e1178596aab70884aad5561a4061612aafc3d9097d55762ae879caab71404056555984120432aabc0dd0d2155568f9915d21b902b63f592f521b902a637e872e800702b400180a8aaa701548d45551832e0e52aa7c0db05d5553647589090d45552e670836b179555261748690aa8f08ac08a551f84560752a5ac05507d95216347951aa8531f2c3e19484a52711d494943cf879e50a2a38c5cf28e1462e01d918aa8b70f34a2d5343a8024d0a9f8d19b27e14ab610f92aca51f0894947431d8b7e0c72a3ec5c928f9528627594b492771f6449d53cd806652829d5c53d27554c2e27f930aa6db11b49b648618cee21828c2c46f23094e4e10e93cca6c31f749b052b7843e4e4a942c7e925094a46112929097e311cc95b44e789ce2fc2878c5e52a3d138627090f0aa8b00ec1235543807a091a9dec53f2779210e1d58842a457119c9155295844e4a5290dc5432435545e0b09516a7ff1c449ff53db87424f6a9ebc75b27ad4e5e1169396a72b156c9ca52e584364b92990c22d26414b7610e92dca4b7156492d52b98ab64ae2436c23910d9236e11a88daa1bb1fac86e516181ba4582aa0c1f70406044aa9fd53f151e0e744f4553f873e0e8c4e5553d87ea3deaa9dd3c3050e0a547545539884a038422e53638e324d8aa9bc5e50bce1f52a9ac847048524ee279893a86931bf41a45533855e52baa98c099012a4432a97c1990a6554b61168590aa571f3c3e586d723ad54a62da85ad0c2d548e3ae9522aa4f01741f555259dc60fdc84655238332123c2ad8532a807007c0af9402aa3b5474a91846908ea364aa91d51d16ee119c5cc55218c7210c2a8fc6310ba6170aa8ec47308e211945bc551b8bda0fb2a8cc0590425545e12f8358a78b0a4c14c93c4aa2b13c427f8b06985b54546d984f91859545627884ff182d5446a889513aa2603cc07d8efeaa273a4407b8ec0aa23405ca87cef101e23c5aa86d50f2a220ff4a865511aa1e3b7c1fa8ee6aa1f3b74a86840321115436853840307ee4242a85c57701ba084a4d5c22102f926a64d489ab0b854ed610d822504422bea9d9c71b27664ed2a79c4e729e5237e46f88be9b8b15a42b68dc4a1e343c461590f109c63712949c675019e223c446881d116624249498104aa131a1c2e155078aa61084a82d3510b2a07dc0fd85352a071f2c887515f8fd6457aa80c0cf08de19d422954ff8d961bdaa7ec7c30f961e72a7dc22f02254cbe115932ea9f308740d954f7843a06d2973c21b25cd034606780d1101e029aa7ac36106be30aaa79c7e3275153c6478889122b553be35f830ca9db014c03d54b1a96231d28bcc23511b645e44365129a2525392a75c6050dc953a625486e4a9cf336c2328cc0a81f503c12354e5807a051aa70d4e1191950a609186c32851538e41c8938a9c3374c29f8dd8a9bf029416554dd8076224aa6dc6c306720c3272dc2290fd60f1c8ae91f2916b36ac6d8853f18f1146645a84508a2f146428b918c893f01548d640d3893e034c72d54d9814a10f289ac5cb2269535e393891b11e947568ea872ea9ab1afc37354d38aea15dca5c54d18ae215cc63d8dad0a7e36caa67cdb705f63442a66c0a10c8210c2069c5710aea1422068c0d101a61feaa65d2c50ef953162b88573298953261ab8359062a531e13085c2a75b4eb4a638c210a96309aa63c53f0a8a30b2a62cc0f182214fc5d752f981aa4be2a61c8110835485633286b090234854354480190222002a60c6690d6148be917888ca97f014c03f54bd85aa0952a5dc5750ae652ea8dec6c9237952ee0958496a97301541f554b78fba1e12a5ac6fb02ae1f941b583c7111620ac468891b030252ce25f83fd0e5d52c663d8c738a7a31caa57c76503460e5a964c7df0e9e4b22a56c23d054124ee2b485470dbe24ec8ea872aa3670ea48d953ad97664eb45da54ab8fe61d1aa54c7f5244d50de02682549047023431394369027208c40954a7846a214446d482191762082a52c7590a5d528e1d982d0a94303cc056549f85a6527616582d1074a0af2a4dc08d014d526628894950fe61f52a4bc1990a6d5256288870d0a110c3e0468627061d4b4e96994938fbe21f41e1549189121b9425b871b0a19462e8c59206a91b1f243e094858dea1e7a9d7c719275d51e601d80371d1d471615a819f072116762ce824a9bf314848e245a18786520c39542539c0a08dc70494851c4637c46fc82bf007a047c706948d0b4251e4129548f8ba21afc123830d28ef045c42345a1a8ee3822129c5a1108e091c2ce8599061a215412945a190a6045c2d0548d846e388c70483391c55522e9728809110d496692c8246a637086c98d548982461b0c2455487a87e23daa42c2370655520e4488920a85308ec4388844a6071f941e346518ed21942740c12b02a139762d485b90ded395e31486509ca3089498145a184a616841864237846e38123cbc85304a908dea148e09046e16742e294590ba2) (ReplayFast.packedGroup 6 0x5b6e2ea9660adb317b41f4555983f25562b6bcc2f05f62f82b6acc2905f62f72b69c3b10dda473218ed51706391cc6b208730acfb07e4b3e56798f9e59e29d9c2cb05a20eac15e44e189c24ec49d956d1847e0b2ab67c63b05955b3605f8110ad97174cb3056c98fa61f2c3e887c32a6e59842d48690ace716d4b3956bd8fa61f2c3e887c32d795b1e6eb82fb1a415b163e987d12d87025c04a8212ad832ce42328b30ad7f01641f655cf8df60f64ae784bead7b46ec13756bb891e1362b0bd617110d5ae61849156a65307dc99451b3862246ccb5bc20106ad5ad627f84f91b615ace0128150ad63080c1cc56af86ca5a8ab3dc1f92cf552ce1b594b2ad570dacb55568fad1e209ab56d0f527f55aae27d9688aabb1994aae56a98a7e062c65556a780c606029f1c3d527c62b9a8b4c54b22d24e4ab52c50d0b1d4dd69ba872ead471f6410b84fb02821b7cb42529f842e4a7ab50c3a72aa30c64aa8537b847e08f4120937aad3f1f3ca8b913702ca546cb1f84d8ad3b018c0bd440787b213e495188af1136101ab4cc46507b25a642c2569b8bca186ab4cd36b25455886b1090aaad2f08f414f5695891e1b5ab49c22708da1612b48c21b074645fca419658ad1f062c404568d8b6616e434856318fca58c2a59c1570df6140c11087e5074645fc954888b11a2246ca59559b842e566c1e1568b83f21652b0fc1650a1926ae11087e50f961f0c0aa968513561b64b0f5689828208841d1854d22fe566e445888f105620dcacd5687aa361362b42c1550dfa5862b41c3d909755a060fc84d4a63f0c6498f567f86ae0d540b0826aacfb082408a567b8412044ab3cc51109ad59de332879cac471534b1156758d021872b39c5bb0d2124ee111893aa6c31d449b05671832e0e9cb37c311072959b611e824106a959ae33995d38c8a574aacdd59b02f959a6493877eaccf15b490d874f126b235c49a56658a9a598e9ed83a103124d1ab30c5e50c2d597e2ff872cacbb1b6425a55098d165422afac4ef043e57d2b2dc319072959663ec86df0e55595e23492bca40348040bd56558abe489ab29c7d30fa2444c0a856518dd64f82b0fd61f0f3d593e0cb91b2ac6358c4aee564d82720cbab25c5ff0151592612c9642ac8f010c0a8485590aa08eab22c2590549590e18a835482c71354268816307d959061ea83d109a158fe12083d50daa170ab1ec31506ad58ee459922a81530d8405456398aa61652b1bc5530a5d58d601f807eac671f0c3e786eb0e8158c637d88cd122e1cbab17c5cf048d58b611f823d2a9d1cc688084d68e5b1cc43d5872caa7754ec14993c2ac570e7c3a896298dbe1dfab03c5590a69516ea2d82e48aff581c2bf55eb89ae57ac26856278a6e080426c52bd82b64af2b12c74f0316588e3bf927fa4fe06ca995d32b27f5556e1b5955aa57b0f6438392bca56b055427f87dd25690a8ea5a82a2ac43430c1fa90949f1b58847c64fbb817a11127c6cf8d04e63eeab10c28b04fe3d4ab0fc82b0736222c1e1561d844624ec36f87b126c1060e0a08182ac3706642ad8534abeb01b4afa4801900202aaaecd5d90e5558669ba872aac2f1bf4a0456158fc61612b09c6610d655846901857eac1f0c4489b560d82ca0d6aa5bd32b296d582e0ad84bcac134ac49d051dfa3be106a652c15502ae32928b4d1690b01581e8b494f6ac0b0c84198560380aa1172b00c24d0541574e23895d2abdb11c4af655ff8fba151c2c055fd86220ccaafdc5530b1d4af695e8452abf31f3c3e18740abef140c27c8db49aaf0dac1af8d56abeb055caee914da29a0602af9c54b07465552af8c39b066957be23595ed84465702af5c15f093557a6a7d8439244d579e12c82a0abcb055495a55dd8a06055caee55e384020d6aaf0c1550691577e29a852f033a46c2ae4c5ff0452572291ac7eb246a4372aeec3d92bb71bec25f55d99226246243bc22310ed575e3f38584abab05540be55d38bfe5722ae8c5550a69573e0f7845290ef4edc2808876a333466477146b98bfe140c35c55cd8ba60a9a9f2d3e500e5572e232956cab9313f4ae055c789d2368aae2d11302cd570e05c90feab831f9caa68584aadf1facab755bf8262084aadec6fd02aa4482addc7e708e255baadcc7790eea41aaadbc1a30336126aadac5110936135288ec181223a1caaad9c16506b15106a209436ab63189ca3855af8a0a1d1aad6c07b00a60a8235cc7e10d711e5e3cb8846ab57007c03d55a989ee1b7c39855a7886a4292ad2c4ff27a123e6314864d11f6240442c885111f2091aa1bc5e3286d568e28186b8ab43086cacfc3a322fd567646b8888a883214ca20541d80760784a2541e38076000c0f0d41d048d06e60c5934926ed06de774909307f642ea0c1c1b703c206e20bfc18303c605faacdc1e9036545b68fc916d05d556661f680e305d55216ac1805f2909555e8c09556ab2f0dfc19855958fca4aa2836c53908894176836905d0d36416aac9cbcb06be32a2ac8c1510661563e149827b1d39563627584f71819555eaab8112a5530884954558b80a21362ac4cbcb199613d466d55878ab21e72ac2cf811efa1004752557daafa30bc6da84f51bad560e02f826aa23f1bf488f92b6a80f1f941109406ab030884abfc3c329061cba6a4c15702aa3522abed57d185213cc609557d8a02)))) (q (q (ReplayFast.packedGroup 6 0x501e898972321be140ca0356adad5a4b429c1c2fb22fe43949c18b16a80f44c4b5b839b2e46088486f8a6f25631bf41b2957f0bf205541b295952562501ab5bd6e30c425b2c1684a6fad6e29baba6c2f917c55d2e3f28b77173a2d745b482210ade1bf41cf9409110e5bb2ba4c0cf019a33fab95d72b17355d1633386b296370e7c1d18b1aae7b0c14b9952d98ce24b62b9dc2a104c2170cb8ec3152e395cde17c8d26ae670be4686572d970a5c9e17d8b46ae4b0e941cb571d82a20caab3cc2290b090b9615482e48c4359e43109296ae3319b42e1570da1ca2daab3cd1310c421f3cb3c96e3854e0a8402996bcada7244c3bd56b7860a5cf2b04c6710f4521de3f1960910ed595eb83802ea9db0a8401f94ecac630be462a560585f234a2afac7cb2da6199cb7291d68393072411855a985f62c5a9aec13509353bc61ec90529a075afc26c4b6182720cc24d5c3a52c09260e3e587cf074a254618896b70729188631087cf135618443418951130659b477896a723ae4d7417c8999145628cc1b595f4930725444d5867f0c221aac31085e50bf244c43e58b612e6e4b644c18d030bf20be41129733174e2f445f183a32a271bf41b0957e9a07260c28182f92a260dac6818c47074656a2a89c36b1a0633c24c1d72905f231546778d2906be055403687df07465c9c9544951935619fc30886ab0c4217942fc91310f96260cb18895512a25cdc8eb8afb276a5c34b698b130746544c77896a6aa2750f4a898b00ac6326ac4c186830c221aac31085e50bf244c43e785032cae59b477896a723ae0dacb1856a78f861f3cb1e81f90a1a165ab2bc67f0f962d84b9b965725b31f2c3e183b125b1595e1b585031a062d8c58c83a32cad340e11087e502aa568c054824d123e0a7c41796a696c3008c8759065053d260e341867f0c221aac2f291310f961f3c588898516a22dec4c1822123ae5cdc2b780d52da62c9c5d183a30fbe5b8c5b08809110e0f0c681943c96c3054c0aa963d16c15b8e0c581892dc526ae2fc91310f9e438c86f97231356340c1b58503060a0be43f2911f19d926ae2f286172d9644c487185f90f9e340c86f97232dca0dac2819739018a26acb2b82fb07462c92b72c3b128515a7e1d7832c8c43179489887cf0c42545c832969f0d063bc41f69718ad3f44c43e786212cf3438c6815065807e01ea681d66d016a340a778c5e50c2219fc341969e9a07030c6d246218a221882537d73b16bd18862f2913104e25b9434986ab0c221a0c310971d20ca29bc1b5836105f22f42537c6830ce65ca4ba28d031de229bc899803f296a59e2b8ed6b52e59188689896e50c4250f6b8e836b28795c76588835f16c1188634186110d561a4c2f2913104e2188483285032e5941963e590651ee251c4313862920ae3f2c04d9521288a0afcb8e462196222e6c27f862120b15b9686f97232e4a4124b728d56ab5308943f282f92dda55fc44586fd123633c4ad48ce8acaf1f9411096ed2afe222c37e891b16b256a45b1535d85f2293a681c2f926ba33bc68196571a2d58c64ba896d130a58c44aa574783ee1652ba2c2f914955d0eb8a955517355d0629c9554ae7f0bec4bf573d85f233b2b9dc2fb16815cde1d7973705915ce65a982fb17415cde11f944d2aa2170ab9ac22d0b2d5cce27b8bd6a2f30b548bc572789f2343a778c2f91a0601b42348ef0ae1b13dc58356e396da5c345ca49ab962e2d04b7189ab02822d1ab71cb4f162e2d045a996e30dfa0e8cabf4b8f8d565b2a5a4d733171e2d22b90d7272e415cce17c9732ae5f5cbc5885727860a5c9ab99c3051a295c86b908b98971f0bec5c7572da2625cb4b9784fd2e630be45ee572f89fa2c32b96d72916215cae17c8d20ae530be45f05725a1be5c9418284fd2e4f0be468f5725ae4a13f45cc572589fa5c8286fd72521be0be46925725a1be2e7ab91d723060a0bec57f5723961e0be45ef572185f62d32b5ac5032d69544e37e957e9e933bc47a49058aa1f544ca87571f8c5251c2b8ed31f23915c6e18a86d6ae3313842879524ae2f4cd414f571597362e8c2a58b26adf70ebc0a681d4ac4f1f2c3e79626ad935a246385131ad9a5b243e79131017e4a5cb3d829d06b1584e3089612a2635b3403a96c90fa61f2c3e887cf2d7a0a8489896faae275bdc165571186c22ea25f2c36117c95c3e1b0899aae1b0e9498f5709807658ba537c35f14dd59e68809678add311c42338c04ad935b34b7d96cb0c6201d4a5696c905425af4b7487cf2cf65c22995c54b265547161d2831123895ba603b87cf015e5ba46d25709ac7a5c22b85c6ed062a0cb2b84d6e90cde5422b83c7d30fa204b4adf5705875e0b42922c22f24894e0e9c18886ae071fa41e15701813e5b52b7fc51120915bf69a08886adf702fcb7cc2cb05a25bde1d296f5a88a10fab64d6c90d2217bc15052c1a5821032b79c03d1e7d5bc6120813121e55bbe2db85bd0d215bb63f283c2add30f44b7456eb85f6342ab74c3d32ce65b9e06e845cadcb0beca40557f8fca55fab71c2fb04425b8610d8ba6adbf1f2c15f83952da95b5e6ab96d72b1b0d845f755818fca56026d2d5172781307e60f84ed0a0613e46d24c1fab1a305426f8c1eadab18ec15e56c7adbe5b1c28196d4adbf13fc27e96d6aa4b54948514f4982de3d22b6ed36309c1) (q (ReplayFast.packedGroup 6 0x5e3e7bf8f1d09523e22bc5d0052f163ae2bc6d7870a224022bc5c3f720015e26a929787a00a100475c457f843a15fabc2c5e52f07174c30d5781996a0e74620577f99b60bec64c577daefa0c0417a8a46aefb283c17d89f2aef7401480684031d715de6b3e9329022a542cb5f57779d7240341fe9000aeeb1bd4bba54298f961f0c3cf94292eeb1bb48eb54c38fce530abb9d77309fa13fc5e657739792140c66e57719daa41e42019072aecf19c4bb3576f86c22f9a78fcf1f02de3dc2bb6c45522c55dae79f976982de4122b2bc2412cad5d9e05f8b6caecb1af4371535d8daa4d72a11c08b28455d8e22e842103495d8601e8e98aebf1bd42ec5731a00a5cc4806575d89861422badc7e7102148be3f4922f24915c4682283f52081317eb888c5e8e5b1f9439683c6aeb304cc24b575784420dac37d957eae230dacb88575586c20dac5f75753abae17fc40857518bfe1aa2ba7c7cf0bda058cb6c54f5845208844d84d55a9ea35541b58becae9b34c41af8bfaae97062c29f94f8ab9311c4ae457498b965072ba1c9e30a7e2b6ab5ac35f19d94ec69d896b5182213dc615573b8fd20f1ab9bc4d709c15c3e1b5970e9a5f062c0c48d2eae671fa4353573187ea4002b97c22102f55cae6a9835f18514bd697a915aae5304a40a8572784525c763f5858522ba48fa794c1711e515c563788740ae031bc43a156fd88421172b71c7e90d4a5b5e9149246ad4f3a0436b566b8f620df2ae1c0b12b855326b3694c8a98f59b40b295b32c7a531ab18c323008935ce114822104362ed2632cd73073e0e8c6324d739ae60e74645561d817e10fab04c2af032e0eac1cb56058ea2062493f55d387620abc18c91daa80f0abc1d682c8a71b1d3c0c585450a3949fe93f878098bf317c1af8bb8a71702fca7d5383855e0e941645119a5ba44649684d55a9ea35529b9d38b271a375a699cbfd06be34ca4d5c9ab06694d7e00f81a4a2631f4c3e8863b057a5c0404e82129a0b0c14b9b4621ab522c9216bc6df09e6151c9af40ad85ae19a405686212e0902b616b8621015a199c5b64b7b8aba11125b6c3b105a11cb6a41872c949b140c95b48778a0621da524cf0501e23b3a056c2d70c42265c524862105ae02b4b0986810cfe170c3b682d70cd2293416b91310cfe0e9431082cb057a44cc00e96bd053d293618a91372d4d2926014866905a20b2c1d296d4932f19a4b684993847e0b1a12bc04d04ad02b605689932e6202b44c98a4d05ae1a0c524862126e61f3c10f974906d60be46288cf519fe0e8c0c487510ade45fc447888703ea05549a08cea9327188416b8a49015a4dcc34186930fc608a45b6974d05f22e9c4c9899717a62f542a5867b08da106a5b6ca490c420b5c05693730d0614041b582f916f657cc6248c4b073e2db25bdcc5719f634141ce8b6d88da556a526c2f91a4502b652482d70d0644c433987cf149a02b45868b4d173a2c8c5b48b77276a0dac58d974b03121d442b780d52dfa45fa056ca4d14920b5c341862122621f3c3f18229015a2bec57f8b0316262c1458d80d52e5e1d440c4854b0ad24e0caf940ad815a2c6c280836b2aaa14e43348441164f511416540ad96de2ca45be836b073a02b2526cb6d05ad292616b869322625cac1148b272e5258c4b0287dd0a962db452484ff0b01292617c8a4d149219ec67c4b6d8c424dca593d1312e560b5c34186210f9e2c445a88b7b01aa4dcc5b684ff17461d4459381890fd60e8cb8a82290ad25d0c9c1c581287a4d044725373874a1db633482d085af0b5cb04876c90ef01b40bf476d85ae1db4116913121c61884b8283af2cd60b1c11f961c8edb44c486f972306d60b5c31097050c620ebc16391312e42437cb9193832ba621dca229701047e5cdc280821f21c61f3c3b68a6f26e643b41ac963d280d4dce89882d70c42437cb919383043e5c8428095d32e6e21dcb8286450fc614e42c088e71226156c9cf877b0dbe5cca3b6c7e30f9619ccabd876d0b0214e429e85351b511db637e87e30ad223a447288f1123623cc448872b0eda437243bc2d7075e1884163823f2e0a44c4b9190df0a024e0c10f90e30f96065cb509671072a43c453796d70612055443b95e101f64dcaae9c21f0ce6574cb82560987661f2c3e185632c115b2e17d8b4aa7070b5c31097050ce20b5c31091312e46437c9c197212d9659ae1168621075e0b1c3e596712cd55b2e89882d721be5c8c31093832e420ebc11682c7047e5c14871961dac3a59aeb80855f03b558763e596a121e25b8a9c1d7390f964e0cb38966b16d60dac1cf961d170959aeb8282232cd5501e130866f0b854e0e111973914de0dacabd8b8504460dacb9c8a6f2af65c9a16bd4070c4244c4871938322625c8c16b913121be0c14b659736a49b153492656cb85f2314cb558d0c85af44c487194070c420b5c9c1c7cf07620b44163966d130618c433682bd002a0094b9d971d21e10b5e8989723280e5ce4898822121be1f944c18b1b27062c945a78b6b06d645fc43e82d6a70744c486f95a906d644c44c190df0c421f3c9c142d783121d4433987cf27b64b4418482d7226e0d5c5a481530ada1bec8c65383a1ca1d4458d82210fca45fc9c1888b110e2224154882b10f6244c16593db0c8a0c243be913706ae1b645a48153066213bcb5bc13902f9) (ReplayFast.packedGroup 6 0x5b0cc38c10b20c961b6703986d11b561be04c802eb0db381c01e98671cb212bc42588fd30da50443918e2cb0db174c73485c50b461934c35c69f1c31619e2d585a730cd61a6117807ab0cf130c1f7801f2361025604a809b221d105e2b7856b0c4e105a243c08d08310ab62b5856d0242121a0c6c12b005d024642c8091055a06343fd58658d860c3298ed5d7263a12fac31c54b07464a52c30c7e708355fbe06a97ee90bf08e442f5235845248d2c2fc6e90dde5422c2ec3b70e1e1f52331c6590cc5447e281911eb0b71a14bf4582585fe1fa4c12585380be614ac2cc60f0c12170ac2bc70d0e8161563fb86830b2a07ec23050e1a1c209bac29c5f507d9614638a84d6b09f16c42d4861ca8231744a08534783124d1c96846cd8da21b343ea4f7f894a3dfa88bd1a90bd25afc02f9116b09b17ac13650f58ea24b4487a877eb0971b1c36287d4a4cb0bfc112846924c961260a6814f23ed611e43e8378b08b1fcc8a9574b9b8e0e7c6b4520b81aa482a71ac3a32e9538c671a8e310425610e2e98616a5eb1fa4114847125e9610638587090b8560fe1e381ef111620ac9bc583d844a0d7c99392b6ae331974b8c583b8cea11bc35353dd844a4f7240fc225019e1fa433a846f103d60e637d84ef0e5d60de1048460a7bb4f740825835860a5ceac19c7f70d6d576e0ab84ef2bb54de610f9378a447488cb9d582d8fce60b2c18c7e108ee60b447488eb12362424393982f8f6e1aa2c16c22708ee1612c15c36b22b5133e267982980ba0fbac13c70d09ad609633b80cd261960862d885b93041608e2d385ab02c657acc10c49b003e0fb2141c28320115cb6c0a8c9b05f22cea7d1d73d2e590a0e80684051d7109e613c8fa3051e0a0c7a6581f8c6a10c2c0ec5f10fa9606ea9b8616b033600c30f58178bd60a7ac0ac30505f62caac09d33505e21a3cb6c5811967a0c14670580f847a0bca03ec019004201f2c06c2251ea9602e11283c4a52708943f4929307895d463f09750afdf19f497e97ef05c54fe62df93f8b013234c45995cea4db089493680fca7f317049fc802eb00f5d4c22d58058d921252c01c29f0bd6185ac00c5b30c2d5ff62d996beaf7f5efc80557f9866a0cac3658320afeb01f4027805508c109e67fa82791eb55d4e1f78059221d5b2e66685ff1995547e2ff860319b14ea633887a496cf07ec10180bb2a3e5bec0a793de96b70c0433a84670d512cde3e587bf0d6118063f084712ea5158e3ac87570f925fccbfc8b9516ce2c841d985630f4a1bd4bfa8b810db22e4cb65860116151cb606281dc8c031fa44bc822109f65cec396888b0c02246c59b872b27521bf45c594c716b52d9e1d8874b0eb21d6c5b3839d03125fcc5c996cb2492221c43d837d0552223c41b821b17020b3405281af02822c2abfcc7592fe62e4cb65875b16ce5fe41d897fd0ac62c841ce8fe8afff1efc3e49714aff31d644bb89790f7e1f24bfc97150c2618348b357fd8de25fee1d887a4aff31d6459b836716155fde00e944eafeb0dac58557f38f961efc35a57f18c1e18248b357ef9166219abf6c60b0c22459abf5c7f50b2d5fa630a880b8fe61ada0a5c0f1101601ca0a2c14b000a0512bf3c5e90c355f9661a82fb18815f8e2f29460afc30e7c61b57cf87a25f3abefc36706ba2fb2beec39f191942c617490b0af5b372c6ec854519115dfebd6977eae235c4482657db85f63272273c53b09cd552631d9548af2b073cbca57d98c8a3e1aae8c7592ba155463af9550ac7b1c4cb1e56498e265922af0c3652bc14c7e3b2931ea54719f495154038e22500ab50c75f2d4156ce38c95b2ab0717d4ac153ff82be4ffa9cac7612729145e2b5851681a3021c06845198ade1462986c4752619562e02a958aaeb75d6caeb4fa39f4609d47b354858bde5212bebcbbf06b200fcb3d57d58d565e1213cc2791f315f4e1b3836918295f467da82751f015f3e2f685c2a403088c9004857802e007c03f429b8536215c4454adf959a2b7c23e8abea03342241fc90a69f1b3e3480c57cd813e0e2409881a4aba7574c8cd57cb8032008403f57c980aa546abe3c5e50d21571eae38daeaf8b13d44da56538082594abe1c18124460f02be0c5ed08aa52d2858c0532f413ece679839d18993c867d9978f1e4209e485890c29e433c7479082791e855e4ebc98f24af7f3c942589010af7b0bd41808d0ca0333d8480c82791f3d5eee1b48c2aaf7308bc8b757b78316062465857b581b60432bd9c5ef04d15ec61579724ab8f571c60997af89ba3072ae3c4f52b8d5eb617a83011a3d217e317885f10d9485e3f392170d4d5eae5e597a985f62ef2bd3cc8f05f632a2bd2c31123b55e8e2718cd0aa9b1f9caa6841aaa9317bcaa4579f8282566a7aacf55248d5cce0388180a943539c2338471197d4b5e30286031b6948a611094a09f531bc42884f55a4525cca757c09325ad3aae64a82fb1995202e40582429d530a347554e9d866a5ca41964285850a3abc7548e9d05063a82757cf55051e09d47574f55af3e3b4a142c28505320a041468f54850b3ea47a782851ee93ea614882771f515e862f7826aaf3f09e475656e58cda5b92bcec4cf0a6d5e6e82884a9208d5e6674c8eeb09523b82bcbd011201212bc792579580863a02761cec3051e3a7abc9d0110952401abc8c6bd0dcd))) (q (ReplayFast.packedGroup 6 0xd7c8908cd4a5d30ab473684a50962394c6fd84c3025611849748e449c1715ac2b485051b4e15bc6c68ad50d0645846f784c309960f946e785c31c1639fc2528e869c1715ac2b48c2109b607c43d786152c7a3354bef807125521ddc71b48978ad20d8c242856b0a0a15bc6c68ad518420f4c26d812f1cda07c43d780eb08ea01b46e586830fe6225c6f78dcf0eee4aa41b398570c2a33526f7c7f30cca1e74bf886ae912f3a1c6f786150101121626d812f0ade15ac0f381f10ada15a46c18dbb090a36f49f9933130aa2e2c63e83d71832367c036814102f620b444e840a90470dac0368d90890b15b42b585691b7615bc6c184db025e1ee40f384851b7e11d460c8b8b06d64abcabf8d911b82018c1d1932f18f912162b585690ada36eca54847517150d8e2b7856b0ada15a41b18435086612146c18dbb0b0e176c6de8475248a2e2a2edc56b0ada15bc88d8d82890b15bc2b685690aa610846c24363886639a421a8df3104615ac2b4836329ba04bc73282ad0ade15b428286170c3e176c2f485eb04e23914705804d07c6225c70388512e110d8e0978e65086610d4411848507a60ab41b185052d6618749998685015a3862999c58726655ace2f4860b1c8a0fdc6f593a3010245842184363825e399426d82ad1cda15bc2b585691b1a1a0cb5983630c1214421b1c5690ad62b541b185c2ad6715bc2b585691b1a39a46f981f10f5e18546e68e19223603dc3f78b911b9e04443ba8c2100c60dac95443639bc215ac2b3856919aa187439f8c210d9e38b489b83631a9953aeb3086170bd21182a6ed86b1b954ba62b585692cc25a6c2828dcb08ea0fdc5c890f31bd545061b58d90a243531c6a64d918f72079c0f887af224122f63e7845509b122e63419660916f132c22b8212914715bc2b58d78898f131c24e910102a2136409485e90dae170a411c5270a4212141e9812f055a39b42b785670ad210cc2a98559084239946f08e531cd22a7c6bd8d9709521dd424e86df1bf638f46ca83230e7e1b5c2a7d5370b85131e00c802b02a1127e00a96b2893b179c38885c2890b109c736856f0ad615a42118d8d0a0a15746bc84799b1e1b7c6c8412f893a4e94242812f1be6131c34c856f0ad2105c4518403116e37ac23c8055007e4502097d3a525d239b42428e07080637ac24f8dfb30ce04ba24fc4031bd6127c02a86990ade15a446d884f1172450423c449f8d3215bc2b480411bf6236c42788b9104611e224ed3a525d239b424286990b92378472f854f0ee6394c3258e49080612746f544859cd239b49748485087210dc72f83f5080639146f5803f00aa22f424f8e53098650cca5c85ed221e037403d449f880637ac1fa8e45093e381a45ec4a5025f04bc7294485890a37cc7248487117a22aa9d2c3f51c89121673692e9274a37cc1fa8e45090a529e2018dea890b378424e8e53090a231445ec851117a381a24ec0550ad6159c2b68569098650cca5c85b30842115c6dd849d0266005cc3453a58866397c25884a51bf6394c1fa84031c8a37aca0c85b328654bce02092f2a5d30ffc72c4e83828249fa700ce01095e3a0a488c4ab096237fa410c6350b8518be2b7856b012618bc20f474985a650e2097c0551bc250cc26185b3297212548d8819d002e04bc03d8509045e542a24fc4851176244446288510d7a17244108dfb0e92127a73ec1a703c5192e3138417220e192a46fce7d09863a0a410c03d1041230e00f8150917b537470c44c7886a3922156c2ad1cd9121e2b7856b090d12162b5856d0d7a1212156c2ad0b4e15ac2b68e6507ea100c1ff8e451bd6396402a94310986394c35e84c7010201ec1388031008237ec70384a9090a230c12444c7855a39941fa8e45080637ac1ff8e590b4e50c42618e530d7a52d402a95790ade15a407580dd098e386435088df117a22dc23c48df8ad615b4246811902424e946fd4821a9d60922263c6bd1bc216bc2d6856b0ace15b40d3822b04264c4c01880411bf612a4242882102910ab62e98e69055a39141f983f71cb237ac2638847109e212c3fe88b911fa105c72492e91be6237c23a864f0ee661ca46fc56f0ad2237a974c56f0ad2208c46fd86b08f1208e07b8e18898f174c7348e07098e481c6f944c78ba639a47038de10b5e16b42d585c50ace00fc46d8dfb1046397c2a78e5302563a048d881c30376131cb61932c8a9f15ac2b686bd094a153c46f8484904700fc0e7815110ae1d2613882448a9f15ac2b48773094a153a156ce071046394c3a48dfb09520ab4a5388c48e93208c72985d31cd2381c2e298711bd600dcc368df325d2017c70582770e921af42b5856d0ffa22ec20b84851c921294c39c4351cbd61b601b86bd0ad615b40799207108e213c45d8815091a003c05352e9806e1af42e2804330da4ba2c38c6bd0ba639a47038de10b5e16b42b585670ada554c02a804130ce37ccc39802f0232123445f88a5082e392422b9871222561ce02a80b120c961b62d785ad0ad615b43fe88bb082e12347248119013600bac33c0410d7a15ac2b6803b240e211c42788bb102a12340078119227344e405548238ba639a47038de10b5e16b42e285a70ace133cc338e59080237ac02a986d1bf60104095802f010a61cc6f9803b240e208c427884b1c92205447e80a1014e383c23a913cb0e7) (q (ReplayFast.packedGroup 6 0x381e0ce81a103ee0f4401780b922de43ccbf38e649b2b1a0c3e581e70ad22ba46b88c892a1236546144d978f96079c2b4897b16462da4a848b0d1b2b1b5c0a08e709b270ab41b1848511be15a41ea85090986123c22d96e70d0654244bd847515d1364622d96e70d062e3423a8dc29b1333fcbae8d5d88b611743e5933c99ff14bc29887cb2699237e2ed848506c604bc1568e6d0ade15b42b48d85153e2a8446f8d970dbe36543868cff1cca35742978531134208046afc5e909b13576736812f0ada15a42b784851b0a176c46f8d970dbe365467f8e65180a0d8c26d848f0ade15a49278d5f15422a7c0348c6d24d21d84c2c951d017a10f2034c54d00d133fe2b78569090a15b46c28e6d0bb6237c6cb86df1b2a30143868aa1153e0d8c26d812f055a159c0f687af0a723574292848f0a46156c63680691abe0ed46c48d931cca1cfca9b81df0b8643c48cd863b087e33fc1cb80a507360bec98d4d89a3ae5262034c14100d1357629c856f0ad212142ed88df1b2e30141b184db0ab631b40a08d3500d2357a69ac1a3254101a60f681e703e21ebc1d09605036601a491248df890a0d8c09785590eb214bc29a82050ada15a42b78d85091e13143ac8aa1153e159c73285110e7e1e7487887d48bb712142b785691af612142b685691b42237c2ed848506c60ab42b48d13956e2aec6d98e3d0eb2542424785590a5d237e24288978ad6208e2b48da68bb712142b585691b4e12142b785691af60ab41b184850bb615a4411845b07a22adc71e48238d061f2c3e782ad06c612142ed87b50f5e15a455b8abb1b5e542423a848f1706589c29794970a6e1b5c06e83e70a7231d40fb81a103460c24b2b8d6127b602e41d0887b124e1e04322843e8c97123ca8445db890a15b42b48da0890b0d8c2b7856d0c96121441185db2a0e35da411c8970ade15b4a838d8a8bb7208c3fa8485272e192c1b184db0ade15b42ed81f703f207ec2c485350a621f243e58499221e0d5c6008c691a6a22e61af96888bb7121441187f52c7101a603480711c92105c4558e0710a258ba242c8230fea192c1b187b50ade15ac0f681e70f5e15b46c18d9f1832444468984850abe14e42ae8c7d1b8205041d1924d24fe20d432288890bb60f1417d8dbc912f1fc48a048238c9639b441185530ad615b46df855d1b3e1b7c6e048238c9612141b1950506c6493c32584db025e1ee42b781e70ada36246ae8c0106d655fc6c8839f00da362c9578b728c970d8c26d812f055a39b42b78505112e208c32588b91cca386c23c91212a52185c30f85b10bce237c6048d9d1b32489ca6387bf1a7649a41af96c8a24339b42828897055a04bc26d83631046192c45c8e651c3611e42b793310fee16540fb93590a6a1d8446f8c711b3a387e2a68e5e9c37443c22d81fb07ca16543fb86169173192c73682ad025e136c1b18505112e208c2b585530abe11e422f88b90dbe309c6438141266522e6736856b03da079c0f88dd5184a32145ca814108ea01b46e8817b105220d492687750cd239a2325ce6d055a04bc1b18505112e192c73244798ade15ac23c464b8ade15acb308b8f0bca1a4c34186850c3a02b470d8e210b9a192c36f87731b1e154c70f48238ace1574957926b1cca07ec89088231172443a411c56f0ad62dd46c78823180545062aa97472ba139c618496629c7b116c88784c307ca080c4d085369bdf589c22d4d5b970211d46d449a18eba1d842e14897912e1414097855324f9225e282812f0ade49f444b95071afd225e09784db0a0a0d8c93e924f0f7215bc0f3950717fe356c1b58d912afe01b41cf8b71255e36022a7c683221d14b62e884a50eee5e421b1c12f1cca0d8c72f856d0ad215bc44b84210a5a361454b836307a604bc1568e6d0a9e1fd4a548d77272e2dcc63484750a9a361c6c5955d1bdd153e2b6856f0ad2361426d87b90ace079c6c491211802362c1b587772afd14b644b842106c60ab4736856f0ace268471b852d0a0a44846bf8d9d0a9e15343bb8c71075e38f22a7c3631cbd14b61b18e5f0ade15a444b8421134236546bd8e370e7e2a7c21383d3055a39b42b384a51bc2394c296848f0a9d268671b89a10e3614424d0c71b112e1084213836307a6136c09782ad1cda1ee42b7856703ce448446f8d8117fe0dac6c8957f00c60fdc036877716e2379c738822f0bd25de246fc2ad0e3604bc73686df13420dac6c892e907ee237a890d26b0fe21d640fe9677303526862b785671816268493587f10eb212740fe87d52aba606a44bc36307a6136c09782ad1cda15bc2b581e7090a225c8908e3724fa45044d68c03184a108ca6e86df093a309c95794c716162fac23a951318460e6c33287a4a2830f4c156856f0ad645045708d8f084612749ba96b330aa59846e8846108ea03745ca56b38ad615bc6c7812f055a39b40f381f107ae0f9446f861702fa4fcc4168b95113a01b420554dd8c3e18742f49854a6eb0d9c1af8cd9298e35428a0c12f228204bc73683f711be4cce1b592e98f72079c0f887af26e9237e25884a911be39c293ec4db0ad6228c6d58c0f06d63644031806d24fa2e02890c8970a2138de0978e649c17037423048979cda0ab40978363090a15ac2b485051b4e39942b78d8d084a108c56a8c210e1a0f4c44b8b9101ba382c9748e3706ce) (ReplayFast.packedGroup 6 0x135422a950715d211d44bd80692a1614940cac0bf087901a62b495072572277c120823f03ee496c1cc89b115da2a1427c8068825f065423c812f2bf611e40978553032a11e40978e1d0fee1efc736856f0b2207dc11785351b2235f423a8b709c3f16cc2db83e51b113876097950708f138660ce802e9b23396425584a11cbe1484729412f832a04bc156448f891e3862097cd91025d386638881629b2317a471b412f825e52d40ca8d929b13542422d846108560824c2885c2825f065409782ad9cb20fcc722412f88f210848888d9107ca04bc266847907aa065415685691c6e39bc6c48e1d221e037470f97211c31387e6f085671c3e4ec2737c1951cb1387e3f986150faa01f44d04e1d8f861a0c3a196609b2311e40ca84211b2238dc2f494311b2536462b685691b2104be23c8421025d364e72c8d89880237aa097c56d0ad2362423c81951cda364c09785370406443c3e787c31b421b7c3a18dc4825f11e42b685691b122b1c564812f055a1f2c4d0845b0bd2399270dc2010412540c29b4d8988f2065466a8d890f9e381e3e5845527d613526c4c4791b12082487b4d89832a335423c84d50f9243dc68cc20308ae14da66ac4d309a20824263c7cf08c111e60ca8479098d192e1b2911e8b171f0c3a144c78ad615a4242cda7184213e472c4479832a15ac0f681e703e215b466a84791b8212146df97eb045e08b460c8b8b18fa367c27c814100da0e8c912924c890b15b42b58cd508f2370473686df1b3d11e666a8485032a04bc1568e6d0c96162c1e88d7908f20f9468c8e650c2e4fb434181f9045a443c26a8423084a1f2424e8d890032131a6bcd7eb0e1a5a02325cd790c95365696383c28c97065424284d503f2165c3fb97eb09a233541568e6d0c960f9430b8e369af306542b7856b0f821f3c2cb81fb1b2a443c6bc4d95832a12143e0859703f2134c1e887150e1a1c4466a82ad1b2a39b2700d319078537961b5850325d136562b5864b15620d8a66ac1950bb71fc42ae858e8b1715bc2b5858b03f207ec11684d7304e1f3c2308d791b1e300c635814109f64cca2c5d7eb0b2e1f043e187f109ae60dc3254485890a34640ca812f055a159c2c5956327de08bc3e387f50266126c2d98d948b1712140ca8e6d0ad6162c2c787f50fee1fc466a458b890a34640ca82ad0ade15ac2b3855f0b16165c0fe85db1bca300c6358b751af213e40a0806d1bfe37b40208e809bcb1a0c6f245db8bb612140ca856b0ada38044888dbc9c0306542b5856d08ea2e2c488c70d27c1176e24281950b16165c0fe855d1a320ab4736856b0ace192c2ed84751bca1a0c4884de587aa1b34230910f092a126c1f284230056170a2c5c4850aba346409782ad1cda159c3e187c70fea162c3fb864b0266118424b83e51b2b185c7324d19832a39b42b581fb2fd6165c3fb87f10c96037466ac5db08ea24466d48dd10dbe374a325c56f0ad611e46bc45db97022e5436f8b96890b0f540ca82ad1cda15bc2b5856d0ad236ec6c68ad5090a0f9c1f284cd0bb6192c10780dd01c2115c5c884751b96244466a85c30cae030c21f4cd58ad6159c2b48d950d9a1fcc6e649118ad215ac56a856d1b760f542b3802f092604ac2e18da71222195c4928e01087e03142b2464b8ade15ac2b48d8d0bb6443c2b68dbb090a13341f283e715aa0f540ca812f055a39b42b38423084a170c3688493005e39943258d951b9a1fcc30a87d530ba33541dc8e091a9a093c68c4d958ad615a46d385670dbe13dc6e78de50fde1b32325c5690ad6372c30d8475172202e42b4856b15aa43cc08845db8ad615a42b78d8d032a1a0c3478dcb1a32369c61082fb09f23872242c5690ad62b542b78d8d0ada36ec1ea8195025e0ab424284610f9e1a0c6e58c2108ea369c27c8b911d0a39bca9c969b07ee1cc403b8dec890b15a42b58ad50ade36342b68dbb032a0ab4104985109ae1f3c388845b06c7108c2e141958ade15ac2b6856906c612143258dbb1b1a0654261845b2dce1a0c5c884751b9506561b184850ade15ac2b4864b1b1a04bc0ca910f01ba2e4423a8dcb0bb639926c4cd951ca5176e2b5856917223084288806d0c2a02046f541958ad2192c242856b06c615b46dd856f1b1a237c1f283e7099613248888ad515ae176c15687cb0fa61a0ca8484591b961b5c23a8b911c0e542cb838d8919024c4c0ca932f008243cc9398cd52fce3c826c4c56b0ad21214325856f1b1a1a0c6e584751722176c0d38d889c0f08ac6c4d7670ad615a46408dcf0aca387a46fc45b08ba1f3c10484d88c97237c2428363055a15b42b48d891c0e0f5470d8e711b8e2bb43254e7191be0d8c73885591ab939c6242975d1c0d386e2b68569221e116c10184c324b6371a703cd8911be12141b182ad0ad2364c6f783d11c0e443c71e820315da1d6429b4e0786c61f2c29b88df090a36246c98def0d060f9c67f812f055a15a470d84750ab22e745768e069c370d8c46f8683090a362467f85690ab237626cac4a91bf5364e67f856d0ad215646e34d89890a14241b18d931a6a0ab424285db11be362426d85691bde0f446ca8e3d150a26c4034855b13bd365e0a096649b2b0ab424285db11be04bc1b18d890a72364c69a8def07a213243e594971b2a14dc34183e709b615a423a8d971c0e2a144ef80691361))))) (q (q (q (ReplayFast.packedGroup 6 0x2b242b58dbb0db21ed42b381ed03ce1ebc37986f10dd6371ca8488c9135a077c6b48b8b124e24cc43d889106f645fc184836706be33446a3985d06aa09844d04b8b8efe1df429c864515c3108421d49ad8f924ae2464c56d0ad22b1c564856b1b760e6c464974a923f15b42b48ac7159215ac6dd86d90f6a07b40f387af0de61bc43758dc72a12105c1cd83a11ad22326a5782b73082077a0ced507033920863ac85550faa07f42ca46af8bd250c20cec0690ad615b46df8c1909f21abcb9a956318fa2e2c0a0847500da06746ff8dbd1bda18548e046af8ad601a42b68c19025e1b643da81ed03ce1ebc39e819d171646e49578c7d1b8211e61d18416833b01a42b5856d08ea36f434194c080d304bc2b5856700d207ec104820f01ba067423c86af0b2e14142ca8b9508ea15746e886833096514441086f68d5f04bc2b585670ad22b5c56a8b911b9a1c3423a8dcb0d06612c3ea84b30e7a1abc2eb86330b860f942b144b38e1a135424d80170d0636446c986152fe911e62b58569033a01a406e8479172204bc23a8dcb0d0612cc452c5d71043175435744b3841e159c097856b0ad203745c884751b961a0cc25871b24761bda23cc82100d207ec2ca85390b2e136c38d80e501ba083c104812f0db21ee43d788a50bf21c9c48f88c9135a175436c8567096637ac23d807b09b2237c00c87c90d8a1c5423c911b303526b61fb8e44914b158c410c06903f6165c2ca871b01ca0374107812f0ace116422b84c930961f54a2887890dee175421f9065100f529c73244cd878e520c39444558f92133468c419daa0e06749d885111cb106760ce842108b601a4101925b041e159c097984b01ca037410487b503da079c3d785690e1a077c3ea876108aa1354291843d20ca364a22ac3e507a2541c21086d9098633fc2ad88a5100d06760348209025e1f3c22c84d7033a0e3639e8562833b1f3c034820908b2136409786c90406496c45b86f680d30e3487b8069135a14441c687cb00d226b4b7e84c308aa14dc0ce81a11a6a33fca4b86830d0e0f9c09786d90f6a07b40f387af0ad2156441088a595da26c44ef88a5150920861e8802f025e1cf42b48e2d018610fc2eb97cf0d96208489b972a95bb16bc2e086f695b333745e48ca706ca44724d6d507071922fe88e84032b01105e2a68416914b15341d08417a68a49321c6c069025e15ac20b838d221e1174343868309860f9c45f8505114a2b846e897cf08ea175cb0e8b94914b04bc28296db0ad6399420185ff1ca637ac61188a52372594c64181411bf522fe3418687025e15ac2b48ad51b965f3c23a85d70baa2e4421f843b017a5d7c2b248bd8bfe39021c6c3d3082e01a4097838d0936130c01584612a1222de2ea856290e3175437b45fb8d160f94230438d80d2105c2fd887108c20f941c64871825e1a0c22a96db0ac74e94732438d80d2105c2fd83d3025e159c23084c909960e341db87d50c7a158c73285d5299218722b1c06908c213242b383b70faa18f41f38871082e04bc2018e531bd622942ca87892c1e1d9a1c6c46107ce01a443884170bf6158c2018e531bd60e34452c589045e397c03d84a7008237ea1c6c06908c213242b38de10faa18f42fc84cb082e04bc2b58595116e51443c486af1cd21d9c34c9399071a308c6e88c831a9e374c31796a28ac701a423084c910e2105c2fd84db025e15ac2b387af1bc239943ea863d07a6175430b91c90dee170c9078787255e158c51a89ad14c60be4c1e487180d2105c28885fb87a604bc2b585690a0a2b542fd846107ca108c403c6f30b8517ee56a83d30de6542220bc069025e105c375812f0ace17ec4388807309521c62b585691b9a04bc36485c10b7e1a0c22a88bd2db637449ff81f908ea16545ca8425086a5ee4879951f1cc917ee3d781f103ce15ac3dc812f0d96136c36c85670bf6201cc2586832db618bcb0c8c230bfe3992317c36b0c5d201e36486cb0d7615ac2b68e091bc63774091848d118a377c43894da8bf715ac09786cb09b614442fd8e2d0c5f44dc2fec36117d517ee0a0836b025e1b643dc856b03ce07c43d7872b123e20bc0c0937900c646e45909227086a5ee220bc0692222443c341812f0b565f8c20c86bb0ad615a44108dcb15b22b742828dd10bfa17ec3178e490c4e201c20b462f825e16acbf1862f083304bc36486cb0d761062317c12f0b565f8c410856b1ba21b2436586bb0c0a335c71280ad0c5d208609786c90d961aec20c86990d423894317c62f090f15ac2b68e491ca637cc091848d2216121a317c56b0ada20847248e531c1e048c246910b0c5d20861618e20883315ac2b68e751c5239fc091848d117e229420b862f090e3a2470982c31bed01a6097856f0ad615b42b480691c6e1f3c34788210d761b2c3648cd509aa115410081f90b2e308427c8e731cf6389c091848d117e22943178419090e384404296df1be920863e796412bd60f9c09788211c0e542271bc069025e159c887846104160f941f388211c0e0f4c1b148218ad615a400c8ad51b26558c03d447987a6175c410406980d243da105d84b0d921b1410584d480d3387409784790d921f3cb2086870d1601a42e14e1d825e381e2ea8d919cb20ffc73244798f9e381c66a40698f9601a410084212f3a1172034c6830fa61f2c3e7856909ae) (q (ReplayFast.packedGroup 6 0x1efc09785670ad24d4421092b90f22443c37b84190406037489284850856376423a8b9c890b36bc23a8b82885715a41a4806909661efc09786d90f6a07b40f387af085604e419383292c460e54632442b8ad20d242598485085512ce6448475164512161b181411bfe0ffc701442b985211d458644198fe61fbc37b436388320d26a8381de83e70a7430f41df80d210ac3f887f703e6077c38d819d025e15ac37b85d51c3a161c2b18b8b0bfa44dcb07935d064a15ac1b585a1184e308c1cf88bc83e707cc0ef80690ad615a424283491b9e1fbc1b18dca8693077c26689211122245c43981f300d21efc2b581e703e215a41a496ec890b077c26681f300d204bc36c87b50ad607c43d78569096612146e544b38fde12cc6e744cd825e1b643dc87af0e560ffc39444b38f7e245c48c887312261df41a4c39b07460e7c6408d6b21ce59c418483491a9912162b585690ada36ec0ef871b00d204bc34984750bfe1fe45c8878f01ba3a242fd85d50c2d07ce0f980690fe21fdc0ef871b033a04bc37b812f0db21ee42b581e703e21ebc2ea8e1d100e136c031911d184507ce03487f103be1c6c0ce812f0db21ee43d781f309b61cac37b89210bae175444881e70f5e0d8c1e386a11d110d8e09786d90f72079c3d786990d3e13320f9c0690fe2077c38d819d090a04ba0efc06906c607cc0ef436380d212cc0ce87c3025e15ac2b48ad715aa373439d87f31b96387423a8b9101ba17ec1b1910e83e712cc3dd87b50ad607b40f987f50fee1fc46ea8dd1184a0d7c1b38d5119b244dcad9960f0612093412c8d6f1a3a0e7c1bd82fb10fe219417141df80d2077c259c56b0ada15a46dd87f51b7d077e034856b09661fd40ef8c24896701a43e387c30f7e04bc2b585670ad2373439d91251c720ffc71941df833a01a409787f50fe2077c242ce1d0ded1156117859083bf01a43fa856b0fee37443f88dd5033a04bc26d858717161bdc23a96890bae2e547dd8c84833b01a43e0812f0db215ac2dc85ab0b7e1b2c0ef84550fea1fdc3f8848509b606745c584b31baa3744612847526ea2e54b449257190912ce22a8485025e1b6403486cb03be1fd43f884db033a15ac31784b28bfb0dac2fe44b380d211543f887f5025e121436c86cb03be136c0ce8b8b0fee16cc2d586170b0e1b242b588231ba612cc61348238f721ebc36c872b124222440f396ed07360f1c364856b2d220e7c2d095512322320c15782fb189d16862b58bf91ada12ce2ff8de51cfe129c743419d8f7215ac0f387af0ada37046df84b3033a1682259c56b0ada0e6c1d1839f18fa439c6b344878efe4b14b76448580d211543fb87f50b5616cc30b8d9088ab077c215c56b0ad2121420cc069025e1cec28841df825e1b2403487c30f7e10840ef420ba58a0f120efc45b1a32443a034c12f0f6a079c2b4806903be082c2438539085616ac36386c90d8a115446f8897292e34d470d8d1909aa443c689868318ea35846d797e3074210643508699259511560ef80690ad615a42108da68857082c0ef80690ad212cc22a842b156e208ca8484211c79208e2b481df00d204bc24384b30bae17548aa8daf084204bc2eb85390db21ed40f681e70ad2156c2ac843f18ea36cc05283a3184110ae70e820b096611540ef80690ace15a455b842a88ab0f541e983d11bdd10aea848e1f1b1226842e1842b221e083c22a87d48967077c259448783be121c259c56b00d2208a243c20b03be01a40978569084233fc6ae83d50d920f942618ab7090e4d3c4d085d70875121e09786871c0e5f3a105c1df0ada15a40348da083bf121c0348beb2a0e077c570859703f203ac034812f0ad6159c6ad86830aba082c45284b30ded2b86034856b181e558c5704c0f80d22faea838b8b8ad614146d58c0f09b604bc36c87b903ce07c43d7927d06d6100c88e41df80d215ac91381df15c3541c5c041df890e163c28284db00d204bc36c87b90ad6079c0f887af2a0e303c6d5806d03bd121e034856b0ada541c6cf41df86d644720cec56b0ada0dac60c4069833a01a40ef871b2d4a121c2ae81de890f15b4243806903be15aca838dc0890f077ca838486923f0d84b484487833a077c03491b9123e121a2b1c12f0baa169c40394310ac5247e2b5856d2d563062243c56b0ada541c63e41df833a1c6c034812f0ad615b42b48dbb1716077c2438c7f0ef61bdc2eb8ae08ef71b1c364952e890f15b42b48dc70ace15346f384870d06612c45286f6890f15b42b4856b1b761ed40f681e71b86371c36c842124a235a41d094d91841077e034856d0ad22e2c6e3856b1b76067438d812f0db21ed43d7853903be1914a28877b0d761b24493887b123e31fc21084391a6a35a424393da923f1b1c2b585690ada247a0efc0690ada15a45c58dc70ad636ec09786d90f6a07b40f38beb0baa45546e185390842156c21f8c7f014a30841cd83a11ad2068c69a849903bd30869a4919297d7067438d812f171601a42b685691b8e15ac6dd86d90f6a07b40f387af0dee1b24210855b1a6a31fc6b483a1082e306a5c5c56b0ad215b40348dbb025e15642b585690ada36ec3ac84212bbe1b2467f49ad8346077e3b28394833b06742b480690ada077c60d491fa57236ea0efc069033a37140ef812e91931d9495c41df8ada15a448f8c7f158e) (ReplayFast.packedGroup 6 0x411407b8f029ba3411c25090509b9b3d1c2558f4087e317c438683f09b8f08fc02a83d1007e61ba6e2c70d09a9370617a82ff168d36fe07b944a84ff36fc7a8827f1f0936fe14582731f6d35be2dc8d6e9b7b0c0417a82ff169d36eea7f832a9b3f0f4411e85f51b3e43e238fcf750e3e3dda6d5c685015905a616880990591046e0b4811b29c910be217910e9b3f58f42e14d9d88723c326c9ceaf221221b26c8d58321f2217489b91f89b1f13bc0ab914d2bb5362e06d82f09b1303742a74d8788e24b8caeb46efb0be1bbc8ba4d858fea1414ab14d83844e58526bfc7192c1935de290935c9adf0acc50b4d6d8c1e61026b5c5b30b56185a6b4c26d112a015c8864d67808252fa6adc04100a60a7403f4d51a48604026a7c39d249135360c483a1036906e62a281b89a8f005401f92789a330d7c9884d1386020c1459f48f98b9e09cc16a869f11f133fe06281da99ab069c24f4c858b72126a63fc88f116611bc33a80cf2566033c237888f111a2074484810330760294322844086ef21f41bb4c7d8aea4bfa638c5b30b561872634c0c52e0931963678320989f1fdc617c6690d69309e06d94fb0fee4fcc21c86b49843119c6044c19860a11bc7aa4c0f81b64e2a602d6e52ba51c161d282c68e0321ec2a5875103124b441d0940927f643f49c987010e0a3ee25fcc6452e092fae1c08320975b0a745c782f0972b0e94a99418d9aae30ba083c0410319040608081e5020d2e2e3f0888b111a246c484982f0e5d20fe0aa883e96e708041ca4b678fbe062c2a2931a95c3089418280cf2426540255bc39d249206249c249218ebe596a48cc2ff06d2456a48bc27504ee3ad2467cea91f3122fe3878746917b13fc2c2481185fa19dc3f3982d08ee2042291c523092922debcd8f2a914b44dc28648a382fe08849934897875e4f9a449c12330c921fe091947730c91ca617a872890b718543594823a0f241cc1fa90709043119c33a92bc9027183430985c2900f1f241ca47ffab8a084a3e3c43d303e11123ddc5b70b5e185a3dcc5cb20991ed61b38c2e8c5b16c42d486168c0f08fcc0745df8abe54b22b1c3b90fee1a143ea42558c2a52aa129c3b702ba56fc11bc70f06ad01268eb86b0800309540008e671c0a173c02482c90ac6094c11b8e231c1a18a470b87b51c1238ac19c8245108e0ca442c81171cd60aac00794ee8ac7012400094de876b03c405342559c2e382413d8e2a81eb173ca3197088093385c7048e0504e6000473383b9076a5114723862728f651c2000ce1700020eec71540019c2e382471d82c11c1a1ed40008de9009209f41628df128de158c70240019c2e38ec00082c10f6a383470482c51be2381412a803b04e6391c43688592a690006704824d054238ec00082c51be1000670b8e091cc609fc71d82c10f6a383407a8e4710da216c42c88a9108e3814000889281eb517c0528e171c12398c13f85df1bc20ed410781fd076e0ee4a238e0d0f6a32446478e0528b200ec4498847109221643ff82ab0c5a044cb968b2b302a199c07a8607193e0d843f296172dd90956a238e050076517c7048e1704aa013472187b91c5509567068e090f6a09cc12a47b9a88e1ed41db83b91c961ee43dd80f716820d7c57f47bb886e37c23dcd553041e07f43dd81131c561ee421b8e668f77083caa987d3221d1ee63dc87d3041e443a3dcc6451c2e1f1c1db83b9288e392c88d87b50d3e5ad45ef47b59c120b5470647af8e7a48c23cbc221044a2c323bdd7190f3d1ca61ae824f1f3118be108857103fe15dc31745fd822617f2317c1132a3917f635a951c8b4308e404587fa828f204c0a345998ba2503cbc845678fba52da2b1c08b04ab158c2cd859904aa0aaa2b1c2470aaa211c2cf8859055515563cb8246899b560c0739852898b60b48ae983483b30664116855703b112162a08928885701b40bd43498a864cfa156c70d09a107c646b88ce83db5a3c0be41e787721a343ea41dfa3ae1ada097c21d247901a62b687af03e2079c2b5856f0f7204bc36c8069055a077c0f68d83114614146018d8f08560d24635442b855a077c2b6856b00d215bc0f68d830a0a04bc6c78c0315362a7426d86d90f72079c0f887af06d64474036840316ea55fc1cd838d96ce467a0f6c2ad03be10ac2828553025e07b42b0939703321dec3df85330dee130c45b41ed855a077c215850500d204bc36c87b90f6a15bc0f681e703e21ebc24284c51afe31c41c68c08898b0ab40ef855309b601a409786d90f7215bc0f381f10f5e13145d6836b223a018c03696cd1639131615681df0a0a136c034812f0db21ee42b781e703e21ebc2628bff1b020dac1d188be898b1b643dc87b50ade07b40f381f10f5e0e3460583a3123e15345f38e3f08f30c9489b438d88f20e32259c4751af9121615681df0856159c3f8926b03ee020c26292d9104110ae156855303be01a409786d90f6a15bc0f681e70f5e15b454c8a971aee14343fa94a90e7a46e46008b7318d211d423c8d871b165dd490a44198bd20fa21c6cd811b3a0d261b583488107155404141a1834238621b1c73d0a210ab615680690ad215bcc29856d1b0a56cc7168c0506be34da156c2ad0a220e340974349828213ecb0c41df80d2364c6c89553055906769a4877e80d30d8c70e80690692077c0ce87c70f86))) (q (ReplayFast.packedGroup 6 0x4476284949509b1442e1e9961ca1ef0c0c067867526193eee38684d89f7302946a64fb78ade268a7ccc9af1a6a267a7c8ca69275e2b22353c6450d4d3e3e4b293af12e93e3657a8a9115562b9c57c89bd14e619d43f081910ade033c3a9821f2ae53dde338843a9e433c845774f758c365432703c3a11c0d3c8629f8ae69d530f4c1ea94a49d133a242a2854b15ad3a264f0853d13b93a1e743854d0a962aea743c9d50a8e2782742c2af059939fe38696409cf70c441964e7587a619a421d4e73874206243a887db0cea11bc067856f0a9a3534940819d1066192443d88ad11e61b6c96892672a02178442f4e718aae3962300c4fd0c0139be38685052c8139b61d093fa9cd7156c72c4e698d1e0f441e980e708c5399e73382ff05ea2582733c95d05f227ca732c3d107a61a0c2314e638c2a1d0272fc68308b539660cc93589ca739044ea4e4b87a20f4c339867508c62a52724c229073e4eaa71ec3d107a603340678e3c9c8f1f0c2ca4e4587a20f540aa81571c7d1e9e07387a69c870c2418895e114bd390606283d3087938fe52f93af155d38f654a87a7146138e643e91568093169c2d98609009138ce3a7921b0fb21b7c46a96689b8f1b7c27d96849b1f43e49ab44cdab2e0cd21bbc4cd221907f60fe83771c56367c35b81fd06ee363c266920f21f233446e38d9f00aa01fcb1a876d099a614c87c816505821acc63880170fee4814ada4e27873e0b5a6e3d33526ae52e26cfc66930890dde1bb808098cf11c488c43779b3e5f9c2e981fd2aa621749ab92090bd250c430f91370626371c168839b16da5c14184960f055217e403183d71b0a389c1808d7318ce0ddc6b8c4ff09e2304a633cd73185237646b88c8906ce4b4a1bbcc671aea30c4646818906ee487a633ce33176e319c90f8751308d38ce3ee854b0b022394478887b11224b4490f8bfa9c4f35cc7138bcb19b6310467193a709fe152c44088ed23e5389e7138e33179213e46644e339c6638f471c84ff179d38f627f8ba49c73381c71bc69f223138ce27f8bc09c4f361c5e48cb319be30fc9688189110220dc9268cc89b3f07f404080db302601543ca90f902ca614c42e807f008258d489b82b31b3e389c19a85d705a1389e16095748383005c00a81c103491e569ab951b05e11e363ca878d0fa9385e2eb8e169c470e84b564ddf862208da6e2c6f30e89363e0fe805526ae546c17880db010107f60fe80808d6f1ad435b85e923c12b66668835883fb2b640fe958300c638cc6c78dc5297256cc71186692f56377c9d097a69c4715e43348e269b8b363c3348ad903fa38cc6ef97ab1b1e15e4bb992572fca0dac33895f31c45363e56c857903fa38ccbb980552c6a3714168839b0d665eac6ef836b2e821112668c5f10e3250c256cc05500fe0104be596351b8a07f4ac1806307ae0f447198cd129720fb42d385b32b66245456c8e372f56377c2818d8f2f4d38de3fb81de9b1f055437e82210fca38e256cc91519ba2f24bb98ca70fca088437e81551c6e2b62668d2452efe33745e4977306d6088492b97451b1e30fc66f8cd107465654ad98155194d38ee97092a29c73447471bd2a90db257c2719cdc52b0609fa716c31128b904be2a4812e9c530e7c9fd4ddfafb633826e2c1fd00aa17a4c2791e11bbd36262a5821d23b91bbe3f685090e8d18d62f8870d28610e1631f8385057907f6a69805507a237148d686ef0fe638ac35b86b50e7a554c06e8d890c6a58d4be59859022607f436783308ddf015437797e70b52174c6efc07f2c6a38da377ce2924ae0154b1a92451ae65dfc6e284db2b0609fc6ef84c30ddd377ebd5958300aa018c1eb83ef1bbe17c40ab97d72f4e37ec383959308e24c72377d58300aa09fc71480dd2c6a044c0fe9257248a5dfcbe58dc5235a534c1e88509292a0f94ad98e331c5a1bbc3a04e338e761fb47168f212f7938b603197ab2f4e38cc0aa835f2b7538a602a8dc52b06554c1f894b90a0a018cbbf8e271f1a5eacbeb97a702aa0d7cab74dc59c5201541e887f31c561adc35a85e92aa650c406e8d890c6a3712715c6832f9137163f996352f9659ec08998591b8a07f43688c7c9c530154715810b00fe38a4bf385a90ba638da714c0551c5608ac0858e252b060f447168e290cbe108cb0e4e2980fe38a471bcd47074a0b42714ce252f965dfc714866f0ce211c4c20827f1c675eacbf28e2309fe57ccbeb95929c5b5dfcac18e271c5138aeac180bf02260374aa98e2502260374713977f1c533e34bd584ff2145389ebbf846508e2340417a94e69c4b08bcbf54a0d941a0bec4f74e23993e0bec6714e218c6218cc3ea4e1fabe62c5270ec95b05f227ba6f7c3011bdd386e337865f0b85386617f8ba08e0b0abc3824e17a336170c31b910c9c270ebc0ee4df19be22f2a708cc771b5e57cc6db4e0f8f7e1b5a706c5210ac9381e3ee854b2d59381637985d89c07380c63383a31ae9380e1ce97dc9bff2c9417c8c529bf71c1c0ab914d253137de15880b5059537d63fa97349be70acc1644dc389ea370a6f8c2ff161d37be57e8305179537b60af8dc49bd71f3c3e18746885f03842174de99bd21a84abb4de9a14e1a7c8604de79f1e1c847c84de5a1be5c8c27d8fa29bc7604418082ff173d37865c282ff1995377e66982fb192d37760af84d49bab) (q (ReplayFast.packedGroup 6 0x4b1257cc67116d92bc623e960a95c71bec37e8e3e958319d433b896d1cd22582553c6750cfa291a527c2fb06c2456a4f3c3d107aa1bec37e90ac937311fc288800690fb11fc43e8006930b11244c240bd817a19a421f487d8a2221f496689e722822a9c560802d00360f4c4dc81510282261479d84491e7126161e88f3690fb306443e821b0aba2be41d189850aa62b8c3a7853915e20f4c607961d149e191417d92ca930b306443e855315c6157457c874f0a722bc41e98985043249e421f864507460c149655279983221f44c2855315c6062c2ae8af924f214e457880a507460c1498d4c1995e22b041e9843b087a19c457c9267183203144c289e7060a0e8c2a68ffaa5c31fbc99252d980da2592969d4f12cf14b1e1119560a58b11942388aa48ca30f441e98650a57b08ac05d97b4a43f0f441ea86fb243d4a86950847115e94ace1d2831106554a86232914115554a6633e9698a5030f4473491612ef949f67c8847f11b617fca6b4f9187a20f5437d86fd1f2149e63ed87d915e103fe40c80fe958b15b42b58ac4a4d30f441e996e6a4cf0f4c0ca525b86d656827ccc3d307aa3e62928c7f70d69479e1d091e6a4870f441ea8a5b275e2a627c7c3d107aa3e3a91ec45d12d945561e883d502ae05548aa523b8fc611fc1e883d50e5653cc90fc6fd22a928ce1e883d5143e4ebc519520987a20f5450193af13ed44e633e9486a1df031470950ad958a4ebc5325031ada6239a73fc47f000d30661e9843b058a10f2567c675183123163f587df15dd229e51f82fb15d5194606e846288ff231426d85bf0b5a16ec2da847f1cfe229c557447f8ca213dc23f8ace9d531f7c9ee4d9d8ea21d3c5414d5b87fe42424f2c3d92545248e3f482fb0d51236e33a8677154239a451f48c589da137c4d348a988d619d4aa6447f88fe22a44d3447f89b639fc454847e9157033c4b848a989f2136c73f84f71371229e27c89a890fb157c4f3486fa86a602a401c677154919465608503134d177653f8d351589169610d818b0365122e3a787df0efd120e43e93da88ff140c560441f9382279414e86b2882b081c3ea43e392460f86387835487bf0ce4449886f1152095a1eec6690c3500460cb8390800f3aa4016801b07a60f5484d90ad1f0210541ef800708fa0044786803b011a0f74125884f102a44e21eed1ef0b7e173c2e585d1217642e485e832728a240c46ad8e7f0e6641247da835506722982008c3df1d5200b4328400787be3aa47c0802d114e3e0400390bb07be3aa420a83c907a242341e9909b07aa42b41ee8627005a0044046880287bb189c2e7800f000a120c125923b108e0f6c3fe841e800f3aa47c083d5215a0f4c84d83d1211a0f8421c8f0d007611fc2cd859f0b46092c42380071176123400683dd07c511fe7c08ea9082a0f7c21c8f0d0076177411a83d5215a0f4c84d83d1211a0f240088123090640c419390bd0ba2092c42387fd0b4a0f6c20f43e19d520f7c2ee8f81082a0f5485683d321360f44846802d07920f8423f848b0022229e01d88039e1a19460e7964689170f4c84d83c90b3648546ce43df9d523e0411a83d5215a0f4c84d83d1211a0f24b798f3f02420f7c85d85dd091600442cd85a30496211c45d90ef0ff5122e2df8ea9082a45bc1ef90bb28a239fc1ea90ad0a2611f42458a9907aa42b41e883d30cd25b9c851859d95be11d44ba448b87a6426c1e8908d07bb11248514011846a122c1ee83d900221fec46288470b39122e11a841f091622ac45383e110a2200c2cec59d091917761e9909b011a3672245c0111156107a1efc41522de3e04b7983d3213616fc2d685cf0c4e092c42588fd07be194437b43df87a6426c1ea90ad1f021054b79916f079239fc1ef923b0d8648f481843df87a242348f783db07be178c2ee8a991f6a42e47349208882b122c85e88db06123e0475491ef0b7e10542e785cb217642e490f8d5b28a23ed4399904906aa0ce452f521f846a47bc011801b2de63cfc90f884727ee09c403f521f87aa42b409186c307a6426c1e8908d079222ec24483e10ff6024c0468fd305863c3220ac3d5215a236c09186c31f0208d41e9909b07a242341e4921f2de6092c42388bb291212241ef83e1082a169290fc48b217a4124194921e89170f5485688db1f020f4c84d83d1211a47bc1e485d109163cfc8249243048a0a3cbe88d5b2171490e1ea90ad0d8647bc423884d022e240c449947d067242e46ad8fb4a42b08d490a48db87920f4484683d321360f548568f81206248f485e848b11b63cfa90ac03b011a4baa46dc3232429122e35e85d1046a00f446d8121108e214445d848909160f7c1f08845082b10543fd523d864a485683a9215209148ee11a85cf0c4e4f2c125522580f647ba877c3e109193aa685b83d307aa426c856851521de0f4c1ea8ab31d524d6472c852f158607dc3df85931d0d43be1ea90ad094a129c85e8f3f065243bc90fd075242b0eec80452138fba5aa2904c29d23e947e601b85cf28c6091a8b4c7dd22d147be1e89524a383280c1ec89fc96e70c441aa83530f922dca12ac70f04a946b63e487bf0e8546463f6970084af178c12b516f87aa47bc85e515594e64ebc569514d84fe09e28a0c3d107a6397a890c6452755447e1578f21817e0b1a613c685184d3a267448f2113d5) (ReplayFast.packedGroup 6 0x113447a887507b6269c8d383d5017a4284561844b14f6251443e86dd079e390c817419587a6425a05ec44b10fa0f4c1ea806908922b8c53d8ac31a6a1f64559874f0b3a2aec3158a9508da02f44b88565032902f61e9846d08d625c405e8abe8b3b112456183d107a60f542ce93af11be297c54a89a702aa24d44ea855f1ca524d61ea83d3089629ec69a8ab30e9e21f43ec8ae300d2062c10b913908ce11a45188abf184e25c22cec44907a20f4c2ce8a9522825b9c55f847512e116762338469157e25c428693ee8893167449d855b1276167449c887d07a20f544a686df15ce157c57789352116112455592692282262423b8af4926b1b7c29c84a908fa24d4569494d8b7e16b437b83d5216a167449d83d307a2469c4c2847d10fa157c4a691411556490c55086e1134525364a692c5154125361e883d307aa49a446f8975129a2b224c2c3d107a60f5454e855f24d2450446f8ad712f2253623b8ade927739042cec9390b7e16b437b887d07a20f4c1ea859d127625344c286df13d64f8c2a190af211e11f42248ad311be2aaa4c2c3d5217e42d428a89dd0a9a4f8a4a6c5bf0b5a1bdc225887d15222a0c36f8541217d24ee2df85ad0dee112c43e83d107a60f5469a8d5d152229dc36f91a68b3b24e42df85ad0dee21f41e883d50b3a42d484586df08922aac9349141131211d457a459d8b7e16b437b844b07a20f4c1ea893b234e16742b28d3514ee2a1c934914112d211dc545459d8b7e16b437b893b07a60f448d3887d0aa625342ce847d153a49a48a0898512f116761e983d1234e2a6493491410b39261623a8ade929b0f441e983d5096e237c9218aab13a25abc4d1493b9272112c43e802d00360f441e983d50dbe12a45488d3515ce11f456988df155605444c249398b7e16b437b844b10fa00b400d83d307aa426484f86df094a12a454889391e7234d4573847d15a6054449ac3d107aa4ebc539847f0abe2bbc4de8935044645541b292028dc31bf4370493987a64272455c75b075a473241fc6fd06c21caa297ca771cd2289a273c3d107aa29fc9d78a56890338a48e891f28897139c22583d107aa147c2af92cd275e499c24092e3134d120622584e70abe499c1e883d50a3e4ebc738887d09021d441cf970f0a5e089411089548a5f1b7c3ec847f0786121c44585411236279cb2c44e7805a006c0a8852f13aa16fc2d689b90dee21f41ea898d09ce27241b288b689cf14bc2df85ad13721bdc4ea847f22de0f441ea93af0a19112e225852f10fa12044f0883f13a9112e24084e71cb222ac55d8ad70a82112a455c4e70a5e394c43e883f09011b861b2893a89cf14e443e848108fe139c4558abb0dc2297a455c5390ab621f4240883f0895200e5538803145520fe3a882291c4d1b861cf83612aa9112e240887d0dbe1d442df85ad13721bdc1e88f9115ae15ac0c8883f24be22ac575914115421b84226844b21911b863ec875111e61b82455c6df0fb249f241fc7d911aa1b86493962a8cf32bc40f884848c5711fc7349269228228c44b88abf305a19dc8d544e787a20f549d7847f0a16001a240c52f137221f41e883d5158627ac24093af15a6147c57784e71cd62b9a28fc55f24ce4ba2240c87d13722b0c29789eb115629cc2408aef1ce22b9c28f836f0abe4b349338f8d1311147e2b5921f08fe0f441e983d51cd245045298af5107e1f8447b88d315e2237c5694481937229cc29789eb115621f490f8ac30ad21f8c6558ae7032214ec49a88e511aa23cc28f851d09022aac734893889031204315853b126a23a448d894d07920f4433a8679089a2bd41b0923b0cd21b848a39092995726e42978e6b13d524e641f8a52926b1f8c23f92a10af922ae1e983d50e961d4ca4b8ae68a5f26e4455852f15de2b0c8f889bc907f19f433b8aab22822bd2297c87d137222ac41f87e50a5d20fe1e983d50e961d4cb1b8ae68a5f21f44dc88ab158614bc90f83d107a60f5441f8aab1cd24504a838a5315ea237c5628ae70cee24d4569483f90fa26e44558ac30a5e487c6558af51cea154c573883f262e294a41fc56f03120f441ea867d01aa24e447b888512522b4c9d78a73137a085c41f4cab8ade21f44dc88ab158614bc90f847f07a20f5433a893911ee20c44428cab1312499c2a98ae712522b4c9d78a73137a0d948aa929e995715bc43e89b91156487c33a81890432033c8c69155137914be90f847f07a20f4c1ea85390a8615245738aef26b214bca8392671cea08043e4874b1556262457a84d90ade19d423787e115a6602447b48ab834e21f41e883d307aa1d443ec88ab0a723a1c2a2854d24ce39d45598ae312e22afc9ac852f2a0e080410187c9152a38f472584d90ade23dcb1d8aae91574bac4d392eb15c60e8443e87d90ea2062410b8e45115628c492d8a95195649a40668970995711fc1e883d307aa32ac55d950711be116c56286732319496e2b791389157391410b887d08fe39a454a836b2aaa496c2b78abb111e07d460788aaa5d70e8443e87d90ea216fc2d689b90dee1b7c3bf892710f64f6c184802d034e006cac84935926a24a2974c47f0046006c2869224a5c721f44b88abf14be192e3f085ff0c9549e61b58221306942b63f2836b2f3d2b8e43e83d107aa2b8a4dcc9b91eef0f4c2ae8f769c7f1f3c26c4c1991be)))) (q (q (ReplayFast.packedGroup 6 0x1ec224c259053d0dbe011801b00f60dbc871841387a25e2a1b7c0bd05cb1854153425586be0d9c12a82e513ee0dbc4b283e3143e104c53487eb25b211ccad2841fa206160a209c35f05ca02f47378a6106de4b644b2825506ce27dc1ea83d31a6a29941f18a1f05f2008c00d807b14be11f475f43e3817a39a452d83e3080f616c53643e392ca088423f87e9060a11bc1f18a692d2623ac40d92d902090f8e4b2846f017a39bc53092d907b22b821b7c35f05ca0f541e98d3514ca0d9c1b782550a3e27dc05e80230b6a09bc50f83e314da185415043e3a4d2296c11080bd08fe0f8c5348e6f14c2055c1ec922b115e23442ce84ba87c70bec23595d711ca45ac456920b25f24a8c97e8257220a463a172c44b017a1c3c12a822106be0f541e98d3507a2377c8d9815304120b941f188c51306118c4b6919f08fe2a7455096a913a10f8e203926907c62a52203c0bd1bbe08241e883d324790f8e05e870f0fea377c0a991b307aa0f4c69a83d1275e2b149348a9d24862aacb2a89d12436062c89342e5817a0c441f0836704aa112c1f182591bbe1c3c8d983d107aa4ebc1e98d3505ca104c224841f080e25e220fc44b017a377c1b3825507c60b943fa81f9083e14e42ca441f88960c4405e870f2366377c1b3825507c60f8412c82e507a20f549d7841308920d7c20380bd06220f8412c83d107aa3e3c4b0895908fa0f641d3907f07761772203c0bd0fea08240fc96552bd204544e289d9083e018c33e8467080d112605e87f512e259544ea441382a60f541e98d35158a0884209818b101220ec41988d1097a15141d18449249a25c225ec47f15a62b0c23e9682889308840a9818b101220cc10483a3036a0294a7d4413805a006c0d3815107aa0f4c69a836f07a2104c559814107b23cda172c0bd06220f8412c870f23660f441ea93af04420f4c69a836f08fe23141728a3715ae4a6420942e5817a0c441f08259049a377c10081530e1e46cc1b7847f097a26244b0897d0a7a19f422491f312b223941d3916b05ca0e4225ec0bd0e1e46cc462831107c209641268ddf0412054c1ea83d31a6a0f449d78ac504420dbc25e8ac9147e252c577867d0e9e467c4f08e8903160e8c404883d108244e449388d710ca1bfc38190fd28b6452225ec0bd0e1e46cc462822107aa0f4c69a847f097a160429c8e411d1112f605e83111bbe054c110847f11d220ac1d2800725660cb439e81392d3a0a9a1f1c0bd06220f846ef820102a61c3c8d983d507a634d41b7847f07c6281c4ae8a1b0fbe12f428d8a0a897b16b42da801b07a2309ca5f8f74889702f41e883d5275e0d9c1e98d3501d6112c22384bd06220f8412c8a071406470c4ff91c100da11f4777451bad5227041d3892a897b112c1ea83d31a6a0f449d78ac5017a1c3c12a836704420d7c1b78ddf06220f8c8d9815307c2093425e8a3308262b4c17c862b0c96219c4ec81f5074e2abc2a085dd08d2146cbf7462b85f2482a25ec0eb07aa0f4c69a802300360f4425e8a37146211f403d806d07b23bba25ec0bd0e1e0c441f0824d1bbe054c8d980eb07aa0f4c69a847f0046006c17c920b10c645ac4688887097a602c1cd8007065a1cf403d82a6897b11fc3d587df097a2b9c23e8ac2889709541b3844b017a0f441e98ddf041218ac05e831107c209346ef820102a61c3c8d983d507a634d41e893af158a088423f8a2b153a2aac17c864b13a20e9c1c882a905ba218c959882b027210aa325c18b2915177605e831107c209346ef820108fe0e4415482dd10c64acc19688c702725972225c0bd1cd2177212ac36704420d7c05e82551cd2112c0678a5b0bbb27f412c831107c1167623e8a5e8897112c1af822106ce09544b2851f874a447a226d85b0179112e1af822106ce095405e801b1bbe0c441f0825912ba52fcb3e4255817a112c387844d23660952226c0c707a20f4c06680cf0c5628aa12ac0bd08960f441ea93af03d6031c1e98d350a3e167473285dd0c9615e422680d513fa142412a444d88fe1132325c0bd0fe6031c3258a3f13e657a442d464b818e399405e80d513fa260cbf445dd92c203544b6459d8896031c1e883d30bba25844c08ac10b3a18ae4c184628bbb112c1ea83d31a6a0f4493488030b3a28ac51b8a33148e28c423383d908fa431a2cec7df017a07ac1ea83d31a6a035454e9243154a377c18882fb04020f8454a824d0a8211f48fe88d911ba219444882df078a0aa41cd83908a3f294c4c480d51556260c328444d946e28cc29e91f311ca23548fe847d1461112e50f80cd01aa25949348a5a889311fc4c4921308910f6e3878358879f202441981ae83db1f742c041958ad607b205ec195221619c405e4195832a11fc011801b0a2248920f6c14103d906567bb80bd879e0f6c4f58195017a00b400d89bd02a2050479d43db87b60f3c577887d07a20f5428f855f259a4ebc4de926715ea29cc325898888930f4c1ea89791a6a25a2209c3d307aa17721e7c87d032a1b7c1e743e3a3ea27ec18883e287b739fc2bc8510879f02f42df85ad0dee42aa0cac0bd089621f41e983d515c629ec5618d350fb22acc2b5874f032a2a547349269228228c44b88abf05fa19dc2ff88a0832b02f443e8ac30fb20f541e9844b14f634d4559874f0ad62b8c2df85ad0dee0f440ca84132112) (q (ReplayFast.packedGroup 6 0x1f9c96343d387fa41021e4c3d100525c4405e84bb0c2a2afc05e84bb00520f548238e7f0e7a414430a88b72f36129405e802d003626dc0a883c915d639bc7388ade879315e41e48a6d1cfe00a423f83d107a60f540aa82232c22306428444bb88c6008c00d807f00523b2a231c4630052112e1fb9044881f1fac96943c98792103c50789b70052008c00d807f00e23b2a207c3c9017a0f441ea93af0976112c1ed91f51cd2103a225c2091cca0f441ea93af081f470c01483d1097a103c4c8895d2382112a207c02907a20bfc4ba8955081e25b225ed1c3082512ee1e48023003601fc25d8111017a0f6c8fa92390d0a1fcc16186b48977006c011807f2cf9103e038840e88c700a41e89040889701b476643c98792112c1e883d5275e2b340149269154a11361ec904088970f24011801b130201ec1e489b7005201b4765440f87b23b321e4c0bd0c2a00a41e8971085cb19a416442558e0e2bc2014c255017a0f441e482e50046006c207807b005226dc12a83d107a65b9c4d184672009103e12a841287930f4400d802300fe0954bc542e58c2a5cc212ac25505ca00a417f899084ab09541e442e584aa00a417283c9060a26da1e4c02912a90b9622680291332095401482f912a90956014825505ca264417a899885cb095401482e5184e264418089b685cb095494083bf077a00a423f85bf0b5a16ec2da83d107aa26444d189b3052a0a4c1ae84652582266c1ec840e84ab0b94607802904aa0b9473489a3089a26dc23380db00c60ef41dd847f0b7e16b42dd85b507a20f4c1ea89b32bae23a4472889b10f60f242fc829d2442362c17589a92ece589c15482af137a26bc6ce9387133d0f261de847f00520efc172844d136e39a44d184671366575c4738913106a23a446888e50cea3edc16980bd077616fc2d685bb079216d4af3899b09ca26a438689a7080e26f42a380bf08961c042408bf91319112e4cf8f9922424e0a172c3bf077a00a405e847f0b7e16b42dd85b507a20f544cc82fb136e458430a89a3054243ac9d789a9253249c44d94255805202f412a82e5136d103e9d789a884ab00a42df802d05f6266406d829f04b2147c190825486df0e94790402986de00a4b66425588fe47bc05e802d00360a9caa3873d2b2105ee3f98e6280530dbc05e835f04aa11fc2df802d0046006c03f800702f60a84014840f0896579c1908a6d08c61fcc91c91ff05820cb2225c221017a11fc01185b507a20f5413793af0e1e1bbc46284630e821f0c3f98651159a2a94523929915d5103e014817b0036008c03f836f06be103caf38c2714d9103e05e836f24d208bc3fa857102f6006c011807f04aa0a841268e090b7e16ec2da826f0e1e101c207967308961f52207d27106dd00a60bd825506de00a4607840e889758e43b3440f817a49a43fa85710fd21a4c00d802300fe0a841268e090b7e16ec2da83d104de59cc38787d5080e1d043a587670db239c420782fb2e61103e1108a2714a628c44e2839f0312105a014c69302f6006c011807f06de0d7c1e8840f005229a4af388a72e6100a612a836f017a0d7c23f800708c61fa43498221005216ec1e883d508964ebc38795e70dde1d0415e87c30ca2200c238858511d6242425d839b07761a9c16444bb88fe5c7417d8a2714a61d443f4847f2e3a0bec34d91dd1c924cac29c8a371cb22712225c25506be11fc00384630fd208841b785bf005a0c8452b832d0b3a0e6c1d883af089629cc4e4869b2655118e1e883d50db23ea428484b7275e139c5348a7314be0e7c9b0440f8fd20884231806308fe16742c288e91136103a231c47f000e0f441ea851b14d105ee23f80070036008c03f836f017a08841af806304aa16fc01683d107aa17e430a829d0e7a118c3f484bb0a5e0cb419a832102724ebc1ed815302f620b4415889d121223a42ce84bd117a236c354459d87a20f4c23384712dce2a82297c47f000e08841cd83b1075e16742738a8708e2361cb8e83d905f614ba2cec39b0fd208842df802d0b3a0c845348a7313920cc4238854b031204e48ef459d87a20f5428dd3af0a1112f6110847f117a2b244538e6924422a8225dc25506de02f41af801b004601fc14e82210bf2185423f80070e7a118c05e836f1cde0d7c25d84bd14c112ee05e836f24d20d7c25d8a5b097b0f6c104938a8977055c3f4806304aa11fc1e484670cea0f64ab592211c761ec437f87031132227c44d887b115a20c4483922b089e5cbc35486a303d604e41dd97d9066a217c1d7837d14f605044e64463817a0f441ea8a6d275e0f6c566820908c64e2c575446380c611fc01485bb0fd6118c15e8e69258a559c552446388fe553c523929924d22a92225c25508fe0d7c1108a5714d229cc1cf971c880f1fb4b8a43e3922e233a1b7c36f07c60d9c036895c87c70f8c1b78023003601ec2d685b507a2101c30d977d2eed101e1b783e323ea008c00d807b017a0f441ea835f06ce399c4fb8ebb275e0f6c8e082091cc90f8e1b78023003601ec1e88e6906be0d9c8d7920912ba11a41ec806d1dd90dbe011801b00f60dbc1af83e308924b621f1ce690046006c03d83d107aa101c7c7844b24864ebc06783e2889739a405e8a6115321c3c95f8acd060a207c2fc9644880f39a405e844b14b6259423483d915c2101a225c0230036) (ReplayFast.packedGroup 6 0xe7c3c28af288a7033c113823d047e500417587cf0ce61f2c101820926f629ac229835f1369114e3f590dd246a55b4447853909b622cc229845107ae104426b853515962b6c383815b0a2d181e068830b0c0e090411e823f2802448c17587cb2d622a22450c69d047a08fc8918aa28c0f1fac113869d04820c143039237247e227c53a844d153614fc29e89cf2c9e2aa244fc539060a31fa303c69d047e0e6c3038a7513260b24052864523090c2e18580d10d3a2a7c44c8ae90cea15bc120823d047e58b4a0082eb12f611ac3e787cb018e080c9bd839914ce2a141bac241047a08fc18287e9044a3f947e18f9f06870dcc1a0c37506820d0c8c64899847a08fc891487d89e657fa433c6f906b5219606793dc88d70c2c068869d10ca11ac4bd48658616034434e847708de2a7a431c967073a255a42fd295246e11ae235896a9083152c91b483bae862ba2303c241047e0e441c982030f96181a416c39f30151a76073868f0c0d0c2e068823d047e5004175830b0abe07ec723430b81a250043e1823f047a0bac0fd830b0b2907c60f8892886170344b169401047a4d5c11f912305d607ec3e7937b0482080c3e5839904121f0c33985c10056008429c859709b649ac2a9849b06162104431882d014a10e4164839b0d3a2ab45688a7d128e275c4338aca8d3b0344a00823d047e448c17587cf26f6090410187cb073219cc34e8a8110be272a34ec56f01a2500411e823f22460bac06387cf26f619cc43289e915e629c45728219031211bc41d870702b61d4c987869d231921962b780d128021f3c9bd823f047a0bac063867322461d444328ab1157a274c52e81910fb608649a9486581a250043e7937b047a08fc89188651292276c56d8867843239ca432c9290cf2064446e89c710724fd2431c98712c6259c4bb896f0cf225ca420caa914b22a4c54b8a750cf22a6a416c82d1082271c4e589db13a619e44f4484190822a0442fca5514f22a24547885b8e0e1f6cb334841847e5b4432282c7073620ec5358adb15e619e455e483b84322b3a33cc7070cf120b65688a7d13ae0e8410c96d115961914567430b8f9e5a1a172c473246d034611f80d106160b92377c23f05920b1c32280a503710c2e18583b114a10c2e0688669073606744e183a5144606243778a3b0a965b44052830b29ed1bbe1d28a2301a21fdc334911b2da2313c51480a5017e257c06786ef08d23942377c2ff13de0cce42d8daa861720e437742338c8a5b420cec3af0f050346068819d048206ce1d8832c81a3294441689c30746086c0ce82410366567c447883701a20ccc09c82331446113451a85450b4908ce1d1821b031206bc052899281a3294441689c30366067452183a51446086cacf888710f64f6c0c4888f106e222c415889107461fa44a18241046608f419886ef027228ec8f481af0a8a28d4a838a29132a15bc33a94090df20d5450e830b02aa0d0c0bc81f51e9e00dc06841b3848208f44ca836b06be06cc525482d833a0904b4f4783818a264a3bec0c5264106764018a51033a0e8c1cf89c3105a288a0ceca431006294436c87e9047e06744e1882d075e288c3c187510efa24cc448883b22fe08944af80bb058d20ee120823d132a2b741af81b387c228720ceca431006294436c87e90482086c0d98a35031615143a788312c4a06744988933027200e4052888511224524972808d060a0cacb6883a50c8a288cb5680a7232e21b20d9c21b1486200c52886d90fd2113451181890ea220ec3bf8931106e06cc4ca8141145d20ee2a68a2e90631514245482d848208fc1d5801090070ec43d447b7814a5b423d4c23f0f0b19c41644783847e191406282ce8dff08fc79046ef843a152c47881ed0fba106c499824107461bfc44788370dde04e419886d909161dfc51a8751089a288a37fc3a304821bfc511844d146a122c36c8703874a0cb237fd2e52b420e8c120823d1cda1d44322869f0efe290c39186b3149618541f089ef06ba2872226c1a308991bbe1d1854b043a479c71a94f9144628d40c2844c8dbb090411f83a923b51a9e27892f4812f001c06e83b702ca1c641ab950b2de2025c08946518f0a1ea43c1462b842e4f6c2a588812cc623b40b981ec8bbb001c60245bf87b222b446684530f6e557a2ddc019004201ea20fc41f27a516d61d78334871b001c1c645ad82724f222cec5eb053a46fa297c4c32669139e281964a89cb1cd439d87d4897b1c2c2fb447faa4a11fc76e83f31dbd11fe1fd84012111118e2a1854d0a92373a226c241047e1d941cc44138a961e021eacdbd2e590f466648c3b2be6333a1e4c51126c502f66f0830506022cca016c16f02e63b02011cdef1be1006e76a83fd20f1001e1e4802309ce0bec00384bd181e2662003c47f000e006c0168509017a0f441ea8fba805b008c014c0bf2cf5006e01180bd0fea00a4b2a801a8053008c1e484e705f6303c518401b805a02f400d8151004649a4737802907a2104c4ec844d13a1104e014847f2d12050401192af004649a405e8e6f00520f445558ad307b23cb2011c4e507921a4c01480bd0046006c1e88413060a438c4be8e691cde25b44ba807b07b2118c766451b80da4f72209c023003601ec20944e58af212f627284bc89cf00a47f544e5879211c423a859d12f912f601490448977))) (q (ReplayFast.packedGroup 6 0x1f603c807d033a0d0c4b78345074a2a121a2c34500f20e6c06882f9246e152c29f854914f2113436e8ae4868b01e41cd80d113960ecc22689e9068a0be491b496f8686259c3dbc3a500f10d0e0ce807d00f20e6c1a187b712ae25ec91b854912dd1ede4ef8a0b0cd2034403c839b0fd61edc94849df80fa01e44ef83b115d9277e03e8343153e06744ef818901a219f42b780790736093c4f287df110e0b6ca04434381a20be40ce807d00f203444b5897b0ade03541a183b1130d0d0e4ab8189043a01e41cd8241047a4b7422988e512c60d0c40449e580f20e6c0688241047a2a7c53387df1afe602c563888f11662792185c6690615282e068897f00fa2ba4551807907361bbcb93923f111e2074459858307f64a8a03ec19d00fa2a8c40186ef15e6278c5058adb089a2a243a8818912fe278c10c80d10cfa15bc03c839b048208f43ef824f111e221ca1f88f302a61be416d835b14d5282e4bf89e30432281e03c839b0e9e15144ac8233259501f603c83b100f9263e17a8e1c8c0f181c4c7407d847a281c505807d12b63af41bac37512b5282e1998a0a940f281c50683338cd20ccc6274a0d940e282e138823f0cd23f0c7b0971f2035281e03c823d00fa0e945038ebd01a203344fc8a191ca202944cb4a0781a20b4c17b8e1c940725fc2348aa290330174a8c47ad83461d941d2966e8207040c3d6930110312806072802e93ff0d84b7649fd875227bc15b948d0b8527eeafc86b0924b1d3c29e88f311ca07b22dfc5c3124a185a07fc0cf02ae01b42df80fe93ef17ac11e85d50e724494c25863f0b8527d62f6981c83e307c412a4007800e385a4f9c0071c3527be00397188093001c02449eb800e4d6a4f3c0071ad927860038d6e820f001c0834813800e204a3bdc0070ef5268600389a0893b001c24e41a1800e06820efc00703bd2776003931293b7001cbf649d9800e61024ebc0073091275600392a493a7001cc2c4663800e198a4e8c0072cad273600397749393001ca1449c7800e570a4e2c0072991270e00394c69383001cafa49bd800e36924ddc0072a1126e6003952a936f001c87849b3800e4d0a4d7c00727bd26a600393f0934f001c9e049a3800e45624cfc0072335266e003932c9333001c94e493f800e24fa4cac00723ad264e0038a169323001c8ba498d800e459a4c4c0072229261600390fe9303001c880497d800e43ca017c007005d170e00385c292f31dcc327496d85d20b2a142c23d12da0a121d9c0790dba0ecc4e549758d7e504213bc07907360344120823d07620ebc5388a8f13d2261c1108d7f031203341e08ad104ee223a4b9c079076226ea4b8c2212f8525b613897ca8f071e0c21f44158a661f1a102c205082912063ef848091af087446b4969843a45a24b2c305252520b63ef882c90630e8c41849618fbe38a2491c6771245257e1ba8a0c92bb0eb48d148bd844622f24acc3a316cd245e1398916891f16cc24744c58452131240fc305103d25561129824929b033c932494b8baa5f8a4a4c3013029251e04c96de863b170418e46d18fd659e2291c6d10a4525160988bea92871d64b03479784521e5a49dc2253069158e2b88562927314146bc493587525e92217c687085d23d60348e4c91bf01a471748db800e0b4c06891f691b30e84b0248d78fba4caa275c4eb2b9d233e01d9422918f085c926431d8e260c72462c4ff2bd922be33a95ee914f1f7cb1548a1aa7a3df244fc36b2b29226623992ac90c70d94526485f8cca2dea0c9c1932df51ea6384965081531f94054478590ba45b23c1c4450ab610c237fc3e31e9a3d6c1408e9e8ddf034417c973f01a11a7606e910e8c0f090411e815502ae27d46bf8a008b7701ac07e451795d25f1455e437585ea03421b9c7f125d901e63d48078868b0dcc2a5834486e7276c29e89de868b151456a42db910e45ac44780cd044a46941a381f4849f1f7cc0592e512ad01e603c8993047a0a7c05f85ba80f31bfc16d824f01a20bd44c98079018a54fa16dc24f01a20b4c120823d047e28644fc83750fbe1bfc70e895b1f3638547df8fe1019a089441682db06e6223c44381f52812054c1a286f906b627d21baca19073e27e213bc56d26cd093e1278a1906ea29c4068823d0e51093e120823f0722065c1ba80d1047a093c13b87290746271a13bc3a3137d093e06882770a2e093c3034277848208fc1c8819707261d2c1ba844d01a2298c4fa89c705ea086c2a282768c0f090411f8391032e113450289bf0fbe086c377427796ce09dc9654517847a3eb2235c241047a0f821bac241047a08fc1c983910f92578a1b8c021047a0064a3f42778c8a02941674079804208f400c8f5d1f3601e413b8eb68687054c1a94233814a08ca185c0c52da10346068830b068658b423588a108da22644bf4343861603441b88241047a08fcb16940122460bac3e786730f9625fc063820326f60e643f3822912ce258c2b4837506860ec44c38453075e255a229c751045215a40c492dd0a96239491a887b10120cec1bd4343848208f411f902d1f9e0d0c7d7437587361e0c43143718616089c075856901a21a7411e823f0fd6181c229830506e2217c91f889f28020bac3e78673018e4dec1ba8a5886e30344185860708a60c14120823f1fca0dc47e14453847e228444c84530736) (q (ReplayFast.packedGroup 6 0x2816502847108ce2ce47058cbe940b336c59d84651c163302501d1c90c6e10fa4fcd37724ba47f215dc2bb033e4b524fbc5d32fcd1b0e2a686c293eb236c17949e980b6015c1094377a90a0ddcac149e58376084a4f1cf411e7a12947a349dfa26e50e24e7c09f0425272e3878740937f0ba4b6a49a38cd248b24cec7cf0be21a741f6499b933626740bb81711e35267675081731d25266e78f8ea69323600437b48198b9e0912069c0d31031263e06989f69317034c4fa45bf81a616fa272c0d309c926260698e208f1b034c3c647ff81a61ffa329c0d30ca5261e0698c6483cf034c0f3425381a6094a4bfc0d32eb125ee069981a92ef034cb6146cd81a61b324b9c0d3309525be06990e092d7034cc2e496781a654da367c0d30d9d258e069939892b7034c4d1413381a604ca4abc0d31335230e06992fa916b034c8ce486781a646ea42ac0d31321200e06991248fab034c4c447d181a6444a3e6c0d30fa9084e06982128f8b4f14a9d8ec28d871f64b1444e984360e7470091e889bb13743618cc909d2331a361c4f52f4513765e28bc709ba2f22317c9d90e8517f6069881907d915de34f85bc800b003c00280a68ae3014c14e926e84230e8c91a41ffa84244d2069c0d31cc207fc21c82110c5e393a108c66903ff1f443e286b51c9e15dc0ff85712c3a54720ffc6c301a639842198e4f0fa208443e2857103fe15dc2fe47b7a40e00eca10479d8b6616ac30d46c381a610d4730423b8d8608ea3a9c6570d69181e15985c28b7b0a248fc45af8bd6186a2c1c5b124e515d629e8c3c8ae700eca08420d8ba25352103cb29164214f459140d38b7a034c2d785710aea1bc428340d38ea6084410685710aea07fc10380d30c0e13841b58e3081a7034c2c185710ae622d23a9c5bd0de216ba377c0131185181e06985832989034e06985bd237a39522dec7c50f9a14e42d785bd0f3916be2c186070b5e5342303c5710ae6118c303853b0a82322a303c5730ae2118c6438547190116f62c185710ae616f430387530dde1edc40184630a9219946e548038ae215cc2328c808f6f14ec2a085431916199464446ef8dde150c2b885730aee31ac2a48d8c8ea716f430385710ae615dc3a985430a92119c6c647538b7a181c2c184670ddf15c42b9857718da14ec63546078c0e39dca5d8e79096237f2303c4a51cf116f62c185af0ce253422d7c5830ae215cc2d78c7318e916be2b885730a9615146d34583875e14e40ff820719fd15be5c08547172d13be2378d7a889b0bec7aa44138e161c243e7866327f90f7627991d281ff087c07f43b38e0e4d541a084bf0d862154a1b438d84424ac20efd613132a077c35a860b0cc50dd63e787c30d161a1c1b8c2770e850d163ee8bf08687267c4f543418e0e582a17bc65b0cd62762142c3652e4509de37986eb0b8506763f7819c849f0ebc1c6419d8cce270435a406f84421f94ade406980d22f5c2808d0e80d313cc27a8be0804301a40688341100601e411e8021074a2a3c3ef806f0e522952037c0790736090411e8d7f08d629f44ce8a8d02ae13bc03583672551008603480d106820bdc066880300f20e6c1d78225004227a4127888f103a01bc07e80a52da2191433489e30cee5b8c2fc828480df01ac4c5402180d209c42d785b700425b441ee8284804306241a08079075e089403480d105ee200c010839b014a0b14037819d15e61a0c359911b189e17e43eb87f315da4c6c9488af70af6544c13b406f814a01a4068834105ee033403c839b049e223c40e806f01f90d06401806904e201e41cd8375130e0e941d787df049e259c4ab888f1112086c41b8913068a1914b6880a50686353213bc079074a25cc1b58276833b062411280d1019a01e41cd8241047a19dc3f49249111e221c8b5887b234a460c0ce8ae50ad6455c3a981f5068223cc0a9886714e1067603c839b2a0e2bb423b819d2e4d0d1e23992de868700842a58342868b1d4401080790736104c736834392f61514a83897680d30dc4034430b8db20cc217ed0fd05f901a64ad8079074a27e41d789bf0762286418592e5110e062410d80d1019a0d0c034860710110d0e03c83af137e0ec450c830b25ca223c476821b00424b745049507140e2812185c0d105a6263a17ec30f220e44fa16dc7592b0d06760ce80d084671084220407d8fea443c22d81fb0b2e14141f74021804208cc501807c804301e41d88079075e008403e82db08d2273a16dc02100fa0b6c2348aa885b7008403e84690042086406880cd00fa01a403c839b05f2093c44783a514ea06240fa815305b611cc6278a9e85b720b444387df01a2090411e87cf0ce60d6ca0482db14b10086119897f061600844b5823312fe01f403c83a512ae261c3ef80d10cfa259c1a2837506660bf2010c07d12d6008417ec46512f50086119897f0cca1fbc01080270b7a16dc00c855d0bb60fb403d950d087610c43ac978b0f3a0ccc3d7423380fa11d4233896a833b223c446881d1212160c202892280fb03440ce80cd00fa0bf433b8079073608ca0cec343033a255a1a1c0d100fa1a4c33b87b7068625ac4b38803130e1f6c37783458312034406a856f00f20e6c120823d04360f144478887287e45aca04815305c61be41a3835b12c50d0e03c807d0736034417e80cd0cee08cec0682332809) (ReplayFast.packedGroup 6 0x1db43598e1706b5392e1fd90409c93136cb9b4e4786be34fa722c3b115210e5e15c82ca863f01e418f83969c8704c4109476d817e1db4b664e3d856648e23b6ce3d0ed9328e6518bc493cf526c982913e86e318243f989e706e132e61638cb928b939061b3835d17d138f633482cb252e16748f596f684e709cc7f54e3b80f226ba718c7f30e8132e61c5832a988b32e46224ae195c22f3a65cc3a3073a32e2622d7e118890c5e18b839087270c641c94d9584361f7c6ca4e2f9b660e7c6b04bb58fbe532c8bf47d3976a13e463a4395adaa0074b5e431f856e0c7c1ca41338fa604ca714c98109a9389e04f82bc9c4342fc8f289e2893716cc24d4997817e265a70ec9810986018270dc7dd2062106a70bc25923d50d6e088967b0ae20d641a987c10f9e179c52d824121f60d6a70ac30927b538368d49553251936f618a89948e2b1c543e648d78742235a514c3e31eb63a8413e8f4e86b70edc35686570cc62ac4367835a922f1a14bd943e387c6245c14482871d5909ce7b682731f4909ee8028dbd201109d6514827b04e937c66f88ff09c0359ec1ac4dfda0661dd48284df19da20a247b84299829a053c0174291a9960f12147c291051e3de41468eda851f0a3c14c8ea2852340ec7b582911d912e061928b81046d08161fb8f7a838307041024ad9ab062b6253dc04110ae05421f9d04507e64102340c67f0d0229ea433ce0910cd2bd64c58af4821f08bc08749dd80f2076c0ee804113b937be9e38c3a8147080405189848fff27743ff4de1893224f26efc5d70ded373e3ee91e29b9705544b84d5b97920d7c6534ca386be328a506c7d102a127462a4854718891f163e293c2938f271caac49b9941a26e484683f5217126e61f98d5a826727440178133137109d67b08f9f04ea3fba6dec3f32001321e01b93e48a7714ec6434db9a08a36c6765840320990f261e4850e9b4b169c2d986f68a5310c429484449b3b01840d04d8d9dd20fdc8494d87a1260fcc85d4d7f9e1a0fcc7844d799f020fcc7bd46b1876e170c55886cf2cfd01263f9804927d21ac43a08d6f8cfe09da6b6d8532f153576369832c9aaf0c5c4be4d3bb0a209ba680c3ff2019331e1ab8cbf0f821f3c87d4cbf95620d5a656d0ab24c63cea655d79907ee425479b8c978952422a641c6330ecd31fe0368b1498f301b459e4c73931e1d0a636c553250531ae21f844518cb154ca664c278fee454a610cc19053d1e2e2ea878b12f530662f5896e980b53842a5853d19052fe6174829e8b171f3c2c54bed8e3226f25f5c75f0ec6204a5e3c5e930a114ae85d8ee9080242a21c3cecb080241120e0c3870a5607025c0c1650a112d9e8fd87410e1e09ba450c8a11f092d7e385826e96ab50e4596d13726692c8636691b095ef109488749fb8fe627ea57ac0d307dd247e37e891e95e72ac43e64af187720bb4886805715b92bbe02b826c95db141406983ea95d701b459d4ae78e1e101a572c2770e812b8e57e835f16592b861af8cac95bf136cb6e4add90ce09b256dcf8309623e2256bcb0306be2d5256acb0706be2d62569c6330ebe170a38acc7d0e2a170a568c36116b92b3e19496a6959b2c7c5c195f3171115be2b7853b0a7a2e22565cc791b6257cc6dc4399a5160e64564c7630b852b1e4d09694958b1484a6641cb839616241184ac39c1a10fa560cc1306be350255fd04b09624142256c4af095a42fa55dc98b07d92ace798906b09524182558c7170e26170a31ec63d0f992abe90088bc955b09dc1984aab8c6e170a52ac10714a92a6e03c898d15212a6654d817715312aa604e80e8954f33bc1af8be0954b27643a0401b803641c2551c1fb25ed2a861af8b5e953f5ffc5484a9d80f2080c0fd89d703a92a6e74b81731dad2a660b78f34952f3b247949036952b093470486cf069e26242e14a9386be3562548c6f10fda1e7a547c26d13ba26141094a8d8f921efc3a04a8b89221592544c05530a61e52543c04106692a161dc82e90bd62a1218fc31f0b852a1630b8a8393b22152540c319065929fe3c7897294fb5a344db4a7b84ee57e253cc05520c929dea5587450bae276253ac129005d29ce3b987791ffd29c6027960294db065c0eb4a69932a1ad2532d12927ed298e4c084d894c306842994a3788e228da52fc0b508820284165402980a200a403d4a5d804226141ac8a5314b71f043e786b494b30afc19a4a57825a059a52ad4270661294e51f805100f52946899949c949b50bc121418d9aae56340c64a43948606346108467148d292e17d96e2948f0d7c69d4a4386c25d541b5846717cd28fe1ed83590bce185a51dc2c1066928de2328d389447288c5024a358ef21ddc86c4a338ba2550a2cdc5cf03c507860f0859b146528ae2e881e181ee00ec0f08a2a946703dc046946b145528c634f95b0945f09041984a2b8076526a3a9c67f0ea528a67b78fef04e63e9a513c2f9192d1686a2585a1101d09ee13d82871ea5288ebbf82f5060211946804a1f88ce11946ec4a1d88ce31b250dc63d08611ca65f68bc90e522f720a3c039028e526a50ccfa120463d8c8098eff202a17441e5804d2429067e0cf819b005d285eb60846908e632fa1dac0330769283e82281731e75283680c90a28da311c43684a0b89fe11cc2074a09aae24574c154a0780d6087c1b392a71275)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38020d6c003011607f404086451cce0b041d783a5076206b42e9861b2d3649042f585f901d65154b3d8e0b07b609fc3fa922712ce154c8c4427faefe35cc51182751d2e5f94ac985550cea22a4462854b179d06b616080030116020432282ef2a9e19bc32f8e67075e09fcbf281fd10ae4e8cbe5808128aa5504b3d971111420f6c0d6822f248a255c13c95930aaa119c7378f3a8aab2f0c1af8ca0835b26e426d83db075e5f941d883a507365dfc6b9855508e232c436c81ac996326e426d89d90e3657e4b1084bd0ba2170c12286bb109a240c37188d727561424b5d8cb085df0b04001808b03fa02047338e4105dd39be0a097a89c831c3c075967b046e0c94afc87412482382c3fa8a232e22588445085d1050e36467e8941d1e1532ce2a58bae99470e7c6594393872656dc1c842799c82328a045c85727465f2c04080030116175c375827900820ca453d807f297e26bc115805106ee258ca2e42798116175c00186eb10ae4e8cbe580811cce09e4a33832b1c023644b4d88031b1632e26c8cd912e61380616390b11c02502c94483209c030b1c1888e6f28b936462eb82c70c6e276437589f328ce03acbe785f51b164534a2e8cb9256613943e68d911ce21fd473942798116000c13c8e010e7a09ea739c4f109f21ca2700d73104f30204160808b0bae399cbf382789b23328c7f54279864a364407582788117000c04580411c020cb4a5f807f00a20f6c02a88572746399c16394672e62174c30d969b0b660c841c5865304f5380604583af14f5022e19a82c10006020442b8e670116174c30d85b30e1617ac70089aa81170204075900d1dfa3f040458e7298f729ec115895698c7333c1d18c3a943b4eec50e8c88835b5f94bbf8d7307360e940d68555194615242b382fb193d0f46b948ace835b0f44bbf839b035a5f942a49554835b5dfc0d6955487a35ef41e8495f98c60e7c63d44ef88ee13ba13ccefd1ebe3f0413c88ce8aab31046718cdb11ae32d224dc9bb08c10dde4cf82f083ff01342aa41adaf7a0c0474382f50a9a349a001c08101d6399c1bb8915000607f430f97108007399c77d8f5b0076187c7fa913503fe213c045808d102a3ef47f68003058210cc7f481ad1fe50dde24d80811d420ddc0fe80810936399c1d783b10cde197c607967b12be2ac41ac91cf2e2222841438e7f2a950dde040849b06ee3a8616386370cde53ec607967b01ae5174188876c86ef020473382c10cde197cb3d876d04822ac41bb83589d2f3c147e488cf1edd3a4e9bf89b28937144424d4e899fae429c6df8f109d0f5f9417a8c529cff0c0417d97e5193e32745de96ab192939e610b81410a9a23621bbd1cf06ee5cc273ac5530b0e46244334e739dfa3c947af803903fd39be1328e6e8937399c30f849a85df5034029940b01b60bba5dfd4bf177d17ceb1e89f28937020473a89151ce617cc8a688572ee608bc92294fb08aa558c1018209041e154c3e08c1f09ae135424d85fc8be743e4a0591bf01b617cca7d967b1c9139d673a8e69201139de13285c29ceb39d4ad98c1e9ceb02049d8924530a64d8c60f4e739fe207f482a4e71a0423bfc7fc8f63226a00ec42781ff102a02340019015035a10cc80f4e6f85ce001a735cfdd119e3c5a734c1fd1371399e1ad8080883b21b4884841c980b15e4602406f86d601ba07fc46901fd192e10d864a84731f6411c40079b8e001a0a5c289029529f63558a7c9ccb173c72b483f8fca20fa2eec6dd0bb927aea0089ea93c316a44f04b5b8fd22d6a4e1c719138526a66e389a89327371c4c943938ebe0e4a731c21d225d0aee06f82ba87bb1f8c1ee446f88de48ca4cbc9970041371eb16802090cf0934433486f843221ba0cac2170329105e10b84168c9715ac325423986ca371a048c2390121052e01b814a9cc30d6caab44e78fd2139a72cc4fb215938ce2a18e3296b7180c5ad4e4f87424d1a6e6d7872011269eb3689a6939301e44e44cbf862a0caa612d4ff300a04da18fc19b063d12b661284ad1b99309685b90bd09623cfa251cf2b0946411a5e4cdc11791280e2dc8a02883f11cc20f4bc996660be464a45298a5210fa4a2c331128a0cd21adc669017e0d6c9f987f722364944a7d80d72c3a154ca90498586ae59b44c24adf9c9e2f221adc0bf06b51db665f823d06a50d6e334967b06b61db452d835693470b2c1bf82bc86b70d6c3f9866904821db435986b50c1e36f2205c4a721690d6e334835b0eda2b7c8b086b314b63964ac19211017e398456f835b22c21db434186690d66296c72c92571ae6446c3eb85f925c20f5c06e811100c607f499a82d107363fac7279205134614e420584db225a11ec1b48367247e30cc612934b1772223c0c592c288171604474889b0815398605f8adf24ae0d6c34192e1188a458408881fd2ee63fac5e489a30a72472a72cc5e906b256cc0b083ee95bf02fc56f4e3d850e3b021bfc2cb06fe0b4256fc66904820d6c3b6967b0222296c35983592aa615c402985eb247238f41588315134e170c02085d515be587421889a30a221484824893d201239541438f809cab33341b58bc48d631aac35685eb0d61394e1b483671811393e1b397ba979333741b58bc8890f1f64243435b8cd20d6a726c35306b2090455849d5acda27521adc0bf06b5385eb2185c286b7) (ReplayFast.packedGroup 6 0x22b42aa83af0ce61a4c05a80c300c2031c2288f7d2152189c2de406186b60084099801f00c2591c19840618fba161447288ad073602941849427064615d40308435081609e2030c43b0a6e14e40c282010afe01841eb8eaa8aeb15d453b4e1daf163874009951a8e53285c7678edb00da1ca276bc73d0e0651341644e1daf1655e4a8d96bf2db25b1470e86d704f25ca4bc9470386321c0a6aecd5d07c51ade3148ebc8d5b19a476b86ad054a2454ad9850f05251ab614f8ed7122a56cc28782930d561ab435b847e9db755b459c4e1f9672387c59f4ed786e25bfa6cec20104063672766cb1507462cfa55fcabf1e550f4e82683d31d953b0ea1e84731aa93afe1ad8021122a195c73940a38412028a756c6cf12e60cba61ec219161930de113821d15f529de0f688e510f629dc61e9157186d29debdb89688aeb152c2ba437186b6008426d8ebf1d5a29dc26d835b004219641b84a778cb229da756c387053e3ab275fc4db053e0a4e14986b29d5b1384ad989149bbb0c84a138ddc9d5730e49518c349adf3ab457e429385263aac3fb835b004235ba755c293262e3aacac1847e9d573aac14987f72236163c52d85531d7e4124c118c1e9d7f0a4cb3a8c4e9ba337448244ebd8b9e518c1254e55afa63952366c6cd09293aee4b988709d6f0d9c1b48b109d471a147494ea1856e5c921f1c32d28a60cd2140c3e31d720a047ce4e4b9c963b2a149c29306b600843f98d6e85273a8c9d8835b052639dc48a8a5b08fe3a84a884eab9d562452756c2f917793aaead98a5b08fe0d642f498289d474ec4824464385f2327204dc09b0572190a750c0c3016a269c02f89d49787030c02247298e522bf45e18bbd08da0be47f74419aea61062738c4210ac903a607487d095c33b3c0b88f2e86bb0d745704d6f8d6a18246b7858a805b3c8c738802c9d0f614c7434e8da66a2dca720c4051db9352e11f8d4a9c434e24a8e4df1b09a1bfa33dc67b1cc500b67f8802d1e4d0a4e6f88e211be20a4c7204a298c7210fa37fc6ff14520f8e1f1958e94933a345248fee9d2f3cac25790509d2b259c2e14e87ab660fa4a9385f106b139fe8518ee3080642e273bcafd06d62cf26b4c5eb1ad1286e04d8a1a9ce72ac41aa4e7182ee05cc74a4d4b9cde09da696d67f1129316e6a58c5b11b234b2737c63b0c7e200a179c20305e539a609683209ccf1f44b234e4384425cea720cec1051a3d8a71ec5451721388671e8ea69c0326ec22d4dd798ea0e746b04dc3ae760f1c3f28dd68a77118c2a3853a9b2b111421f85271435262e4c583ee9acb0e8c6ca4bb58dbe2ed24afc95f07460e746b24d8f874a57f26bbcb9d073e2da2625c6770cea312a680c8a90495262e8c4898a990b1e3c3c384e28007000c040439983360e62001c0bf0005278e017812d825a390a258d07b20fa1dcc83b440b9c42278c258840a917f1fd445f4c7b8fda1d025f9c55329512b0e56190088c7b06b416546398c7218f25dfcc8508612c9e665847119911486b748c0708ca30a224bc521092d2bce2a9849695bb25ac56e4ac39a02401253dc45d08b64e240fd82092261215e1db870f13111e861d28b268b071fb43d044e3876e2bca1aec36706ba2fca26ec8a9048501fe6c7938880072b0c03f88570e6e399c26e858303fa4e8c0408003293a036cbb3970529f659ec271844490af000c5618e050b0607f4be5808100fe59ecb8282d105962db41d28445087e51143208c0f13b2138a1c4c3890c0f5194190458390ae4e8c0408ac300fe000c733970505a20b2c303873d0e7e137439b949d0772160c2ce8c7b2d3616ac53d89aa8b072b0c03f86070e6e2efc04093a30006399c26e949d07720b441d28b6d05965f2cb3d83db0b0642c43299187088a149c21f458387b658f456c85831a8d2b661598e768c0f000c5618e0505a20e9416597cb010259ecb98860721f210fcbe08d8b2889181e1ed963d30a62b6499a83e50c0d32c61d88a9e98db1c3c4d34ac584260b9c1ed4ac380fe000c16580810a2228169228ac3140716c42d48a028a17142c89b8d77275d1ed6aa583690f6913762d885a90c3501fe03f8e6709ba5a6c30f86f30b151ede13b858a89bb39a403f84dd0bca399c3db858b0baa186a3dbce670c3d137603f8003010259ec6f587cf1fd6245416590b106b101fe0408e672cf601fc734861f1c4a07f407587b709ba3e041438a052145137630f81fd304e020471284dd15891ede0fe83f3209101fe7338c6d0c3e020407580031fd609ec02a97e700fe1bcc02097972012403c77e8f5f1e4a1edc0b9800f231531b6040800318da1d14712967b1fd60b44192823704f25cc487c8d8b1ce64022636c08100060b4416583a5087e511460793b120112b0e22294fb01ae31b2271c5091586136226ec4dd0602138cbd78c2889c7138c6e14c7b8f9a362c1c24ac5ab8e0c0426e4a23af7a3aaa454c03b007a3bda13fc27f28890e3e3e782ef8f961b5c4dd427f935a53320d6c43f158a1112045cc6d0889000e001808b10ae4e8cbe580811cce06b4a3382c70c6e09fc17782bd0cde22a4b4d8a23100632e41c78c7a9447000c04097cb035a0b1c31b827f05de4e8c15e946710ae0cd4196838918f522a60fe882307765c42177cd8b2faa57e4346827684ff215c9d18081297e010419583350dd6)) (q (ReplayFast.packedGroup 6 0x3ebe8128775204d3eb6b758dae9c77074471d81be9f53378419844a3894641227cfc75b0fe21e7a7cdc4a11dc13e663388cb09f234b5cb654c2198420a9a292c52508753e3e11e805f005d3e362a58c589eff58ccab489ba9ef71cf430f4f7987ce4d8a7b0c1c7282a11fa141d789282a0a0a7acd04f20a21dcc8254f539eb23d4c16a8f609eef119c69b4b8b8bfe2e2a7bac213025a027a7aecbef0682307261ec21718793d5615b82c89e9f1f742c242cd83de03f204dc09b05730ae41664ea184b24d5a56dcadb1e3938669078aef05d9372e75c80f31df928ae82c8a2b1fe1129e253904694573c1c7b890571456419a66fcf071ee23f2c07b88ce93a33e8c68286df21bd22de4e888b719bd36ee433826e863f009418f82bc9af351d41f141a183421592554c2e715512a0e6dd83348cbb197454140e9893e03a40a84ae98d9627ca550caa1161d2a562358a94948f0dac5234205840a3df2291c7a71c310e2611e8522813f027c1c443779b8e0dda1ccc02b073103fe3fa80fe95cb1d8c75049e19b8e278253ac24114e92aae11f8aaa957b00841ad8ae894d700841ad8a6a936b00841ad89b4951f00841ad8abc8767056c1d947018fba1c02542c23d151d249611e8a848f2715ac492478b8f261e2a557c4ff155d2a563878ae493fb090454a46dd8dba27f2229c39d08a51dee03c877a956335e47be49d386be372a29dd4b10a76274a18ec31d04c227ca4e2cab113893006062964697eb300433c8bf4949b00ec5264e9b82e605dc74d4c37844630da7a6c2592b653d1e2d987132cfd3d064cf910c938b028c4e24f3da6fe098c3e789d49e732ef41b58c9c9e6b2ac44e24ebf85623afa701c321057609ba5b7c26105412ca6701847516372c6c5b7839d16513cc61ce8c769e5f443c22e868b07dd3cb6182978096e32e142338b709c33116c22e80572d79344e6898e1919c53ca612d89b2972315bc5c84aa3936609ba0e2c58f154616420dec1c5037a22d2638c0172b5517266388f890b923e12793cbe305f630c20ffc03b03fd075617682f105860752791ca0108c13c862388c048343068429b4f1f8562236a57bc02f14022bda78dc6bf1e2b50b41224f118fe2489a039c03700e53c266a194389dff3ae41fd90009df71fd48dc4d059a0a5ce26a1c85d1a850faec0980e301ce0faa777c437058d350e6a198530b4e56626cec5531b3a14ca776c1fb0b293b7607d80f71d1d3b6e1ce8d6294f7511453d478f8f0e1e3c4bd4ed7829e26040df4ecf9dd603c478a47b38f66485a4e8c9d114ed236e46d82ea97232e445c14ebf84b600ba75bcce519ba152c6214b91973a15045c847ff829e1ffa395c7e30e553aae6098305160d39fe6ed8305174539de116855f26d1389e1168e2683bb157c0ee4e278abe076c8d08e269ce3157c8774e1da00e4044252900a8bbb17744ae4e17847e09741748a829bdf06fc37749e3849a382411f82e704b60ac44f145238f0e1e3c3768522988b4cd489694388607380c6228d1306062c6a6a1c85d30a6264cbfe82ea83ab080c0fd81d4994709347044c8b91b644320e3ce7f038e322c2028ede9917071c8534af588e611c459d4a0181c228024bfc05708c1148e43389ee841f148c1078af50a4a25fa0e3c40107fe3b9a0dfc1c7037e084a58fcb8907462c7a640c5d1285a092a638c5d10b96430a5b4c4e916d12b3e7c18f7f1f1129de6f78cc8939f1f044e74a6998ea0e8c6d949db9946337a1c9d4af26ba0e4a4e9cc8b0a8232024e7c7c90f9e1c5224ac4952d1a1b324e4c6271d7914de4d08536841f080c1078af4916f153461f48ad874648da405d4270eca4d72394cf9d04ae4002330c98d0f3d195e3f789c90d690a4e2a48e5a813b02744e742818c9e453c40c4205840a3a92093c4451ce210fa07fc70d2b5d018603080ff024e0d6c01086813065049e07f82a505020a4c030835b0042198448a8ebf1b7a049a304d4030bfa0fb400e81a487e30fac1f895ae852703fc6dc428181fe1aca093c915076e1fdc1ad80210cca195c75f84e315621b3c188876706b2154cb4540ff8cd2018445680610fee446c40586150526141435a96d9308a049c30484db0c1e0d6c05287292f160a046b78ae30aaa03fc513412780c222b4030880b0c2a182414987af308a0d6c3fb86b50a0a183c01089950e6e5fcc3fb86b506b64b340618feb024e2f241988499116d251e75b8e769017202c03088ad8fee446c63582ca90170a7c03082930a1a56cc3fb86b50bca0a4c3d7850d2236296c1ad8021259a02d4061898110163a04b2384d9003e546a405cc7113560cc400f813523521362093d6472e52049c4a38acf05911d4e1af8d428e530d6c010875314b6385a356c9db22a115fe72590488aeb142455d84d880c31ab4030845186b60084340880a86e30f94284435d80da089c8e388bc852356e4837877720d109fe3ef829083932cfc1cf8b2e80c31ab403087f306b600841f0831513a6215c3078a6882673ffc7fe87731ff5018633486ad0c1e1fcc1ad80210d6a446cc22899500c210fc3d082cd288a0c6413f40618d5a0d6c3f9861522361bfc50b8edf06b6008435686150c120a4c52d97f30fe61ad488d873d0c1e2654c22867f0e060dc40ce8ed7075e07241cd86ff0e52387450b8d5b1ae60d743ee858511ca) (q (ReplayFast.packedGroup 6 0xf6caf997671ab2366c50f95e4830306540588003053a02fcb3d83db0056554c0bf806306b62af46a98c2907e605541108181049e5d9c4158c891bb2222cad0419580060a740bf80b1005602fcb3d83db0bf20d6c0f08645032a553c1b7972b06de0bbc163839b073226c45ee824f250a35cc229439986be088469b8ceb0cea292a1b7c2ef06de0b1c1cc835f09fe2314457867719cd0e661cd822907320e941d8824f08a64a141de8be288a7312c5258ba6877b4a146c4875117a50dbe16383af06b60e941d8836f152630c21b7c35b06de2fbc6988c5d09fe235a1b7c35b06be2f7c5fd8c07176e035422942ef86b614841af8a3706b614841af82ee832b07840318003053a05fc058802b017e009c03b823f049e0652177cf772e5507860318003053a05fc058802b017e009c309860d00ea01dc165843f047e028432091c9035a00bc6ca89d906361b5a013d4550c1a1ccc39c802704ee18e44c4843e804f1cf4b3d83db28aa17e41ad80271b8e53d4b7788031b2a078432283bc842b14240f8c70d14c5044e03c8335065a04a44be402b817e000c058861302fe51540f8836f0226162c01589bb0f9e1424249831b05dd044e00180b12cf6515406e8113045607c41b7802b004a046410a829d07b64d5c309860d02fe09c41ad8e0b0d5e18d442a84910b72124c6f684db0e7e194c367874b0eba1d7c2b282bd065a11141cd8645092a14ec9d693bd08c634f46d3835f1e4255b224ac35b01d612547878acf0076233c7e68f971f8a3f7c19c948e892b402ca678dcf1f59124634e842310250dbe015873d0e661ce41b7869d12e618e4409436f80560dd20f8c00300ea01dc0f8802f047e0b2c001807700ea07c401780dd022608ac10a80b1053a59ec1ed817f0bf219141b78421077a0d6c1cc8491136a0d7c535449180f20e6c1cc8abd107655520f0c27103c10ef61cc8abd09fe26d21ccc0790736034433b8a4a86df1914001807700ea07c40178079073603442e080dd022608ac058829d2cf60f6c0bf82710bf2018c1ad845d087a1a744ce85390f3619cc3e1836f0e861b640f08c2d0a2e19443ed892f12120bec35241e180f20e6c11f80eb03c20e641de89b108e226d21dec35f19be274a1ccca6708e229aa1b7c73d02a226aa0f8c0dd022608acaa08003016201d403b8027084a495457b843f06ea1cf40cac2c11d3902c6001807500ee0d6c6b587bb032a009405881f115ee10944db843e83e305fc9d8851103e106560bf93b1017e0d6c316819506de0abca4e835b000601dc014817f30862e3c1cc85e91c16143c0f8d0a306b614849b9836b2091065605f945506b618b40bf819503e20af41659843171e19c48c485e70ff21f321ccc35b308614445e341f186b618b4001829d26ae036c2188bad087d06560018077005202fc1ad87bb00ea00bc316829d032a12440f882cb057a036c6c587951c7d07c63dd862d0ba6610c24e8d5e832b02fc1ad862d02fe000c13880eb0a1e1abc0ca82bd05962e3c70581e106b64dcc1ad852106d6337c7f841e19cd63e2a0cac0bf06b605fc001829d230241244718d55031a11c4851417f80060a7403b80630f1a02fc92294fb28aa035c0f08e250fea1cdc0bf8a29011505fe1ad87f528aa389428292452a9e53ec30686130e6e2fcc24a91b9255e489c29c873d09b659ec1ed80c72a8208bc32289891cc20b1c329839b0e96164409c972902a20e640bf81950fd207c41de87810ada2eec5d78bb1176619e45d5478197fe300c5fa8c0a8adb119c410928517b10ef65f38bd11752119c94241f186be088462d82210ada055cb978827105220244898d2f0f0231820cac35b158207c41ad8195077907c61ad8bfb183a308c0f88bee877b0d7c11092cb1ab106561ad83bf077a06541af8d3118ba23646ac419586b62fec61888d9176d05feaa7835b1fd628140ca892d126620ac468889102fe28647ae8c1d08fa308a50cd70305f65b820cac35b032a20ac0bf87811e4d065644581952e060bec3c0822117c506561ad8781186232346e98d49032928161ad94cf140a24b43c0c7df0f01281641588d102fe30345ff929b17d116462c88a2f135d164601581370d9e204a0f0c0bf29f6035c92295530f1a000c14e807500ee0d6c3dd802f03c20d6c6b5862d29f6035cb3d9245255e022c2e998430bce164426c813513220cc22c8d4fb01ae491404592af2cf655041178591140a10f42a98c250a1a307c13d8ab11f6a3cfa2c8c08b0b22486421e4591845e10cc286859083c302fca7d80d7000601dc03a835b0f7600bc08c829d0f1a4914aa9967b2a8208bc138810702520d4c16582c73086179c26c81e1140b10cc2ca87bf08290786a7d80d706b603ac194850d183e28ac50c818d156239ac6bf8467119e07847ed49918baa26423c6c0bf000608fc53b8077140a51541179181248a009411f85d3058218dc53e945d15a6179c3c68e271e212b4e31b82c1047e2b4c18f4f118c1a369474e4a2b8e62307c515478d8f1a3c4253bc077135e25f404c94fa916f22dc53b4fbf8c2a307a4bfd43912fe09ba7dad0bd1fa6426c8bc8fb49f7b218c9b895e09c772c7c17c8d1107463132707c7c11c1d076e11581db029a053c71d45ed8bda5db21c6cd411b6a0e346094fbb857600ba7dbc69b060d29ce3bb8a732051) (ReplayFast.packedGroup 6 0x9c06b8003295a25f260eca0108b9303607886209817012c2f1827d29792dfe5c38b1f16fe5d5c5834c0585fe3cb2601c21b26052b4ebbd89f72f152b1e79f84011e7526362e1898d13121e8a554c28d28350036a0d800d190d29763788ad288d711ac56343f384420fca388c7132e3517062e0871092b700044ad41ed8a8e07b21cac7f722350c5e17483948337066c18b49e5843a30f2098c0571551027e098809e80530d6c014426784da16cc11e85a71e82099a0e1c1c3000227922bad4950ae91c060138a5c87670ecc9e745698ad21c02304c5b30c111ac611e86b097ff00747014bf5a2b6370a529c02714a50ee61dc8e1687e346a41f84ac587722b123c9c7dd0f252fbe2e88f1a8e2316cc38844198bd2106256cc23f15b12f9e2eb8c8497b3157473a4bd183461d94b924bbba9da0a9a5d9c55d27512ec605f8b5e9757191493b4b5f86b62d7c16840bb86b602ecb8283af16bd2ea6743936296bf00a41634ad387620a6a567c0272d992b1e38789bc93d30934704896f13d231b21cbc27704de31b405783968e2b1fd43a388bf16bd1a062a583a1a5ba0e8488c88e70c8a0aa441a8fb90595088e30a868083db088c27a81ec854b552415242b586d61482014c715000619bc1618637047e59ec79a8027058200a4328800325560ad255ed6bd2872382a15ac053047e0cd419682b502523afc6bc4a9f89920faa54ac02702212a2600196cc856b08fc15a8d5693bb600c15340298e2a0b0401385d713ba00a43638aab0bea5c4441183bb2e61277638a80270ca108ae11589dc8053175c3388029155617bc2fa8715049a38240138ddf09ca26e2014c24d1c1219c40148c0f05d225cc37587f880531b1436585b30e2a000c03a807704de00a41ab471585860442335c9bb0d3917c60c684711aa9134e335898d0e290d4e0138ac285df000c01382ef152a02fcb3d807506a6525426c985305410d4e26a84d30be20fb2177ca9f000601d405f967b152a009c1778a8906a6130cb884a89953e0bbc01380db15125c421a9c35305412a7e74380bf2cf62a5438c800306ae09049d786d50c7a27cc13095b2952b0d6c2908a9505de0dac9b980bf153e59ec1ed4a9f86b602fc54a82ef0a420dac9b9870f08d6009c001967b04c20d5cb1e89f305a20c942848744952b52e401397108b973df42e590a695271a2c22d85e90bea1942266c331099a509a543c2710005002647d89010ffa2144004824894ff1414c1347118e222b1a53bc74f0a7a373a0ebc20303f6075a539d5b313fa44da535c5d700be17d41f784c907da50ec11e873b1312170c36386cb18fa1a3c4ef4a6784120d5c5774a63980a5eb2525c54b1c790d4ea1c8d3a826704cc5398fae82c305841a94a37a0a2412c2529046945f0d7c6a247438fe61d0a515c91507a5003e007948e9453000c0304109808605440848c70943f1cf44c84109804e0422148c291207e40e43b9903c943b512415e48a598da2292084c10b0212399c6518650943313e4b44478fa0ca014c328449d8bae12743c74a0598e24194288964700a2013c11689e493a703143c149cfa46e2e0a4dac3eb271126c685990c509523d124bbc12d1cd21e1c1a689768fff1ffc50648c380f2067c461499d8ea2085c0c4854d1d05262e18a8f46923b4c5448e492f8d7a53a2330d5e72cc24ce214dc661153d01c603882210fd2180c14d83f2925b26e4a5a81c692474cd49c4897e91c70fdc76048df939e13420eac2c103a9233e30582a6915f16442f586fe90930594784483b8bd220a62ea94609043187c8ec80608f77174401b828d048d1e6e1618d428f2b0a740014791804e02022cfd70901ea21242cf945687431d441d08d888e4b175439e872510e11e361828d5112751e26543807a8cc301e43f6860d0c2619823c3c02f04be0c823c0c797078d1c963c8878912e63a5238fc671018a528a07ec22501f919e61ad91d90102018232ad3b12dfd194615080028b2309c42b6c0030f89149e2e8942d048d145e38f87250e463e4a25dc0412b5a000a24ec7ef0baa1e1c32a86ab14fe3a5224ac4ff0da1124e182847506a9124614e935685bb093416e44838e1e4ce222fc3092c99114e5f58a94868b1f741a2930b03de07a49be43b78fba14041118585076e23a21f9c30106ce0f1a1dec88b076f20ac1ccc15709da4de21c1c7f512d60edc22f92271c16149c99a898b16e60e0c1f0436f82ae13b4b994355843e01b428187e506d660fc9ee41ff800604420f0c0030229065623884ba8303365421f91630f9905fe1ba8460822759b41aa86cb0b8502c624192e481130becb6b8922810f174478a402b8ba24142013c003016205fc14e827100c60d6c0159553017e009c0ca818103b61484001827103b63fac17d869f1e06021c01d8f6c810f3db411088df04e203ac4678243108e213c4298815014e002c0428089010e044c1cd9703111e07d40aa82511f560b047ca41dba0be3fbc8298fa71ede3c142e882fb0bc607fa0c0c19500c6000c14e817f016200acaa980bf004e01dc1ad818103b6301c4da83f32b960e6c1278e9c83b70d6c00180b10056554c05f967b032a0fcc3f58063053a05fc01383db28aa55040f0836f0b6a0ebc0ed436f943a579462e41e186b6000c058802b2aa602fcb3d819507e61fac031829d02fe)))) (q (q (ReplayFast.packedGroup 6 0xc0410b8c17175e04ec23888ac842f1fac6ab83f280cb304c1b38064816f02dc1ad8daf182229a41809247111a24241b3830100e22d6c12693571af502e60038c9501b602e49c58cc88173036c0019547017230ec5e2835b0af202fcaac8b2709fe556cab68ccd04f208dc1848311195e18acbb38cce817330ec631839d0bba32ba05bc2290442304204bc22102ae0dbc27688271056233444584bf0f560f1a037c12d0661001e03780070736447c06d80bb12be2d7c05b8e9d0dea1bb44d44007aece02ec037879906b6303c0038c13158236bc032c4ff1c21001e0378c0f012e02ec6b9851f0f32036c0038035042e019426d8c2d0172184c4d486eb0b16490415484ff175e319c5fb421782760d7c7c68a2e827732cc60b40658fd216048e588e511ce20d44898065134a305c5f48baf17ee15a434b8e6c80cb239c489835f145e316469588fb1cd900d67238c10800f025c05d8d730a3e1e6407597031116223c443882b11da20dc43d8007042e555455c8c1118ea36cc6b08d3f23ce4b449738ca3006a04ec03285a0842f036c26d8acf017337143a286eb1351001e05d851f01b6118c05f80b9185a001c2bd92dd092a2eba003c4db18ea306c6b092d10552217488682cb091e1a34003858a817302ec05f851f0f32036c1ad86d1182231d46d98d611a7e4b449ed8ca3042e0aa41848063027206ac8868331054e252c7834097817635cc3cc835b0ea6025cb81888b111e246c47693b115961b4460884e71a7d025eabe8e1080df0d6c0688bd71a1a1fa4567806f012e258468587f52ece03fc15382a11a0e018c03a807702ae13b438a8b6725521cd4379835f19d2094c13087d513120e5a04bc35b012e01bc567839b017631345af82a702120e8c4e694ce812f025c1cd8bb0812f2f5c110835b1a1a491c44788ed012e1254685409797ae08841ad8d0d248e223c459806f06b6343471280bf2716141492280c71a0e48ac67e406f86b6343c68685ff17ae01bc1b58acf20b501be5eb8d0f0a060d6c68685ff06d62b3c068846708e233f4685806f19d208bc06e90630a1a025cad9960f138e44dcbdc963d017225da037c35b1a1a11c468592af1a22119c67e8bd70a0617fc110951300de0e8c031932f18992586bb38d1112c20d6c6868471042202ec626496197ae08841ad8d0d06d60d7c6878ce9092a239c48980bb0ff63134679854b12c223ee32288fa9aaf223c47684949aa70e94742479981b60964af38d8b05d6009c5fc449d8f3201e424e4d518b9e49626a5ceed093535262ae8b718ce25fea269c18906f50f3e2598b7082d705ac0b783ce80030004269498d800226323ffc0010ffd28360008a0c92ef00044bb4a058002281224ec001093906f600081bc95db0004576418180020602392c0010e49237e00088de984300046104d4580023dd2074c00101d11976000865c9a7b000476b420f8002083a69dc0011bdd06fe00081be8d9b000436646098002182269bc0011d7515d600085749a6300047564b2180022c82697c0011a9534b60008e6e825b00040964639800218e256ec00115b91e2e000878a9833000460c4abb80022aea542c001150917f600085fc81a70004069498f8002263a2dfc0010b7d139600084e4931300044c446538002194a4c3c001130d25ee000897a92e700044b9496f800225ba68cc0012a15259e00089668d9f000436749578002255a45ac0011169215600088549007000440147d580021f523e8c0010fa11f3600087cc842700041094c1b983613e42768da09837306c26f8c109a070c1423b972699cf36a46db895918ed14ee00082e9131d08fe000823f1cde1bac40944638a764ef42318dad0a96369a66fc00119721364109935f07d932e61048d02813b000404e82bc95eb087c95d471195ea2ce423a8cda84a7361438787f5045e545c06e83831e5e094c91387cb0d0e1a2cab4849704ee1c444dd4ca384423462646ce9b1e9132263ad8e44990b1a243db4217842e5752639c0010fea03fc2828c7298fb0054012895093d700544f5483fabc24f2441f4c618612578262dc3ab07210d2e445888710ea21ecb35834a91f7239c41a88e510f623ec6a64c4b8dda1bd42e14ac9a0ca0b1a516c259266e0ac44ea49eb804a3c7a19ec21b0ea259942a684e923d20cf4a7149cd87621bc419a49519e5227aa108c54b042123eea1292d08ebf1d7c15347fb874a0f323afcbbb226632e233ed07520e20fec76a464b8f3a0ddc1ea431f80f2170c15e875f063d15ae03083d489731dcc72b43cd80f21c3c5b98e7b12a2098437986eb15910c3e43d8e150661056697288891226223c4428837110e1f7c10d856b25921d3c2d29261271a20c487e8039079a023489f86bd0242279c47d87fd11760c3c24480cf0c9612e40ac88f30ff619f4516499786b60ccc5e4482f8fee19944cb955d0d690b36036882f103a0b349bc49978fee265c4e69324896711a425944198d06106472f451d860a4b920a3c5450e9e062c10d888f106e22142d281b524be14740908146987b1af425481212921247610f922326f10eb61d68f9e87230abc1c882031239145e28b8de71ee1305612d88da919720e446547538ea60dac1b08be88ea71d4c60a4c09909a240c4974a47948e5dbc604472b8dfa1caa612cc7102a1308e2f58d2c92fb) (q (ReplayFast.packedGroup 6 0xdc74c47798fde04ea38ac38103be09c4349900b1ebe3ae42e780370e2a47e4123862910963f0447e864f0ef20afc7fb46438c2a190a362c7730ef241f2304c0372ec1115e855909507ee3baa1efc0c100890e0630886690c160d6c01084570fee0e542c48c2f14b65fcc4ca8553259a15741ef86c507d2130c2fe86090dae5f341c082c88d8b18540ef86c508ad1d7e3548510840f081c5258b970a7e2e720a4ca33109a240c4278825108e22ec2e881210d7a16642448149296624ba392c1350661077e30a851106b61c5483280510c2219a4899829d007e1c0452d85bf0c2a182c01087f7072a04ec0ef87250ebe0cd419883af08760e9436a850d0396154c66f475f886a5efc3a98fea8e4b0d6c50247158cd2185416585110cd20e5463546d186fe261a362d78b0d531fdc09d4333853a19a4354839530a60cccbc546a9812a115e30a8510812b185414e8dcd1b5619a41ad802114b611fc99a985300be115c04a80431c5204ac01744578c2a0a746e68dab189e185414e866906b6373423f843f0276614c21287ef0842115c22280211a7a159233cd58b20c916fe39e85d50cf21cf41b187f70b7e0f7c69b45bf8cd2296c305835b00421cf42ea86ed0b7d199e43f881887bf199c35486830c2a36ac43886c50baa50aca7f860b04e2058cba78fbf202640747d08fe707be3fc2354c6830c2a36ac43886c50baa50ac14e98530cce13447df901311c6405a333c6830e7a36ac2ea942b29fe09c4333829d1c563fac7f190071f3a0f7c80046679ada0182321cd370fee1442316c73d129618b46b587248c670c14ad4462b85fe190a2d0c34f053d16162118e008b030d6c010899481a30b4c068899e8af70a8415380531b7505ae47a816a867b23d419e456991ea50222b3c8f52681158647a883c83eb23d40fa451f91ea202228dc8f50f79139e47a88f6897f23d447944299ebe00f4792441394ea26121fcc1bd26dd0fce028936e872f0b9c542436f8baa25cc2e142f7965a3c22111c9b70baa610c11185c2855b0d7c28d427991be0ab472e42238c66200a10bc50512210836144824683570bdc203417b8ee612ac10640b9a33202e41fd83f91dcd02e6720909080cb288c05e82d300c902de05c8bc902f602e405b800701a23e8c20984070172001c7d181ab132e342a0d5c0b701a202e40038fa308261fcc0bd81ab04460ebc15382a10f9a51b43af41ab9a2202e40038c4d1c76152c05b80d10172001c7d1841302f62d1c5eb821f295638c426d86d90ace1914024417b8172001c05b8159979218547d140b9800e2d1c5eb821f016e034405c815906be0d9c6748c950e1e05ec68687e9035617e4306861304f234448d9919110aa136c339975b0d52342c48782171122602a13cc1ab0bf205ec6868007168e2f5c05c8367192a02dc036881f19fa1fa41af8ce90e1e545c0ac87fb19e620b4447888d11da207444289092b4a2bd43548d0b018e19cc1b7941508c106ae05b8bd701720d7c6748ae71a2205ec68687e906ce32540ac8007168e1fec679839f105a1d44445888f111220ac40e891304f21b643bf83971a161fd407f88bf1a0e136c036815702025cbc8dc81ab18990e5e05b8bd701720d7c6748ae71a2205ec6868367192a1fec67987510fd2001c5a3882d1112244c1cf82790db21dfc29c888f11da1c3ca8b8159043e03442a58f4f27aa313426d8d0921de4654214829884f305ec68680b701722f5c1af8ce90e1e001c5a387410e8a1fd426d8d031a1505ee05b80b917ae0d7c674870f06ce3254068861502f6088c37593fd16de198a0acc0b7000e2d1c239846908ea342c67e8d0d0fea46e4626882f1a220e8c0ac41e183de2bd205cc007168e2f5c10f80b703c20f04445888f10562074442827900da0e6468385050172450c67e836f816e14146fa85db2a0e313449c8d111a1211ec9c640b9800e2d1c23a846919fa176c05c4279800e2d1c1b78bd683c309e4447881d111620ac0038b4717ae087c0f08d0d072e342c10b806d08ea04143c681ef014a05e409c81a9189a08b49ce4397800e2d1c5058bd683c32f5c0038b4703c20dbe5058d0a83c302dc10b836f03c234421b7c6f1115509e61cd8007168e2f5c10f80b71c860f1c8ad8d0d0fbe342c68882170eb6199c54842539026465209dcdab185d02de6878007168e2f5c05b84931a1902de09d8d0f000e2d1c05b8cfd08d22f5c4cb83548277343c5eb8503000e2d1c036821f016e33f42348d0b0a221f8c2c293a111d233a446895dd1752341a05bcd0f0276343c05b8d0b04a6001c5a387e327a223c44488fa330562f5a129c0b71a16001c5a38d0f08e6094caad8bd684a7001c5a38d0f0fc64f4447888910d064b841cd8d0f000e2d1c48c8c950d06034468883a3073e31346799613032e5a846178a8315ca170c874814d029e0a6446780551e45085e6798fb3073e158468840b982b2344205bc0b71a1a1a0c05c8d1102b207861d192cd1899056668692cd2a0e265c6268d0912b215140ac40b9a5c2343205bc007168e343c2498bd6800f0194003835b144602e45eb83671a1a390c05b8d0b045e22344848b5b19fa03740f0413b8a062f5a05bc00706b6019451180b917ae0d9c6868d571c850196bb3806480e30c04038406581b6001c001954701720d6c60780b700ca) (ReplayFast.packedGroup 6 0x18f4abc90510ba20914425886909b6185c78181950d721ba40b3834d04b25c8c19683b1075e3414b448c0c8dd307e410081650a0a308471090448d73025413881f90402610c286904f02ca308416990450d3e0c1a0cac5731fd6016c092809509b604e40a9824d160e2e140ca8b831f4609640b38b590a0a1ae45c340fb9fd603ec8224617847a049402d8043016a00ba2b9d0490ae60a7472586e920a115ce14e805b209215cc0b28599a82a392a2b9c05b024a059c25b823d105200bc02182711e0600c436c80950bd620f42678dd1208e1af42b9871b0c2e610c2e286d91ba23db482782450b321dd4423903311760c8ca09902a8ae715cc7b6483d853a392a414c29d00b608240fc882912b615fc417c849266920a61388f03010a3db466a8a4c903f35ac4d5481993325ed2374c5d5012a016c2f58617282a133c896870084f317ac31e85d5012a185c02d8209047a09644d481670e021ba43648278901317ac342978312d91f56068910c8f7b0dac60947af8a0a37d2081c225019e040c94747ab807a55923ccc5b10b5218723c6c7eb11311e0e24c95b3284d1de632989670c391db6c0b861e8ebf1f943ef8dda8e2b3a7c76289751d651c06a1c853b1e111b9e49b8a328b2b1efc2ca46c591a6139a30ec61d012a185a2fec5fd1a651ade9c48a7a8d5b50f423a818c8d57420c3b990808d532fac3294691807e0b42341c6a901861a1435495310d22025489587c11b3e1a0c82446a98d2202540018d9f06b654444a390488d2344ac3fb8d9f27611a0e48a937f134d19fe15f96308cc706240fa888106f9193e1d188408c9b17a431e4643ac7e1db231ec829012a1eba0e3c003038d141e20585070959189623895d68a0f505c261801f16421cfc2834615875e5c140b480c113791846ad9826114e503de33480f68c170ebc16345fd86d62f922cdc2a128da0a9a134c269252d09ae86a877521ad09a604a8269075e2454135800300c217ac1ad8021197e198c63445778bd6174c4fe439786d20dac5e742698bfa09ac04a800300c217ac134860b0b36098c2bb82b107be0e5a2bbc7f312d61c3c30785eb012a44342bb8a668b371c3c04a859b1845182e04a800300c21a14341867f0d565e8400e89d28bfb183c04a800300c20d6c01081f904d208dc6de859b8c1e1fcc2f5896b0aef27f4bf942698c1e1fcc1358095000601842f5835b004209a448b8d6905660ebc69885c284d70254001806104d617ac8f08c6884d7025400180610bd61fcc0a6814f127e09ac13489171ad234bc42183af130e0cb2135c09500060184387814f029a17ac04a80c51d460ebc1358c23003a38b22b0d7df1ab5058612f81608a9f5204553452ba646158203ed10f01ca01f2292c7e50a06228a26bc0292481134674c91b71dc1125e5be83051b35106602780511a750fa614393f6854b1a3c6a197c905490cce4b680ac85af0d6c4cc97b52d9e1a420efd10d24dd06a61d28319065d058e04a87908277098c6364109a182101477440f78d6602560ef8669021203dc04a829f088a0d6c089d36f009e0fcc69d4109818a03dc084833301ef044c07b84d70c2a04ec3f7866914b61aa46d5860b03be06a406182d7086a1084231816285af0d6c010910f087610642688a8b140106a6062811282c7135c30a86a92762077c85b411381ee135c30a813b0fde1aa49d881df0cd20d6c0b1950f22660a7421f844526ae1084211811282c7135c30a813b0fde1aa49d8866906b6058c5838b8706d631a4566416381ee135c30a813b0fde1aa40ef866906b610fc9d8879704e2109421084231722058c16b829d088a4d5c0894163a7622e440d4806302c506a68698f8b1e2e06a486842d79d223a9c77a8ef30353173c73e856482c72e449d88f8102c6436c78c8f4b0b9e15dc0f18625028206a42a78b0d05ae2c4a0b1c5650a563c340d3859a82274ecc2b240f78c16058c1f481df08fe19a4305816307d2149426b8445087e185409d87ef0d5218440ef85f906b609c48998c71053a125c9d883e92092296c1ad86931562428c6bf8ec31b0e03dc07a86230f06044c49e8b7e8a4b135c30a813b0fde1aa49d8861103be19a41ad86932a4a44cc14e803f0e0241245588ec32de62a0c86986b7057e3f720b1c4d70c2a04ec3f7866914b61aa4308860b03be0d6c01081630c7a190c2e180c5016a030c1188731304217f421385248c87123ca0180c5016a15945df843a8c7b296c31e81628b2f280c165454f985611cc58844d78c2a19a40ef860b0a9e296c9d88c1f072a1fdc2cb81f909ae52d4bc3454f83be4022268c4d109aa08040fc82090a9e17f216acf3f1d320fec79b41df83be19a430a875f201d077e0ef82d506670ccc03043818ee60a0216ac2d50cd2190c7c3838103be09c434984450c9a1e3442588fd057e193c36290bf227641da326c66907020d6c01086430d5a1c540ef8f831d4a2b6c7c48f7d0ee603ec5c442d58cd2190c7c387150702077c13886930ef22404428886b0f1a3a947ab8f7d01f6193418382d51ea119361c0827103be19a43218f870d261de448088510f1a3e0c7c4877315b623fc481843b0c22182c1ad80210c9a170c35d86e68ef344f43278fd90ee63f52326c62308461934c29890110a21e3410246438c2a1c546d586430c2a1de23c6c2472a86))) (q (ReplayFast.packedGroup 6 0xb4433783d3070f16bc3358a3e838300140e0833dac1e0e9474641c18086010400281959d0e07041f58d4326ae059489b963d0cfe065456c41c1800a01240208043002a517419191372e2e0f520cac66f05a1001602480130082010c203870503822924009804100920654203844b05660e1c02187050382006400a82990062001429c83b9077e0cf41d88d5d0b050cf6828853916363b2c820903307fa0b048268f5906790efe0098019002a0a643788329163640ca1dcc53905660fac386848d077e136c1dc86f10e7a0a9c70f43bfa0924644a8a87d3185a15345c143b98566136c2618a370771001600980410092101c0218705038200148288019008201240218013032a101c38281c1002a0a6400283bf08960acc13b86f1065217a458d9770891b006400987f507e2085c1f28276877f0f4c725904b20a218b482443b980ca2b3414f82a70c260ee2002c6d9002601041c3804300920654203870503820b4c38d8019002a0a64018813920963db4781802b0496211c427884d109622ec40a890310d20c1c3f483bf07d6085c00290492a2a2da43e94005896e130c82397650d7a1da42b28513000a1232225c0130082010c02484070e0a07046a183bfa082112c765438784e2132a19ec71b1a26204c35d8c811ed9070600980490032005414c93b5008604e40e083bf067a0c145608af90a520d7c62e83871ab114a65db838718610cf61df93b515aa14a45808b0f15f62be4589854d067a1a5c46c4529a76a0d7c58c8af916c60e1e2a688d91756393a0e0d74d060a2b5a0cac049032a0634182943c832b010c0208049032a0a9c14f80bd03820e1c82441c1802a065415398190caa174c3cc949d053e0b2c17382d10666070422282d10396084c06e852883832a7c22281cb0b0e070410941958c3e24546dc404980260064020804300c21a2c33482d106460ca40ca984d21f20124515419580c244dc0ca870f0e8627ec2848c271845065603093350a1a065405c468b812a0a9a335c2090c9518d61828dae899737c4a9d440787aa0a9c14f85eb04dd0e0e387861310a90dc6380821684573a5c824403b9efa00ec78540e5aa5e1bbc530407980f203920bfd6e700423072072d4791d4a00cc77c40dda7120b2ca4e82b70d6d01e631f807901ba05fc072936e82ff0084979817e81bb01e431f80270e8a0ca45af40798d160374013863f00621ae402a8635080e01e4afc8741151a443c3fa850906e2130c265822b06461b5c89b865104de3c2426b8e05239108ae74e81bf045501e606e873b0dd61bcc1948079137619ac31c82770bf60dc411783830ffd1ae606e80270d721bac379832900f2126a345c63f0062008403d8081226631c461280551e4606f49c486870d1655a42e196a128b91ae6afc8e0a8c7f22a477c80391e39143e87c8e932b050bcebd882af05e51386270850f20910cbe1d7832e8c63136c6fa461d8de20a6a105c7df0416122a30bc7d92bb21dfa2dfc8d70a96167e47d8e62871f116c60e8129071d16762e7859e8b330bbca8e4573981228ca29bc5bf1ef5142e2ea861c82bf0a740af4059a83216ccabc941700b234ea253c2a7012a128e39e83ff8baa60621a8c5e92af10b5e7a48c8d15c109e62e9861c84db09b4b958473154109b623a847116ba0d7c586423da09241141ff904c84035c44a5a8db883bf378c281802282c70284a4e415f82c616ba051c76d308501be05182fb1825005e03785d5003e17ac2ce8025002e08f431e861d0e661c04398815d8b3241220a4c5cf209d01be7b6806f1fd63cac0159051003e6134138859d0f5617ac13782d31d9604645329543109621a412685f900da0c1c3f48149208e04d481589752b46523a051c0071d5501be051801f0baa17ac137806f047a05744cf863d0c3a1c0425187391006609c4d086cc82bb17ac364863d094504b6253904a81473cac392979a80df07e405180bd041201bc0af812d02ba028c05e881e82bf0d3405180bd0661057602d85eb012a49bc136961f0d0504b602d85eb025a0254937826d0d06059498b8508825b1c6c05180bd00b608240fc82010bd608f41988335069a04b452b83af074a0ec4c26859d183226ac40c94270c261aec369821702be0574559853308c50576795815f0a660574231803d1ee5057e2b2853708425474822415d8a66118c7b9941120d50436341861a8147016c0fc8201014605940af984d04f23062051c1f900b6028cc2682011832175410489a90b7217ac11e82770c39028e0ae80a328d207e402d879502ba175405e85eb047a043439e84a306ea09dc344863105ae05647f540a38baa17ac05187390c39028e1a887cd0bd608f41b7863f0c72057402d81df005e02d405141df817a077c14e8bc283bf08f42f583510f9a0dbc31f805b0412077a0cac09502cf1a0c937410d8bd6187205ec5eb00b603ec93780bd0d0655e410481f9241e256c1368669262e10fcc22850b088902f602d80fb0bd609b40b280bd1ace412499a8e4a817b07e407d8d670412059c021810d00b617ac136816524de06547f58809250e010c2e985ab236a175430f865316da142405e91870aa628da0cac0fb0b5d059e02d812501f617ac937823d005e186c2e98df681f70a747658f6d03f2082414e811501f63fac138805b024a025414e85eb0ae6) (q (ReplayFast.packedGroup 6 0x67eace926080870e9418892b3238a0584021819f100e269a1f8c91520910f4e35590848403290c100410f874a043a1dfc0131e7902660098c1480e30d9c0384015802a02620aec5b702b909d63f4875e841b00dc10640b7800e02da0edc27503b50ee695f866081d31bbc07443a98d622252000c65b00010d162398344848309043c34393804a2ffa1a1c6851c310b6e76e8dca856f19b432e41f19b8e0d0a0d8c7f507e1039607283f900823092072d36f00a61944072873d0a1612746d240e580824dbc02980030ca202542e98a53083244cc1f981b1058618dc010832d03e2204c36986d506320af49ab80e50f8d081e0678d7c83e3174c0018095009e18dc5d682bd1a8a0e2c4bd858d0a2106c602081b1184906ee3548d5d0ca506c69b7871f0006014c0d88651012a287a0d8c05300aa007401080410362144428481f107261e0c19641b1829a0074010822d12ae06ec3054103840e11d453140838772040c66e8083259a310a041c1a706b62cf40818cdd262e18ac0418103856e339416d8cb70362310c50a8a1107721a4c1ad8b3d0cd2040c315867b09b61a0c3594103836215e415b8eb719ca040c62142db836215e415b8eb719ca310c16d83b906b62cf4315810285b70adc67281b10af23adc62182af07720e8c1ad8b3d10ba330c23683d3246d0ade16d82b719c20ea417d85dd19390ea616d83a9179a0adc67081b1188608742bc8d5717e90ea648a82e5a36624d438b87130db90b6e6668cb70362310c8f88bcc856f0d6c59e87ef0362310c2bc8a13179a3334bb991f1196e22ac3ad89c10dea05f448a8935056e138a0bec7eb23a623c444881410a9208742bc93090f0203c40be41b1836240142258ce11bc60bec64e8003257906c616d835b08e233820bec8e911ce20ac41a817d03d206c2041c08319b90b6e2398b3c82070d6c59e83a305c9020e6218ccd06b62cf404185390a9a150c9678ce519b207dc33283731286541c222839b0822330c05284690205020e6668c43179a1fdc5098083030a06240c58cb719b21d942a98535259e163c21381f909b60b6c6729689122a0c4466342db8cca0ea41b94083999a310c5e681410fee0d6c59e8219077e33642a992cf0b1e07dc26d818719ca19941b982db010611141cd86d908f602940da88cb09690efe6668c43179a05041ad8b3d04320efc67286650aba217c21d80a5082206c441988d527024f5c65b43bf98860efc5e6444ba59a5dcc288835b179a000c1348c791da10f4e0758de30d0a25741dc835b167a18ac98b83b906b62cf4315869319ca310c1d18a151422337475b8473246a4b7c48a8cb706220e941c843b995120ee21dfc18b030e33321dccce1167a378c1cbc47520090e162548830850711d40368ea903de247212bcaeb1795065e37586f31351065619a80191d39061e97283a32632231a087c197062224aa04cc025013227d207dcfb104ae4222018cee31f363baa00dd51d2009006600c804300920c8c16840198082003c02180490596005400c863b17f2527200cc041001e0a7c345804300920b2c00d825905ce0064021800500823fac6e68511021e1ab480240198082003c14f804300920b2c00d82b3054e1a2c00c86131026249400c89d9000a263c2f5804100860054009829901f6194c4d08187042e00c20c3c56508c6402a07dd3e10506170483685652015006e020800f054e0a7c2f5804300920b441658005002a004c1378385226e006c32982828037010400782a70086012400a801a801f010c02482d10646010400787c50dfe004cc2691370063004ca0a800500825e2a007c04300920b2c15482d107360014020803100320054009813905322db41d2832306523fac08893b5001e061c07d8e5516662f1438d806d0e29061e5e78b3f072e01b474f8eb317de3b12007cba5162a01b41af8e8b1d3e3acc762800f149903ee1c3854d165e2f041af87df00da21bc74f8eb31d8a061ca4740bd965a0f82024c0130032005402485d3000a010402180bd0d160a7cc0c85eb0cbe27cc4ec827701f61f2c3db8195058e0c8c36b94172f1506561608a81137d03ee02480410ba61a2cc0c8019053e17ac32f827713e6001407d82c1065a1b4c3298dcc81f70124020829f0d16174cc0c804300260014163832301f61cfcbc585eb0ba650545398f0881f70a0cbc48d4313bd02f600280410cd22b4a024c00500825dea002c04100860444002401b8f325272002c0410086012400280fb032a006a05cd3b500ca0ee4689401b8086010400980150032012400280fb017a0a6409c801b07360c8c19483b1276a02e42248fa32e4634143ef83d305f20c1462983bf19ed0f4e310970d077f15347278bab133902e69da913707aa0194689815d01725e0c16582a907720a1c10243b984ca0e1c620830516290e1e2a68e4e84cb2cbc1828cb4817302e4284850d03831fd44e5415d8b4e16c41328e72803703ec168945d0892006c2d3871704ca1a341c385f680375e0c0ae830300350576b8589ee81f70e943828e7b16e60b441ea838901f502f60028049003200540208043038202f416882c7077218dc15789831cf60f545f380fb854e1fec4c840bd838200140248041064603ec1e9861f046e02f41f040fb864644dc0098041053e0a9c07d82370a1a05721dcd45d0892) (ReplayFast.packedGroup 6 0x67c9c6851525910d0653c82a685bb09749ab42578a8e373a11cc7570eaa204c546422386de1ce428541eda3b222543f9898b0b0225aa0ecc0950ce207640f6860d1b4907b613c86eb0445076601080272d2d043e357971680230e1c24e8bcb199613346208011021e32a40f680830dbe13ec37e86e103b20d9466d8cd705ba1d3c30b41ed9796043c654815500221334620849d15122cec10f8ccb2b2645fc44788ed03da336c318849d17962a243ef82572551043e008849d199608e466d95890a8e55543da8ccb093a08e466d85472b1200442668c4117962a24387939107aa043c0d68cb509021914b8280c1818202cc6364239802213346208387093a2a2459d8bcb043e1f7c1a08cb50ea20b7426c87b50e1e138c36c86eb0de61dfc493893310f62244c0583d501a2492c2b381910471138e3fa8a890e821e4412b855f1db1136624e8751070e1f7c5448b3b1796087c665917f1112244c3bf88a70db2020c38787f50e821e4412b8ec885bb1274665854104731df466b4011899a31041c3849d15120e7c65a8239021e0c4464d83d500220aa473b8a89167603341c3849d1796332c66d81ed11ca45ac16e8b7284731364ac4823889b312741cf8cb50683133473b8c4084732f2c65481552b2612741cf8cb50fbe1334620838715122cec9bc983d104e0f5417c8873119a0e4442182af2c120d0440582091a861f2426c8cd283b312745448b3b1796087c665823906ca55ec09c81d919b5133624e83a3070e2f2c66581411e66069c24e8a89099a32d427181870316335c3d695931fd1138e1ea80052e520e42266c49d1796332cb5580830fbe069c24f86ef0a9a05040c484e9030e564c0028c6c870f12745448b3b1796087c665839b075e0e946208cb50fbe05042a696ab03121d441c391e709d2020c0c382a91066564c1ea885d0e1e33040678566893b338c1d88ce30e3e31045e58ccb15122cec24e8cdb2b1247c40be8cb505ca564a24ecce3093a1bc45d9449d99c62f2c5448ccb0e3e31043da808309f61f940a084cd17962a2459d8ccb19c61c7c62087b5010613ec0be8cdb07aa12743388e5906e6150c66b44cd84ae228a197c6d9065d131eace882c893b069c5448b3b0bba3012246ce6311ce244c41a88e511aa152c1d187df044238d43a78a772772498409f833ba1fa279a0cfc19f25c9098e6389133004201ec4de8a0100aa131a10ac5ab0b660ec43388a9a84031c2436b41ad8026007413189d481bb5c441008337035a54e410a9389093a123406b80211372543419d80dd054219bc07280532d7a25fc29184330b6631c4356826d13561cec6a54201835a54e424680dd01ae06b410a938913725434b9880e514de4acc35b8200835b06b410ac0f7093906b624e848d01ae26e4a8681ad2e220a84029936f067616641009549042a0b043388823066a0cac0ee8b2925660e2c27286ac8403123424e80d72a1a5cc4150805326de08043059723026a035c0a08fa28677123424e88a104e2035ca8697310542014c9b784dd109e205431f820109c60cec7e8941f1f460504b91433b891a035ca8697312e22280c52882c10776208a10acc6b0b3106b624689b901ae5434266805326de18fc450849d04e25cc4121884d1206213c40a833b1406096412e802100f60abc0d682c1042a31ac556851089c7123478544cd854212721f4c4e50ded0cee169849d091a035c010950d2e6231c404c936f05960a8416397110cbe19bc12e85c30d764cdc266833b0fea2a94b1989728677080445083e9109a240c4278815108e045c42c848d01ae1ab4a1e8a47031a3f4433a80cf075e0e944368c5f276a17f410a8189205e146408f833b0619133624e848d2a1a035c6388099266e5c4445089b926de0804169827109b654747e884cd0b96550c423885910da138c523818d1aaa19d43f3936c89c7035ca8e950d093a31c404c85cb04e24dbc10088a12a862134481884f102a5cc424682cb0042197c150825d058e4cdc1d28215155912d607b8002891b543406b878e88db2c141af8b56842b18fc06b950d18e25c441929427064258842e486bb040208548538e8904da0b0463542158e4251f44978c9707ea42820d6c691035a0cd2100cf3b1e6e0fd47a141ad95d20caa09ac6331bfd041e8728cf705f22daa06bc0bf2cf65504a86800300ea01dc13880eb137206b401484cd042a0bbc11794fb255e460406b8107087a154c2af858712fa04d4b9482a1114a15ec1379189074a066a09ac22f05424fe409a89e917b20e945af41358a1a5144246872509b1041e075950d000609c40d68029099a085417794fb01ae4abcaa0807506b610cc91394a90f7e12d420a94ad12fa080408381351b4a0cc210ad50d00065cc44dc93891c1649143e187cb015a2d7cafc8b810af506b621f82cb01420374a868003295a10fc22280771372319405081ad042a11b2266c8a10b96364225ac46d093a543403b89b929f652b406b8bed0a191276001950c891b1f043e487cf0e32135c2bd446d8a2226e2231c46308e611d46144463961e11c458642538eba1d841294453899a3c22226ca99152d112e2f48278884f179c13c41a58cee1132069c1a501a50e9e1d38b73062259c413090e70ec6114a20cc1ef238d0ece24f800508d50d069aa834102460eca1fcc6710f3d))))) (q (q (q (ReplayFast.packedGroup 6 0x19c06280071ac236cc7178b830c6a20b4443887b27b20c24445882b00ce000405d813901da0ebc60890ed046e00d40388f0081db35843a8882d110e21ec1be82a91112244c3f4853903a24bbc9fd40bb970618d4416888710f64f64184888912261d440008e130a720cbc8c9406b846613ba033cb830c6a001c6eb8d6118ea00046a7888710f601ac6d992d1055202ec447883727b61d4440e8189044a2ad455c80fd01da1b6413f8647284a06bc08f84750fd2501494881010192032c1558067100903f60c4813929be06ba076cd4f061e221a05dcb83044a0004322801b08ea21740d280b680e3089469f803502aa147c076817880d700040038d61170618d463a8d4f110e21ec44788371bae1bc40c483b10ce22dc454885390e9647a422f837a800f00043f48b830c6a11d4003806b016e03343fd8d3f055a3042035cb830c6a483400d400780021fa45c182251992255487b80b71af64d5c126807118210006609806b000e0004008406b80d6145407e8c77000e2e145478c13158214d438783cd0ff65cf40d58d630c1a0e740c484fb1b6e1fb41d886f1042a08e43bd40818c263712035c0811b6a2a3c03587ed07621bc411c83f880d703f4609806b1b4631dc0038b851b6e0ef4ad04081982601ac6d180fd18ee001c3f280811116223c43a891b307204fc2fc85291b6d01ae0038b8501fa31dc60980bb1b6a1f94040888b110e20ac48d887b02ae1da429481e500d604e443b41e58bf236d436c8e5d0baa4efc4e18d4080d703f463b833506620e940354157817636d4040888b10ea223c6db813f9826001c5c280fd18ee086429183b1050235040aa81e503e902ee05d8db70ce2297205dcc13000e2e140368769017636bc28287f501fa31dcad0888912261f7c3868a8f042e03fc3d486d9102620c46d482530f9a1a1c3448d7d09665cf443240bb9b6e03f463b80bb042102063f28007170a03f463b8219180656841e18fa3010236da07ecc130e3e36dc3ef8007170a04fc0368001002203f46d788bd09fe107c47480b71056328c6a08f4d049e142482440fd800e00040088b8500da1c7c6db87df151e081c17e8da309da055c07e83a71ac60e7c12792a881fb055c2768007170a01b438f8db70fbe08946a08ac11bf660f495483d91f460e7c07e8d7c85fb1ebc103c0070002004438f8db7027e2e146da95f706aa0dac7d183af209214347a68d41071a3ef41cf83090722358a09fc007170a14640038b851df6081cb9e813e840f1c7c6db8007170a12cca838da90e9e304c77d8db506d6177c28695f723721f0c0368001002208b411280e7271217ecabc89630426358c0c2839f2dda227c443815510f635041be82a9271d04fe6da8c1306d63faa07ed20d1ac502ee00384731709025e1138473117a10645574007800e5d9c6db4007800e136c60995f709fe38946d74007812e001c6d480bf0e9e1f7c609822101d62d7c05d839b18ee45fc0c58545111e22246b2959b106e2214489813f036a0cec9304097800e36a405f8c1301d60d9c560836b002236d4127870f18ee545c2468daf248a06c456780d6800f304c11080fd18ee025cbb38db7000e2b041b587ad1b6a358c5f985bf1b5d07be2cf88d6800f03f463b97671b6e0e8c04b8c130442001c70895a117e6154ca8392271116223c4438db51afa1f0443a80d50a4650fc0aa8d410f5a358c3a88566812f136c04b855308a903f60cc855b112d025e6d784ff182502062ee8eda80d70c249ed8d6280032e141b382ff09d20d9c0358c770002025c2a1881b111a5682035cb8500d60d9c1388efb01023e4430f8ed2812f0d9c5c282ff044a150c3ef83a32b42223c4448885122625346be95071b52067c2a2874f05fa0dba000c367170a0bfc11280011036223497283c118060f1c6db839b073a36d43eb8d630de21d6c1fc4001970a15ec035836705fe069c1128a8f069603f405b80c703de033c6be938922221a3c1eb80971b46081c21185fb0fe215742ed8c4b0002136c3d2839b12e115ee1b382ff09d1150e5c2836705fe36dc2748671014a2dea103cce701fa541c103434b819a16ea140c34b0022304c1b382808697304c1a58db506d60a021a5c6710c390a0614082e51ac50a0638f8c7705021c7c7988fe88503304c0328271073a069c3b481950de236d41b58f6b0ce20a0481e41e583ca07ac5c280cd016e033c6be920d1ac64d5c126885d0552150c63b868f05ba0cdc1ce8ac1151e0d2c8bf96ed1b6e36d415b8a5c8a87093c38f8db70fbe0e7c1a583c28a53222c43a888f07462e1411285230a52350429a81f502ae368c7a6960f0e323e8c27d8d628a6b033406780b71d4235f2294c88b10ea58049db45238312062c6b18da9074a1eb44d68c611a8106ae2918fa3170a089454781ab1b6e1f7c1e3888b1056304c1cc84e901fe368a291cb85016e03347d18225151e093c28a8c77035636dc1d192e51582221c38787fb1ac61d440c48566835706ac658451988e636ba28ac7bd1b6913ee1128751105a159c443424f9582093c60983cd951e0d9c1b580111b6a579c99b96490566204a127ca8f049e1c7c6db83af1f46304c1b38011079a358c1cf8ff6879b2b0460983cd06d636d2274ca0b1b5d138e3c1840a89b3560cbc544cd88ce3aba24ec69f28e10e1e6a180dc86df) (q (ReplayFast.packedGroup 6 0xec15790a7200a003c3cd8de9009609c485485c705a63b7c106884b10d23edc0368bfb073a0e7c5db871f186101360078d430075012e007900503fa004414b8ede807700ec02682d10096003c0578340809b00ecb89803b21520afc7e886291efa40146f4804b04e251c201dc00f00960a84a1c933502ca098405780210be5003e802803b009a003c85392971bd2004414a9044801f4014057800f00760f5401d800308fe018401d800f24de00740268a5b18463b7c822869321520054855808f0b523df44d180370f76212c47e80ea811f0134030803b001e296c61188952fe60c542c086531041013601d800f01ba174c0268659075228a2026c03b001e012e05783d5200900ee07b80dd1efa00ec138800f211240142b880d91f6209142f1804d108e214ca5e8fd1009602141d282c1057e5bd2042d005015e0cd400a90a3141e5c8a025c03b001e15c47d8904504e23df480280d9048a211c42980fb067240bc1918114807700ec007804b014a5be2025c271007642a47be85cf200a3b7c01b8247109623f44268903108e214c42c8851046a037404a9089001e02bc785804b07360afc7e8862918163ec41fd90a3002a42ac042876b0ee61dc404790a505b2074c048813502161b6c7d1410b8e360f2c37288450bc212fc41981832e4502463b489d0810b401404a80af00d63412025d073208a0eec802403b81ba02548448edf009609c400780af00424014ae681d9208a42ac7be829f303200dc0fa80d90bd61c6c427881507f6428c39f87371312170c35d852700763c2c162843920e61ddc852403ba08a3b7c80280f102960ed4a0e81e301fa02147e881a700320544160831e801f003c138803b1efa0b4c84480af01221e3c06c829d28823ec2048d0451efa0b4c8028edf054e07d4423885907f6428c04890a9058610dc7e8886d212d02468228f7d054e005485590051dbe07d442588fd108e216406c82d3022a023e15f8fd110da425c15f8fd1086a12e4852400f9efa000c76f9005208a0a1c01d938905a64224057810b2152173c106884710a650dc1fd83fd1f62428c85380152706023c15f82e902620cb419a81570252003c3ce8e930641023e05780031dbe41147be803b200a0a1c08590a92112173c10683fd214e00dc1fd90a305a6211c42994371f6217ac42c804b014a0f2c1648fd107360ebc3148091276a0aac047816b00466114bf98a5b0686158c1e4416b82d631fa085c10b01b9055e802920f057e04561dd907282175f5416185d305da19a42d740eb92f2569c0ab403b9efa4014822828700763c2c169908901ba03ac06c8247108e213c4298117101a50dc7d8829d1dbe012c078807301fa0d7c1dd801920e60c8c1d7902f1d02224c85040eba00a3df4822828701ba3c2c84480af00063b7c23f804b01e2005485583bb0ba2321c83983af01fa2b8c0078323093e1bbc45240d98b9e17440f740afad9a009c06b96cd004e2a2415094ad30a6045406c8f7f015e07e408a80d92d9a009c54482a1287208dcc29810b0d3a03ac165859706fe510a075d6cd004e2a24057810b1efa09c48538b5f1e1603ac16097491fa1045605796cd021600ec8028f7d151209c401390a70492212c434835b01d60b4c1528fb709ae42a206cd6cd004e2a24150933530a652b4057810b200a2d7c11781f925560d6ca1c80ad19a244dc34e8bed062258f41d8842f085a1d9c3fc87cc815f2a249558215022259f4994811522ca02bc68c904518420a9cb4b80d8842b02fc01395412cf63464103c0dd30a6194206cc9af066e04648028a891dbe3df40fa884f101a045406c8037255609c40758e0d211211fc025801500e642ac07e948f14ea40ba0fac20d0f76173c0f7d0ab03b242a20f5c22102aa5adc41f41e59e3a12bc7c441afa4ba122a0d5c21d03dd069685190ab095e3cea0ced00505ae5c8a0c7c3af059d047e00a811e827f0b542bf816f09a101f6712802106ea01f208fcecb22e2412200ac13f0a6e025441d81d9023e008439e85d50c7a1e646b596610c5a17ac1b1818f2712111421d8015086226a410181fb0b2a14ca096c12d1e55063e29b80950e7a264429b8095031e0d8c39e879903b21e2c9eb944e831f02d429b81d9012a047c010862d088904fe2ea873d28561b241d88537012a20ec0ec811f0042063c0ce8445016a0b24320813f0a21067629b8095023e0084316418f8a6e02540ec811f004218b421d41798f563c720abd09713923df209fc3730fe2352c218411f86b6009c25140fd9dbe05bc79d40ed82823caa05dc5af0dfd02ae2e9806a80e31c3c44a406b80ce01ac03880bb04b2501c6a182b3124a16ac05540bb80e201ac1d8943905360b441648799067a5132038c07100d60a741d8847f05360b441648799289a0eb4288407180ce01ac12c940700e235ac055c3b107c501c652e806b80ce16bc38f96e507620cd419681290dde49bc00c89b280cf0d6c010819c806b453c1254033995632b2003c0070e3e019a003c067034e001c6b080010fd22e0c1128635004236cc7178751105a223c444881d1166244c608803503d607a40c8818f1b4e01c42ad80bb0db209fc3bf86450aa201ac4709405020a205c01980aa81774e5405d961b257210442378d7a81771d7454691ad1026136c5038cc880e3029423a8e50806b) (ReplayFast.packedGroup 6 0xa4388448b805239fa237c029163d0c0e014830288bf00a461b4455805235da21dc02915c510c60148d6e885f00a476641c980520722216c029128d072e01481ca883f00a456a441980422952204c02114f90ff60148a1687f700a42b74277804209da1bac02106e90fe60148de287db00a46e040238052008a1f4c02113e50f56010881287a700844d043cd804227621e5c02113ad0f260148948878b00a41ea43c3805229ba1e0c0291f450ef6014943c876b00a45a443ad80525c8a1d4c0292e410e5601089bc871b00a4832437d8052437a1bdc02922650dbe014951486c700a4a8e435b805236621a9c02112ad08c60148230869700a4583434380522c3a1a0c02916850cf60148952867700a44a7407b805201ea017c021005d0ce60148b34865f00a4595432180522c5218fc02916d50c760148b2e861f00a4581430d8042170a17ec02916950bbe0148b1685ab00a45a042bb80522d4a156c02916990aae0148b64854b00a4598429b80522df214bc02916ed0a560148b44851b00a45bc428580522dd2140c029160909fe0148b1284fb00a45cd426b80522e32129c029166509460148b88849f00a45cc424980522ce211dc02915f908e60148b5c846f00a45c1423580522bfa119c02916a108be0148b0c843b00a4584421980522c0210ac029162108360148b3e840f00a45d141ff80522c920fec02915f507d60148b2283df00a45cf41e580522e820f1c029169d074e0148b1c836300a45ce41a580522e4a0d0c029161500860148020806b00d473241998dbe105a0c1cfeb1ebe0a3475c417b994232ec61c8cc510b632f20bbcb0f02822c92013c027097504de3579335054102fe02a8071804e4dba02ec0710bd60172038c071184502b694b801080ef08b40cc8557075e33fa03ac43b14361112014d6cd004f009c32880bf16be000c1388075001e01dc7f58ac32e6214bc0568029201a3d7c8088efd201e1c8434c859c815b0bdc1919011201a3c948038721015a3d7a03ac0bf16be009c328800300ea4aacb3d954102ee037419483a5064a14bc99a85f505ee04dc23c8317154505b60b682a082ef01dc1a9416d8bea09da0b5c1291f1d025604a82a082cf5efc5799792815702ac1e94165a8e624020abc21b073a0f120a5c7510d85049e99a85f5105e3c2432184d482232d8c1af8b1281b70c5413740d7802a0cc2003c00108e2001a056c5d10ae501de03b927501b6003c05f811129f60bbc34784d716da049a03bc0bf16be02b400780bf03fe044403a8a9506b601dc2cc81b101b901de03b80ad017e59ec0ff8111152a037406b869d084a108c15089a3046e50e206bd7c1087d01de05f81ff022201d403b9541152a00a4328814b295a495418e8abc815b02fc0ff811100ee2a54a5680ad02ae19440a580d7084a0c74a1c4157815a02fc3d040ad817e07fc056869d029702fc0888a95040d04c671b8e0682470abc1d2819b01323eea08cc84318b60aec07180fb26c904560f28f80821b1ecc70d410b97c60d7c67840fda6ae5272075c5ff0c06020a04bc06d012d0366091823a815f04ac60040ab946a09aa048c5eb02ce186203fce810dde068202ec7330dd614ec53387d4809b19a4bc14047a5e21f3201dd18907d1003e802800f012207f476f804d05a600ec2f48d4307d60abc06c90a3021a17142d585d50ba642ac8548f7d006e0a241068847109a214c48180eb0c3e1c6c386807f30a60fb4b5f8fb1008e017412883371bba40bc0bd8975214a34ec0d2407f8122401400781fd007617a402680d9021a03ac30f85d32152175485585ab1a860ac41f580af00fe4d5c7bc9111225a02ac6898773214a37e45e18c6c81d74014007809103fa3b7c01d85e9009a03640868f7d0512174c85191171b3e0e54bb940d9809a003c6a182b107d6024401d864d0986428406c807f07ce0cdc7be90ab200a003c04881fd1dbe00dc14485d1048e211c08b80eb208a03ec79d80fd121503ee00c8a7481d742ac35e902f02460c3206cc00f009a0fac26190a11a860abc1589005012207f476f803b0bd2614c88b83ed1f6227dc3ce801f077e09f48548321208a3df481783390ccd0246822800f0076043c02680eb10ba0ac4159868f01ce003c01d80851dbe40140488f7d01b2083442388bb0bd202bc01084b7044642ac07d8f8f1302042c094812b0fa240bc85094130942129485190a50b1206fc118410b81220134075885d0562003c07d8f8f023200ec7be85e9015e008434782b3044642ac04282711e7603f44858a65214214bc0d240fb801e00ec0268085200a00145e140eb801e614c048c00f00760134047c29f010b1244aa9404d801e00ec0579005208a012c04a804d0d5e15c4ad98a6f010a0a1486f4085a00a02bc822803b001e012c04a804d0d5e15c4ad98fb114de0ce481780630bf20f5c204889d11d60154832936f2e462be479d8085141e34140b683251e9e085cb90404da00a02bc01d800f00960254b91800f208a4014057804b053e50e476f803b0bd200840bb80fd21460064abc810f2c7a44dc5f6832313e605a2025c1fd2b0615aa01dd297001e401401d804b1bd241146a182c10229012e01d800f214e01347858d4307d6012c1389005208a3d347be83bb20e60b0485497550b39013600780af14f2013415f90731efa))) (q (ReplayFast.packedGroup 6 0x554af0872b0b5a4b1a01dc0b919320cbc2398131186a038c02e83c50cd202e464c802500762cdc041832f177a3ce403692b52ab6323c1cf9671192100ee071805d017232640128083065e13f49e988e9123620ac2fc80a9191e2ef479c955b07320e7c01d960f192104c6071805d017232640128f390421038e1e2866900b6195a05cc32f01720f1202dc0e302760cbc1e2805b193202e63fb841280b7038c09d83b100ba0f244f889ed0172016c0128131010502e607183af0171016e07183a500b504ee17c80e3075e02e41d8805d004a020c11d96ab04a5038e17f80e2826313f433d40e385ea0ec41d283af0736009417782bb068208cc1b495a11112244c0a580b681bf1f640cc40c18ea221ec25f82d925a102e661a82f90641017664f82f90419016e64882f9063900ee5138338804b0fb41e280b90006016c012805d018254ec01d40c18dd61bcc192847907c2057456c878480770fb402e870f00b61bac37980d1035a166401d84e5004a22fc4b5806500463e6400192db089a0c0c0e489db018213d4a88405d8076016c37586f301a213940128f9901721b641f690f901be27ac8a6899306ee0bcc3eb87f50552038c02e83af05324d9205cc03b00b602e439a873b09ca079c344827681bf37ac3a38af105660f3205cc02500060fb4011806509f2466201dc05b004a1f2c01d89e1017212f413b40b987da00ec9ab8025229a1f2c1788203232a07ec57683d700460bb41048ac50022000c6dc855508761584a8087e726d65692048c465002100ee3e5803b055e0e940cd8c8b01860b1a01dc0b900b6009404886f30d8e46543e587670076320c159910d01be038c5778c6d01860b2a05cc05b004a1d8413b85f501b9024601297fe80bb0c0c27d801104ca22dc87a846480b7017401287452bf202441968335000a04a42878e93191626cc157805b284e261c3fa911c81230fb40128591002201740118f9909f657e4546839b074a0ebc13284650a46062405c910d0552024496840b987da004407180e715ba1fd4a508681017101761f68023004a3e6427d87452bf22a344f5914d05da0bc417980110552031c10480e304ca0f6c3a8803307360ebc23285230cc604c40aa8ca50a0a329a019c32d01f60cd2012c3ed004a00cc002812906460174645978505910176012803306460c9c1f682b1055e03ec1df879d07c500ce01283ed00ba00cc15982af057e0cd400a853b04ee01943c18003004617a409f4033804a00cc2ea87390dd60c940688993059215dc6b44033804a000c42e83ed1a86047c10b83ed00ca1264019411f86c6003a05cc305049101761f6805d066a0ec427d839b0b6a1c1401283090a46008c08f85eb2f060b2c15480b906020bfc18f875106f20d9ca4940b987da004405c8464823f01742da800307da0cd41d884fb07361c1401286ff0022119405c82a905965f5417640b987da09940c4875100460c241bc8091910220dc463806480bb1c1401283ed0baa005437586f1064a034416882c70b5e000c0ea8303089a008a012c3ed004a0cc419585d50dd601741bb899307c2038c15f82c10006008c048811f00220c1421d402583660fb4002813b004a1754375832900ba07c44c9839107c203141548003017100960d9813b065a0afc42e83af000600141f68151004a007c092812b18da099c032984d09960bb400887cf0ce61f0c3e585e50b162aec2ba8cb9094a05ec233800e82a300140a841b38de206ca09dc70507da0ff409d40b98272007c26580b887fb04e42e997d50b5e147c00182ed0dfe0f2c15480b88277000c16582a92e0a1c1409c83ed02761bfc05c413b85960ac4b82800502760ff2232c30506410ff6377984c87db1fcc334800f22a6446c03383fd05ea0bfc15d829508ca0ab477d823505de0fb41b38a1887fb003c33487f322361acc1fe8efb00ce183c35a858122a616742188159041a0c8427c9689131610ea2cec7f305f2104e007866908d2454c88d8c9284cf0bac88682670f9e104a2cdc7b11769166600c89b3004a104a2cac67508ce5d42048c271002a1bfc165853b0121163e17389a882f318d411b41778c1205e2014c02902ed00860108c8482db00840b644638052118a088c0290221048e0108122800f00a4003407f804201fa025c0290095163601089c4820f00a40834585805237920cec0290339098e0148262822700a408942238042088a24dc02109350e9e01083a68b0700a455041038052040a2bfc02913a106ee01081ba81cb00a4072457b80522b42236c02908d9010e010804282fb00a40be401b8052006a1c1c021070515ce0148c2484cb00a413240b9805202e21c7c021071d15be01085848ad700847bf44078052101a2b3c0210c5d156e01486ac84db00a4136455780522ca22a8c0210d51150e01087b683bf00a40ef44978052125a29bc0290b3514d601486788a67008430a43f380520fca0acc02902b10f3e01483ce8a5300a4564452780422ab2291c0292769147e014864a8533008414c451980522eea28ac021131904d6014813489f700a468944ef8052273a276c0290f1113a6014878e89af00a43c044d580521e5a268c02913c903a601480e88977008479a42b780420ada25cc02918e112ce0148d04894b00846ce44a380423c8a250c02115ed12460108a00891b) (q (ReplayFast.packedGroup 6 0xb1c6a180c3018a10e40ac97290815036e26a85f90ce2015c26d86690c8a0e6c1608d43075212cc1d6815904ae231418c939e811f02a402b87370e7e26241ea86cf017a076406d80e101520f5c047867100ae02a433485f909b60ea43f580e70afa23a444d840d00c60a7a073c669075212cc2a383c081c302a430685d300ae194c1e985510ce2136c334864506c603849ab83a90966041c2388473034a14f424040e180ae1cdc39f898907aa1b3c05e81d901b70bdc16081ba8153197c15080a92bf217bc13b40a981ba0a8402b852f266a17d402f8a6b30ae0fa470780db0542017c63e8d4301f628ea024c0491785015e05480e101ce015c14f8057024e614c23f4127824e015c09d80a901c2039c0ec858b0cd204fc0ce82d722224e24219850700dd04fe00c847f266a017c0a8412780ae02a407080e703b2162c2e9866906c611fc32f83cd027e4cd402f812705820cd400c8151894204ac6f6413f80ae02a4070829f01cd015e09d80e10ba619a40af813f00ae003c1b1847326ae0ea209fc0e10cd2174c0af813b2092003c1b1846326ae13fc1d4413b81c202a407385d30cd240146e6815f04f6043cad9826d1fd5039e2e98669004a16bc00190050dfe1232070c0a901c2009480286690b221232070c0e72bce02a43a280e11371039e05482a10e8a0374c29943901ce065a054c66f027604fc150824d015219a432293b1209235542f8818d077a1f9c4ee886100a60dec038854f04ba054478482c115560cac01986ed29fd05469c4892c827f04fc09d86691ad6109c22581512d8e392410489a882a3135413c85eb0bf202a433486452092015c6aa85f1031a2044ae0854f0cea4d5c523413f827602a4334801b0cde2b0c2fc8d6b04f2109c225849b05ba08245e38e4909c2015c6aa818d1022153a09dc0a90cd2187c001813b122a0fc47fa84051d6904ee33480a903be0fc208fc68f2d7902a6337811f0152037208fc0a9038e0a84af38261188a133c32f864281c30a841308c450d920fa2054c6690ba609e43cc85eb1c9a0824007807fa9d60d8a02bc5d30bf201fc33486450152015c10a81ef0c3e109c46283bd0cee0ee411940578ba619a408f80570b5e000c37f843a80af047c070813f03b2162c30685f902a20a7c137805708c204ea0a8c11f01c204fc30681d90b160adc2fc807f09720dec09d8461040607ec1a98150827f18340ec9439053e0dec02a83e900e206a420c893d083d03860ec858b18fa04fc6a180850582038209fc11f0bf24e2409dc66906c601fc32284d50b0611b433a836f2b81047e09d81d9023e162c241413b8ba619a401289f70b5e1e7400d83db0412126a08fc70f0ba61834a8b811f017a04fc1f7411f83b2162c30683830e1e545c03f86690276047c0a8c58b0cd2116c2308433086e10840eb84ad07f611bc1e0800709dd04ee038847e80431a3401040a980fe0dac33483430e36187c0ec82790bd62e3c3cc84270ba619141de95c9053e270c99c95170cee01c47d480b680ff02a403f827d02764124281822e827701fc13e836b045d02a603f827d02ba02a409d81510cd20ea4af3857a82bb0544334824f00fe09f42ff904c82a301fc13c8669027600542e98d6b089617ac0a88669049e0ea49ab899306c60b0c0ed415180fe109c33485d3027602a413e83a9077215ea09dc4db015219a4127807f04fa17fc3f08645003619bc09d8d6b04f2109c22582dd0bd6126c15682090cee0d643528239120e1bf448d857b0e5d04ee334824f00fe09f42ff900c815301fc334861f015101fe334807f02760094337827b2fce2b0a09dc669027604c409d807f137201fc09d85f903b218342c582b7036219a412787db055a19dc32283a900361a942308905121e031c8b5889105c24b9415481f502970314305413b80fe04ec05e814b0e8a0a8436585f507d1052e05e870f2a2e174c3069415027f44b432f963e827704ec03f823928720a840ec860d0b160adc0d88669049e1f6c2fc82ad0cee19141d486a5121e2244117835f09ad04ee03f8d430c6e04ec0b687448277350c15882c103b20214070c29f0173096c019407f80fe009405c80e1002a04ec0878d43010a3d341608bf9037504ee03f80b90cd204c69c4811e81c301fc01280e101c70a8453580dc81c301fc01280b92bce08e4117866906be03841b180dd1b6221744da83e7058213b2070c07f004a02e4af38239045e0d7c54684db01c21c3463d823703625a240fa960908aa0ebc81a40e184d60fac9c48ef1052d01fe11b80e3002a197c03f978b0f2203941ea97930daa0cc203fc5090e7e005433486710cde197c00d89f70bd20d4426183e707aa5e4c70e8019087210cc03f9111037e0744070845911865172071c6690036038cbbd80dd07ca03943289433046e29acbc940e3aef6037409b8002817319a41d440a98ada0922033c16901f5016e4908ae50619012e012861e807700ec17c80250152016c1e2804b002a1e443cc866900c222549378e7b2fed012e1e2806701c604c405c842f00b6012c33e4131896a0f1205cc3c5004a020c21882690171038e17a803a8173140c824403b8152009405c82330076016c1e283690cd2019c15d80e30bd6413c2858dfc81c712d403040b985fe00ea054d29707890176ab888e9123621d428087e306ca) (ReplayFast.packedGroup 6 0x34c017409180c2118a00dc0610035023e0b78fea810f094406680cf016e21746c0406b80d6018418082ff03fd01ae030809080170054039806b00163d7a035c073000a012c0358445087e165c16580a1053e0b44165949d05ce03d2035c01500e6012c13880ab057e01ac043800514be0a7c0b582f6810f081422b800f010e363434f838080d7018403980151f0e012c138800501560c8c15f829f05ee0814122884b10d2115c03584350a72073426d97951802072c0078125223a154c04680e90afe184c057408d80c209c416993370f4e0f3c04780b901b21a7c04640d980c2301c63788b91a7102e62338469060d023e030808f092d02ae05581cf000a005474e40ab8156012e030804a81570314030801500e61e9405c84b3015603647aa829100861c0c1ea855a817301cc05c829e811f0184047846903c9036603087a50156155c25840b9802a05a405c40af82fe04ac1c740879dca0fdc847407380c2005402c807308ae08142e885d301461cfc39b8989004a183418686bb053e09c40028007042e1c6c3228efb010e091474e849f0dde0f441d9884b058a003c3e583d3080e21a449182d30f8e14e40468edd060d023623a8467011901cebc5805980c2174c00397e7021e028c26189388017404400581130016111425c8c00806f00dc0948c00806f016419682bf201e173c01b90110006402c7e082710ee605947324059802a009cbbd40378016404201ac00b20220054bbd400ba01e002c80587731d7200dc2e680351f82111415f8ff722fa2134481852d015e401a005d00f1d72052477e9207109a240c4278815101a211c08b85390b9a04e480280f322f6100c9e6914b201a002cbc58059200e1af4168832303063fac7f180730cce03640ba83651c9e1b8a0a4c037201e173421a90052006189c1258ebd108e212c3fe88fd11823fdc15f84cd1f8104b600a8334824317a43cc822281ef032c082406181ee000c09087f3185e0484096860f01ee1f2c34281ed00c104b6228812182425e3407b806102be05742b184d8824303dc01d92970d06144407b9317007503d60e881cb1419029e8248171012902360e983a3050a1d3c10d92cb1aca023415280251ca502360e983a304360a143ef81b90e9e4ddc498888511de0234965818b24fe00e405280f7051a0bec14a80a7101e21644368e230e0a0aaa076c59b2cb102567658009005600a604a8029001e03b43c885090a22525425a84b9071a0d8c309860d0a6a01540918c012c7e149a076c0ed001e001c82784b500021a7c7f540eda0924144255822b1ba25e548254095800e413c7b680151fd61e5400190491f4a025400788f90d3e3f1c11f957c805300a43ca8003012a005482480ed1fd500a6003904f1fd61e540018273005203d434f800e81eb3c0c7b681492a8a212c47e82cb209e03d489f862302c6410a076c007209e003c6ea869f1ae2093a015cecb0012003c25a8f6d1fd6000c138829d1f4a00ac0ec8015209e23e47e380ed26ae07145188c65208503b600a9049047e1612015d05100063fac25a8029078200ac77d8127026a03b41d6402b9a9215fa014cf6d00560a747d2827105a60214a20904080133b2c7f5904d1eda0a2c014904f0d36003c94b801105420484821800907ea111cc299040824341347b6828b0052413c34d929700220a843dc80dd047a02fc2979853026e0dec79584b72a86212c47e8869108e22ec79590470242413c7b6828b084645142d18489025a10d4a4e8dd505a63eda004c627051600248a24029800e19a48268f6d0516003c35080110542037411e80bf266a14bc79584c90a6a00046ea80290abe04b2056c2a70f8a02b20cdc60d0e161d1a0ccc4f90855065637887ed2b0d05f61d8817b8e3e1bc40ca405b874a016a091c5a90245007600e83be8133007c04c416d804a0fe20afc66914b5057633497f2828f0e8c0a3415189ea05f20a5c21f059904fe1b5852482771c34639413182de2aa2036c06d0689049e0208572824716e42b740e78032048a071c1f70a61036e24c978e8177023c0f284691b35023e23a8467053501e615a937280af0a7c15080e503b20cd2003c0070a22015a003c669000e00943378003200a1234024c66901761f12003c0570cd2023c00d865f0cde0124150856b054e039480280790866001c07197be80f34444549980708b6270ca1c40498cd2023c32f83d50d760764306866f00361c6c02b80db058a01e4024829f01ca0cc4b1f80e1af2602a60549010809319a4047801b00ae036c160885d058a19bc32f85710092038412f8c6d084a1632070cf092f15036e0ec865f07aa1c0c39f8335065a0064072831506361b3c14f811f09220c5c02f8eef08b902a6a088f5e811f015c284808f0cd204c406d805701521cdc39f898907aa19c433481d909b60ea425986690c8a1c0c08388d7029604d206dc05701521cdc39f898907aa07642e982c101b6270c19a870301ca0c5c14f40db8e7e07642e986110375023e05480570e6e1cfc4c483d50ce2136c04780db021e130ca9180e10d1e0214c29829e81c319a432283a9096617b409a8d3511ae041a06dc0a9011e1f2c339805706a21cdc39f898907aa076408784c30402036c07082c301ce02145fc40e78cd25f1c2f6845901ce10f40df833481cf08c4be6821281c3)))) (q (q (ReplayFast.packedGroup 6 0x45c10e40938112068406381fd0a7e1514117807504fd02260448091011206a4a838467050102260d480e304fe1f6c06882350cee144c06381fd06760cf4088822f0a46073c1d192e5250a022444788870c92191c459916b10f6541c14080d525f24bf4154809317a24cec187874d0ad21b04269411181a2038c13f80c703fa073c32740e3818e07f403a84d1045e001c3ac81a901a208d433b8195042a073c30040d181a209fc03a822f000e1d6406381fd0ab2065410a84fd07622e541a58511061e15241ce908681a306a4088822f2a0e0a0433a814b018e07f4071814d074648bc2fc8603047603fc068414d822208bca838281018e07f40d482150b2a243c44892e481c706a4088822f2a0e0a0433a814b0fb6038c10a814d043a053c0a9c6fb0ea2146c27388b111a613aa0a6c215018e07f41a584f70046247c7a6821881c7044411795070aa61fd401280d10a0a164c24781f903f626a453f85a70c26614c15140d1822208bc3fa81a92a0e0a0433a855302961f6c169821d07d60f640a680d10bf2579c10c870701c6139c3a8814f972a0c3a071c15b0e0e0f6446988b32536130422784db08f61044071859281a306a4088822f2a0e0a0433a814b0fb60344351414d835219d428980c703fa243448288b310f6113c208841d249e4b4418740d1818e07f4068854d06950346088822f2a0e0a041ec87f50aa64334306861307a60d2c1ec81a90cea1f6c26f90cb002a1de486780d10ed6592410c929b0e0e1b120a5c1a908ce494c14041118af20244063845f03fa2e54340830e818f1c7c13f83af018a0d2c063813f0abe4c8408881a10f5e15047fd9039022f073c08b8022827f001c634411182220c3c063821d018a3bec10a86df027e083c0d0413f8a8206bc49441179e9a0ef2088c3ab023239dc0e780c7045e151c0489236818f06a43ed839f061e0444003822f09aa151c06380c5027e045c0f38281083623948b5818f05520abc97c8234827f210c0e74117818a0444117854709aa001c1cf830f0352232490681a1046a19dc048836f0c4a1a9c30094c30f26239410a860322d608ec1d3818f04320aa419f82de818f03140fd80c709aa08bc1cf830f073606a43ed939d153a064c0a78235039e124433b81e70836485c8af88e50ede45ac25f82e3049a0cfc5b9821882230e7c08840f583521f6c07a81fd13f20644088ce77061d03d61d1818b13f103ce1cd817a81d3181403f40758ce205f493581fb0bb6157407487f11a920ec437686f50f464c1c28a80750bf61432074c67107620dca057c00f1bd2403435080ae81cf037400a8ab0815b4174056403d8ee600f437385a31aa1036680487232021034e2b581d680e7039403981e4819b4f6c8f3830916c1029e02b871f200a06c4239847501d1015e38f80571df6029c10383970199029e069871f1df6084c02b80a704420dac1e3888b12360364281808f0abe597c03186d9027e094409c97be81b3034c24980a681a7039c38f8efb0426015c053822106d60f1c443887b111620ac447822d02e2140c914886310ee052c9bc80f301b204e42af9507014a054c38c81dd14da03d41cd80d32d720d5a073c71f1df6084c05380570172039c1aa817081cf02e4110836b078e140c5c540a780ae1c7c08b839704fd015e053871f03da07fc07383af029a044412c870f00ae14ca088c1e306be044418280d8829b1c7c7388019029a254434780b92089078e08b830504fd039e38f80a703da07fc73881e3003205344a887cf01ce0ebc51683e30b5607cc013823683c7005429b40a78e3e07b40ff81e31bea029a0f1c22d003205344a887c32439029e11e871f03c608fc18280a704fd08fe38f81e3022e029e1b580a6847b0ebc79983bb1e55083e1d7932083cb0a9c047802503ca10b46dc41e5811e0c14056408faef6023c6e641b182e211c40d840eb9d961004824408f811e0054005900501d65efc0008475069503aebc580eb00b200547c3800b1ebe161c2c481831e4a40445198847109a22ec4818c3d200e130c107408f8016023c75c40eba00a5dec6e6978b1ebe002c00a8eb9011e060c792901112160794803852f053d023e0478f2480ff03ac008406180c201fa03cc06100f108e603083fe81470184051410780c2041a000c061000100460308010846f01844ee410380c2040a115c0610afd088e030826482f301840bc421380c209d2108c0610ab50836030826c80df0184037420180c20f3a09ac061026907fe03084fa830301840c041f580c226420f9c0611ad507c603096c683df01842f841ed80c212ca0f3c0610a410796030848c83c70184245406580c201920c6c0610319077e0308a5283b701840f9416d80c205b2011c0610045075e030954883ab01841e141d380c20f020e8c0610769073e03083ac839b01841d441c780c25a320e2c0612db506fe030837c837701841b141b980c20d6a0d9c0610c3506b603087f8835301841a141a580c22f7a0cec0611a2905d60308d2482e301840f2416b80c2078a0b2c06119ed058e0308d1e82bf0184629415d80c233b20a4c061148904960308a40822f018461840f580c2374a079c0611b9103a60308dd881b301846ac40d380c235d2067c0611a4d03360308dda8177018468d40b980c202ea057c699201d02ae030861e8143) (q (ReplayFast.packedGroup 6 0x22411082ef0746013c02b87e9016e050450c835f05aa1fec01c875103125994b11818706121b641d98330814f13e4c1e409782fa025c02b82bb03da348c112924708ea222c4478be31056207477d807318ad025e02b87e9009e0e6c0bd82bb03da348c5f18efb18ae0e7401c87fb19e2029cc1e405780ae033c03a816300d70ec4035405780ae025c0af81a502d6089405b80b102ea0dac36f8e7700721d441cf84870a8201dc05d40b180ae025c77d815e80af058c3b4806d00ae013c05887fb02b902c60d287df02d605541af8bf0812f069404b815d06be5684445882b02d64adc053c4f9016d025e04b83a3034e06943ef816b044a013c05b854d2d5605040ba87fb076600e43a881892cc6105c184830a812f05ac04b815f014e01d406792e5111e20dc445882b0746089403a80cf02d6069405b8141118e07a40cc40a782d6025c0af8163016e069427a91ed07360e8c03580ce812f013c38f80970a72157c05b816300ba01b40d284f51cb60d7c1d3815c812f1c7c06787df014e058c03683ab034a1cb409c8096814f1c7c06780c5044a39dc77d85df007206940ba84db073e20b41b5888b123602dc0768645088251140c7407fa00a11d4802803908ce0a54a8382fd00fe0bbc2af80c50bbe002c709407f8ea22adc6c9819e80db1fac01c806d03da01fc0538c5680ff033c0ab888f11da12545f1406d8072045c036816b024a052403f406d807202c4c31806d09fe2e9a058c22900720bbc238868080db11dc1cf83052e4d017602e806c815b541c5ea407f868e057a01ccbd30682059401c849319f100e60be8cfb020e2f4c1a0816500fe33d401c9863189100e603f816519ea0d045128a21007102660b7813d0286041408080f701c500e60d387e708ee025c3c6835d007203240658801027a02da03fc0750fea33ec03f91b9189101fe083816506824b94445888f1056207423a8bd300e7044405b406d80ae34a2035c17b008501a62a480b68087010c5f0871f18aa01a42a782e519f247c405b4069808606fc0358069081d010e38f804300da2e9c021806b00d201b40d281cf2e4e13141ce948105ca2f4a036c50106d6131438f815f02a202da035c473008501760218057019e07b423b8a0917c5010e1198057057613f438f82ef02d61f842bc8007009e2db4052805d0682010c16a86fd06c202dc2ff810880bb0e740c4812f016d015e02b823301120dac28095f3022e0bba02bc06900ba05d402b804f098a340c2a7839f19f2019618891c52566058414c405d80ca01740d2836b00d90176032805d016d0196032857903e2073c239836b1b06556c1db88e907360e7c0ce882b10ea246c08381eb2c1e0572032c06b11d2246c2ff806480d713f4c16406589fa015c3ee87690af208ac02780070e4e1be437e853303a9015e02b8c5502be11dc1828a09174d017623b82270fba13cc36f887d0a8e103c681810d3062239438e876f0d2a12fa02bc05708e6193a02bc22708e6013c0df854b0af2001c1d08107074a0b4402181d500ba073a027c03b01e90106824800b1e5500de69682c8806b2ee461980b117f900be169944480374b944478885106e0e8c2a6874f041616942548348801701ac00d800b054d009615e92f12daa194c3cc401b803600bc0038037006a0094001842d015900de025801a805f006c02580032a76006c01d8003009601d401a8025003a0f2c42183af039200ba01ac2ff060a0042013c2f700be17d405e858f04dd006e00d80271ebe006c3e282a7006e006cbbb807f0082001c01a40418a0a019201bc01b004e01cc00d80351ecd006e0728099001601c402784b9008202fc1f9805700360054802844509465bf40e1803729fa040c7b240e58226002a04cc0e50015015e005801500e21bbc02b81bd026501ae09380e518d101963fa806523721bba032c3eb017e4cd4a0a82a10076023a017d079051e01fa00ec06500d605b40ff96ab0045005e191839b074a0afc16280c3016a005c189802f003a026404384e32f7e097c01d4087814a01d40e99011201e3c94805877304a2305c043816f042649b204cc313005e007455f81d31fd5005e15f8323284e102c3a98feb03a6019400b80990719005e0e9806501320a7c1538017005d045e2bc813e8223050406a410989e647541ee40f58006023a079c00301d3009404740e38192200206ac21f03c20662068cd030001033638d80e8818f042485d4093928a25ba048c42103750226068809100ea09fc0d480c70a46024c04481a103fa062c1a583a301ea47f432288dd11aa20e44488883124e06d4972939b014a073c36c8d53019a0c3a068c0910696034404481a108f611f449c821c8123024406a81cf045e001c06880c70a46024c0fe817d270609fc1d0830e81ab08bc0688093018e07f4048864f246e03cc13f40d1842a02240d080c703fa034413f8075000e08bc1a583dd09e623a447288d110f60ec406a80e3061e087412a82e50431038e03a822f018e07f41d883dd11e22244472887b000e02240d081a901aa0c3cb0785dd0432293c11a40d5873a49ec15482c881a308540d487e9018e148c04481a103fa0e8c068814725ca27fc0e7802304323a847a69337050208741578675061e119c0a940d1818e07f41d1808903421d3c10a852301261b7c719820b090e) (ReplayFast.packedGroup 6 0x36016800d00120122006c00d005a001c0048003054e0a7c05185eb0f520fa2016c00900223e1c004800d02ee0e6c123884d10f200b47c3800902ee091c42788250096013c044951101e203e476780ef1e263bdc78184af007a04c40a2811b023a14aa025cf87001205dc02b8246805b0024001829f005a3fac79280d920224024485836d1dfe401c19b8452809309c43e285d3009100360048011001a00240bb8243109e205402c804a80c30024153800280b300240f2800f00b20b6c1fb8f37011205bc820405d8012023a025c00902ee3a3c75c800f1b7e0b04758400d80120034008c2710f8a012c0c1400d80223e1c680805d109621a4004800f087e023c16d83f700960a7c006869f06fe0b2c0178306801b3e1c8278f45212605bc006852f1361004600482a7015e004202ec00902ee015e0048eb91dd23a3c4258869109e2054007843f22ee36fc16d8eb1060e0dfc017404fa2e65daa004c04f001201c400585df0ddd013e0048071000e31a43774029a8ba579cbfc4023809e0cc2004c02900ea008c543805700120cd419586cb1bbe13a41684009801e0e9454380230052015c03180030ca213a4004865f058219bc06e933513863c22004c2cb087e5114af382110011015e07f8003026e0372027d5f90fea07044c34029804613a40144047839a06fc0f68135020e13f42a581aa80730b2c4df85d906621b443678ad9069e011a014c0072e0a2db40038445087e003c048856480472a1c0018029066a008c14e84b903e600e4322800700ea112c5c782c5058216d44d58d8f09ba0bb419b884710a61ca40df81cf03da04d408387d91cf2074a01cc00f150e000c0148f87048a211c429802303e61e641bd84b9066a0e6c14e85f900c616d44d58d8f0762148c19b95b30d5e00e40dd80b90372022c3ec80a5007e2964021839500361be439481cf026a074408380c1128206243a8883301be06d429c808680734d5c6a38262805300e401485d500462a1c001829d001e013cad986af00f2048c726820900c1013e00780390052008c0f74039804601d40fa4023950e000c30680230fea00e4399801504ee076400786230c7201f4aa9827b093a361a01cca870006008c10b813706621fd4309800f0072159c6f08123040100e654380030662008c10b84991df6148c007813706120cd43fa807506f612e4306871b053a136c39b803905820e941f482c50d761b4c367863f09ba212c4348041009e4d5c0e78159026a07b46cb8106809f01d420482eb0406105429c855308660232020c167015100e601187f5150e000c1bd84b90c26183414e8041007227840458043807e296446d4039866a0e941988181007e077c01c89aa80832a1c0018f87048a213448183310046085c24c813706f612e438d829d26ae048c1ea86bb062a0c643038d47059605fc21a840b02b21b948084023950e000c1bd84b9053a001c0208335001e06ec9ab8c69074a08c40118025059600fc1c6849100aa5d8c45a40238376001c2c58023084602446a380a10945010654380030972183439980150e7209dc31c800f0047001c0dd843f14e20dd406184a0803b4534001c00301d201040418023009e000c05580cd008600740474043875e04640e49078803b010400e40238106008c249801080831c7c0118011008205f4041850100860c84c1688f1112249e2021c04102fa010c011817d0106140400884c504a60a4c8f8803b0bba088a021c02306d6020a020c075004630fc0be8cc902822b7c03a817d2ee60102011c0030046023a01cc1c7130d006e00d808900ae073c1cb401b8036015c01c804300ea0aec2498d288087006c03440398036010c02b805d00ae01ac1828221016e02b405b805700d600e4249801b18aa01dc68e403980ae01ac182801b0fd201b462a8039014e33ba01cc01b00ae0c1402780731a2e01fc032803880ff131c242407380ae0c14b07913700720c241cf8e39105901b602b849300d7088400d823306d602dcb5586df05de01dc17e874f0a82121c1cf8e77068101a602b804300bb017424982ac80bb3484021c04300b9006e00d8117003615e4003806b191201b40348c570a8e02da034c01b00d201b600d8579000e01ac027806d00e60bf40d183a515ca0b4498f83d50a3101ce00d822900ae11c4c3088f1112201ac027893b0ff601cc623835f174d01ce035804f0ff6015c00d8579000e3224c31810a80db006c114805708e261844738913106a239446a806b0af2001c0278c890ff602dc03982bb05de01b41c2938c80e7006c05b84f100ae1fa41828073188e60f45d3407380ae0c1400d80b711d6206c474882b08e2618c0888be280db0aec71a82ee80d7006c035806c8037015c05884750036015c0588305012e1fa40278073147a28e45ee807f007202dc05387fb19d501fe0d38057060a20b405b888f103a222c4158305044a13e406a8099050501ce77d801b803631445ee80b100ae025c28e888f103a222c4158475060a01ca00dc0bb0036015c0588305012e1fa402784db016e02f4c1e8c470ff601fa05ec05701620c141128097015b14740a08187111607a441581988037015c0588305044a025c05b8ba700360e8c4b280ad17b502ee02780bb01031fd40cd808100b607dcbf540bb80ae02c4182807f012d02c604b82ad1df6))) (q (ReplayFast.packedGroup 6 0x36019800105a237a423c818d0095001e0038063013600cc0008095011e017403a8752800f13a401a833500c600cc000800d000e0b0401580110e420174053400d866a0ec4150805300020dec00681ad0b0e1112006c2cb054200cc00083330bb20cd41d2833100721b3c02c400181e6012c00a801d0076008c01080a10032000414f800d08fd008e00e80150076184c30680190f520c3401280230076183430987a9061a00941bd8081004e0e3403440258fea1c3c42b803727c1006600a8019041a003a011c29f0e9211fa00cc00700520b4200ac01d002a0064000829f013a013c006c371021d00063fa801d0c26183438d84b9053a01cc1ea82770ace1aec02d82170016003400d8001083e18fc182804080330ebc1188023053e027400c8f09009d006614f83af057e012401280191419009601e829f0c1a011403e852680470a7403581bb001d005600e8023002a0a7c0128749009d009600a8025021e013a012c479042d0056309860d09720dec14e8025004e01c41c6802f03b20fa410b80150f5100be165949f008634b419840278972014402a8a7f00ee005638d800b002a26ac00686bb00ce10a40544025874a183438783e100520c9418a93e107d200941654023875e0e940be839b0462008c14f8027014a0afc0148f09010e5e2c23f818500c201fc04684db12d1009e0038027059500a605a80c308d5008e00383a5003a0dec14e8023041a022415f8027805e10fa011c007074a11ac01f859700d90076011801d054e12e41bd805309d213b4038852905a21bcc375832b0052001c555838b0fea219a011c39b003a1c6c1d282a706f6014c274807100f618fc01180071c0a0b2c06980270092027c05080970d7610643a280e100f2136c0bc80d1083d009e0038e05054e0ebc1d2817d00da16e403789b90e8a0c94013406f800e0b2c01784db0066110c030807f0132023429c81aa80470a9c00e805300e212e407f8023026e0012016c02d013601ba001c5910005016604f831301150076150801c80870b4c02c401b8086006a053c387003500961698024808f0b4c0234005800a039a049c2d301250286241801a813f163c00d409d8892006a010c0210035026e0028114810b021400d409985a6041a04bc19700350246169809c811f001428b408d85a604d2045c2d3143902260028f52810f0b4c61040839a86006a03fc2d303d901f64f1801a80f30014bc74077800a2ac203ad5e7003501ce4f0801a80db0b4c6a3406ba6ae006a034c2d328b9019e16981d280cb0b4c0e7406185a6073202ec2d3037d016eb24801a80af0014ac2404f800a0812026c2ed0035012e0028f6c80930b9c00d403d8566006a01ac0051f0900ce0028f5e806300147b1401f800a3d6a009c0051ed100460028f88801b001406d8330801300144cd8331061200d2002c00500ba0044001400580260024153829f0bd60034002832d059234bc285400580120a7c0068005057e0bdc01982a68027007c024804a800b002414f804d00be007c024947900263b2c006803d30a64cd4198804f226e001408f8ec71dc63bac35f8723282200c409584a0809f004c0048eb8809b007c019c0330093003400580d680270124009801f0097015c00387a900120a7c2f583e880930034009801f03b2002c1984033801211fa009c01300660024006832d053e007c2f582390592263c696854280270034004803300260afc14f82f708fd004e01983af0026002414f80190596012412c825b05d20b9c4a887d104623d84007813b042203aa024c01300660b2c1548009053e0e940069445088601245aa9788809314e41d883a5075e04e40f68135020e086c72740338016004e004800d06620a7c00980330012031c01e81b6806700341988009053e004c01980490112007c2f58239007a09dcbc48623060a16f2024d1732ed100f60069335226e0024380823880672b1c009c009001a129c198400d801a004c01e827100121f1401d80110dfe17ac0268169059200cc29d923080670024019805f2f1100f6001806100260034004829f04ba00f436585d503b237cc186403d80c2003419a8129001a00ec0098009053e096c00c806712a2008402b403b801604b200fc009054d004e009801f0012000c3e288af009a31a200fc013003e002c00482a718d2001c6fa8056803f0024153800d066a07642ea829f0bd6004c1ef801f0096027c164401f869e0d341ca84bb01660ae2009c00d0012004c01d803d00060cd437f800b2b065e22009c009009e0a9c14f85eb0d96175418681d9001a012413783930026007c7aa8240809300240278327053e1b2c024404f801a0cd400482a7053e17ac02786ef04dd016604f805b0c0d013e006833500120a7c15383150b42097c027806700af0024051404f80160024153800d235a162c1ea93e1000e026c07d404b84de016c00f97f880930984188800d00120fa45e18049016a5bd4167400d86460c94006403d8012000c3e288af0baa06ca016c04f1d963b8c0b98e9880230024016400d8012004400183b1075e0e940068a59007a02941848009001e023c0258057266e07b409a810727b6220441b854d026a148c6a64057a84e3c24655404b8012023c00680b51786012478481d327120802024c34f072900f6004829f000500b614482871d95) (q (ReplayFast.packedGroup 3 0x71409080048013001c006809b066a16d41d283b1001200cc033808500ed0036006800714b200cc007829f009e14bc041807900cd003e19a83b1074a16d4198800103b60044023800f002d004625c801a801f000402380670aa64d7403c400d800e000419a83a5001e028c022829f059617ac00681cb0889003e19a83b1074a16d4000879903b6003c01980110c8a2e3c160804d00ba026403f808d0fb2019473c806680230b2c1bd80fd18d606ea004c001005a007c00980310e460022006c3310002001c3cc81f300fa024c1a68090800f0a9c00382a1000a04dc00884e90019004600083890bae2a0ca7f82c105ed) (ReplayFast.packedGroup 1 0x1400080ab000500160028007001601da003c00700be0014005807100ad001e00280bf053d001600080070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39337 : (runProg 6 (evenMask 217) (s39337,get4 s39337 0) p39337).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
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
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h32 h34 h36 h76 h82 h86 h88 h90 h92 h98 h100 h102 h104 h106
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s39337 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3321,(R (R (R Z7522 u34 34) u88 88) u98 98),(R u1 Z3 1)⟩,⟨(R u79 Z747 79),Z4230,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1836 36),(R Z5030 u76 76),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2665,Z6155,Z2665,Z2665⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3595,(R Z7714 u104 104),(R (R Z192 u76 76) u100 100)⟩,⟨Z978,Z4494,Z978,Z978⟩,⟨Z2089,Z5183,Z2089,Z2089⟩,⟨(R u127 Z2837 127),Z6670,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z376,Z3817,Z376,Z376⟩,⟨(R u32 Z1200 32),(R Z4738 u76 76),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2261,Z5485,Z2261,Z2261⟩,⟨(R u63 Z3031 63),(R Z6971 u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z590,Z4040,Z590,Z590⟩,⟨Z1479,(R Z4884 u106 106),Z1479,Z1479⟩,⟨Z2477,(R Z5822 u106 106),Z2477,Z2477⟩,⟨Z3201,(R (R (R Z7252 u34 34) u82 82) u98 98),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3412,(R Z7558 u88 88),(R u65 Z26 65)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4321,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u102 Z1899 102),(R Z5047 u76 76),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2699 u100 100),(R Z6395 u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3661,(R (R (R Z7748 u34 34) u98 98) u104 104),(R u65 Z239 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z4636,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2139,Z5239,Z2139,Z2139⟩,⟨Z2878,(R (R Z6752 u82 82) u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z415 1),Z3864,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1287,Z4763,Z1287,Z1287⟩,⟨Z2326,Z5504,Z2326,Z2326⟩,⟨Z3086,(R (R Z7058 u34 34) u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z659 79),(R Z4090 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1510,Z4902,Z1510,Z1510⟩,⟨(R u49 Z2515 49),(R Z5839 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3226,(R Z7315 u88 88),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3464,(R (R (R Z7643 u34 34) u92 92) u98 98),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4357,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5070,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u113 Z2745 113),Z6523,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3703,(R (R Z7766 u34 34) u98 98),(R u86 Z290 86)⟩,⟨(R u86 Z1111 86),(R Z4668 u106 106),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2215,Z5289,Z2215,Z2215⟩,⟨(R u49 Z2927 49),(R Z6801 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z472,Z3886,Z472,Z472⟩,⟨Z1355,Z4800,Z1355,Z1355⟩,⟨Z2354,(R Z5635 u106 106),Z2354,Z2354⟩,⟨(R Z3119 u92 92),(R (R Z7133 u34 34) u98 98),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z707,Z4124,Z707,Z707⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z4925 u76 76),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u113 Z2538 113),Z5856,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3249 127),(R (R (R Z7401 u34 34) u88 88) u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z139,Z3536,(R Z7674 u92 92),Z139⟩,⟨Z952,Z4448,Z952,Z952⟩,⟨(R Z2028 u104 104),Z5126,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u102 Z2791 102),(R (R Z6556 u34 34) u98 98),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3749,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1153 u31 31),Z4702,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2245,Z5310,Z2245,Z2245⟩,⟨Z2979,(R (R Z6842 u34 34) u98 98),Z2979,Z2979⟩⟩,⟨⟨(R u79 Z555 79),Z3992,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 Z1401 32),Z4836,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2390,(R Z5689 u106 106),Z2390,Z2390⟩,⟨(R u127 Z3164 127),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4176,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1774 36),(R Z4964 u76 76),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2608 49),(R (R Z5915 u34 34) u98 98),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u63 Z3269 63),(R Z7490 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3327,(R (R (R Z7526 u34 34) u88 88) u98 98),(R u1 Z7 1)⟩,⟨(R u79 Z751 79),Z4238,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 (R Z1841 u34 34) 36),(R Z5034 u76 76),(R u36 (R Z1841 u34 34) 36),(R u36 (R Z1841 u34 34) 36)⟩,⟨Z2678,(R (R Z6254 u34 34) u98 98),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z199 1),Z3615,(R (R (R Z7734 u34 34) u98 98) u104 104),(R u1 Z199 1)⟩,⟨Z982,Z4502,Z982,Z982⟩,⟨Z2107,Z5187,Z2107,Z2107⟩,⟨(R u127 Z2847 127),Z6703,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z380,Z3829,Z380,Z380⟩,⟨Z1235,(R Z4745 u76 76),Z1235,Z1235⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z5489 u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨(R u127 Z3045 127),(R (R Z6992 u34 34) u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4048,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1490,(R Z4888 u106 106),Z1490,Z1490⟩,⟨Z2493,Z5826,Z2493,Z2493⟩,⟨Z3209,(R (R (R Z7256 u34 34) u82 82) u98 98),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3433,(R Z7566 u88 88),(R u65 Z30 65)⟩,⟨(R u32 (R u15 Z768 15) 32),Z4338,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u102 Z1906 102),(R Z5051 u76 76),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2707 49),Z6439,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3668,(R (R (R Z7752 u34 34) u98 98) u104 104),(R (R Z271 u22 22) u38 38)⟩,⟨Z1023,Z4646,Z1023,Z1023⟩,⟨Z2146,Z5244,Z2146,Z2146⟩,⟨Z2884,(R Z6761 u82 82),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z440 65),Z3874,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1333 90),Z4767,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2330,Z5508,Z2330,Z2330⟩,⟨Z3093,(R Z7107 u92 92),Z3093,Z3093⟩⟩,⟨⟨Z688,(R Z4098 u76 76),Z688,Z688⟩,⟨(R u90 Z1533 90),(R Z4908 u76 76),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2526 113),(R Z5844 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3232 63),(R Z7340 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3489,(R (R (R Z7647 u34 34) u92 92) u98 98),(R u1 Z91 1)⟩,⟨(R Z888 u26 26),Z4361,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1978,Z5090,Z1978,Z1978⟩,⟨Z2764,(R (R Z6539 u34 34) u98 98),Z2764,Z2764⟩⟩,⟨⟨(R u15 Z302 15),Z3713,(R Z7781 u104 104),(R u15 Z302 15)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z4680,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2223,(R Z5294 u106 106),Z2223,Z2223⟩,⟨(R u113 Z2946 113),(R Z6818 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3955,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1364 u31 31),Z4807,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2361,Z5640,Z2361,Z2361⟩,⟨(R Z3123 u92 92),(R Z7153 u104 104),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z711,Z4140,Z711,Z711⟩,⟨Z1659,(R Z4933 u76 76),Z1659,Z1659⟩,⟨(R u49 Z2543 49),Z5861,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3253 127),(R (R Z7427 u92 92) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3547,(R Z7683 u92 92),(R u36 Z156 36)⟩,⟨Z965,Z4456,Z965,Z965⟩,⟨(R u36 Z2037 36),Z5166,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u102 (R u86 Z2795 86) 102),(R (R Z6563 u34 34) u98 98),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨Z349,Z3760,Z349,Z349⟩,⟨Z1168,Z4710,Z1168,Z1168⟩,⟨Z2249,(R Z5436 u106 106),Z2249,Z2249⟩,⟨Z2992,(R (R Z6846 u34 34) u98 98),Z2992,Z2992⟩⟩,⟨⟨Z569,Z4004,Z569,Z569⟩,⟨(R u32 Z1412 32),Z4845,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5694,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3177,(R (R Z7214 u82 82) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z731 15),Z4186,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1812 u100 100),(R (R Z4984 u76 76) u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2623 113),(R (R Z5990 u34 34) u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z7501 u88 88) u92 92),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3375,(R (R (R Z7530 u34 34) u88 88) u98 98),(R u1 Z18 1)⟩,⟨(R u79 Z755 79),Z4245,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1871,(R (R Z5038 u76 76) u106 106),Z1871,Z1871⟩,⟨Z2686,Z6331,Z2686,Z2686⟩⟩,⟨⟨(R u1 Z211 1),Z3619,(R (R Z7738 u34 34) u98 98),(R u1 Z211 1)⟩,⟨Z986,Z4512,Z986,Z986⟩,⟨Z2122,Z5210,Z2122,Z2122⟩,⟨Z2855,Z6726,Z2855,Z2855⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3842,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1262 90),(R Z4749 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),(R Z5493 u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨(R u127 Z3056 127),(R (R Z6998 u34 34) u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4056 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1494,Z4894,Z1494,Z1494⟩,⟨(R Z2502 u104 104),Z5831,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3215,(R Z7286 u82 82),Z3215,Z3215⟩⟩⟩,⟨⟨⟨Z35,Z3439,(R (R Z7592 u34 34) u98 98),Z35⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4344 u106 106),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1923,(R Z5055 u76 76),Z1923,Z1923⟩,⟨(R u113 Z2727 113),(R Z6474 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3684,(R (R Z7756 u34 34) u98 98),(R u102 Z277 102)⟩,⟨(R u86 Z1052 86),(R Z4654 u106 106),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2155,Z5253,Z2155,Z2155⟩,⟨(R Z2907 u88 88),(R (R Z6783 u34 34) u98 98),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z449 65),Z3878,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z4776,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2343,Z5595,Z2343,Z2343⟩,⟨Z3097,(R Z7114 u92 92),Z3097,Z3097⟩⟩,⟨⟨Z693,(R Z4106 u76 76),Z693,Z693⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z4915 u76 76),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2530 113),(R Z5848 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3237 63),(R (R (R Z7355 u34 34) u98 98) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3496,(R (R (R Z7651 u34 34) u92 92) u98 98),(R u65 Z116 65)⟩,⟨Z938,Z4366,Z938,Z938⟩,⟨Z2001,Z5098,Z2001,Z2001⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6546 u34 34) u98 98),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z315 15),Z3719,(R Z7823 u104 104),(R u15 Z315 15)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z4690,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2236,Z5299,Z2236,Z2236⟩,⟨(R u113 Z2955 113),(R Z6824 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z3974 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1387,Z4811,Z1387,Z1387⟩,⟨(R Z2370 u38 38),Z5645,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3128 63),(R (R (R Z7178 u34 34) u82 82) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z716,Z4160,Z716,Z716⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4953 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2550 49),Z5866,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3260 127),(R (R (R Z7446 u34 34) u98 98) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3561,(R (R Z7688 u34 34) u98 98),(R u36 Z161 36)⟩,⟨Z970,Z4466,Z970,Z970⟩,⟨(R u36 Z2047 36),Z5170,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6587,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨Z365,Z3764,Z365,Z365⟩,⟨(R Z1180 u88 88),Z4724,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u36 Z2253 36),Z5442,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u90 Z3004 90),(R Z6864 u104 104),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z580,(R Z4024 u106 106),Z580,Z580⟩,⟨Z1452,(R Z4876 u106 106),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5702,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3188,(R (R Z7233 u82 82) u92 92),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z737 15),Z4195,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1817,(R Z4989 u76 76),Z1817,Z1817⟩,⟨(R u113 Z2634 113),(R (R Z6062 u34 34) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3293 127),(R (R Z7507 u88 88) u92 92),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3392,(R (R Z7549 u88 88) u104 104),(R u65 Z22 65)⟩,⟨(R u15 Z760 15),Z4250,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1893 u38 38),(R Z5042 u76 76),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2695,(R (R (R Z6363 u34 34) u88 88) u98 98),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z226 65),Z3652,(R (R Z7742 u34 34) u98 98),(R u65 Z226 65)⟩,⟨Z990,Z4628,Z990,Z990⟩,⟨(R Z2133 u106 106),Z5218,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2871,(R (R Z6738 u34 34) u98 98),Z2871,Z2871⟩⟩,⟨⟨Z406,Z3859,Z406,Z406⟩,⟨(R u90 Z1268 90),Z4755,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2304,Z5499,Z2304,Z2304⟩,⟨(R u127 Z3063 127),Z7027,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4064 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1499,Z4898,Z1499,Z1499⟩,⟨(R u49 Z2509 49),Z5835,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3221,(R (R Z7308 u88 88) u92 92),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3458,(R Z7639 u92 92),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4353,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1970 102),Z5065,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2738 113),(R Z6483 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3694,(R (R Z7760 u34 34) u98 98),(R u102 Z286 102)⟩,⟨(R u86 Z1059 86),(R Z4659 u106 106),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2205,Z5257,Z2205,Z2205⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R (R Z6796 u34 34) u88 88) u98 98),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z459,Z3882,Z459,Z459⟩,⟨Z1343,Z4780,Z1343,Z1343⟩,⟨Z2348,Z5629,Z2348,Z2348⟩,⟨Z3108,(R (R Z7129 u34 34) u98 98),Z3108,Z3108⟩⟩,⟨⟨Z697,(R Z4116 u76 76),Z697,Z697⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z4919 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2534 113),(R Z5852 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3242 63),(R (R Z7361 u34 34) u98 98),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3517,(R (R Z7668 u92 92) u104 104),(R u65 Z127 65)⟩,⟨Z948,Z4438,Z948,Z948⟩,⟨Z2022,(R Z5120 u106 106),Z2022,Z2022⟩,⟨(R u86 Z2783 86),(R (R Z6551 u34 34) u98 98),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u79 Z331 79),Z3738,(R Z7832 u104 104),(R u79 Z331 79)⟩,⟨Z1133,Z4697,Z1133,Z1133⟩,⟨Z2241,Z5305,Z2241,Z2241⟩,⟨Z2965,Z6835,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z530 15),Z3980,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1392 u92 92),(R Z4831 u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u102 Z2382 102),Z5651,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3153 127),(R (R Z7195 u82 82) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z720,Z4168,Z720,Z720⟩,⟨(R u36 Z1770 36),(R Z4960 u76 76),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2593 u82 82) u98 98),Z5870,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨(R u63 Z3265 63),(R (R Z7452 u34 34) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3585,(R (R Z7694 u34 34) u98 98),(R Z188 u76 76)⟩,⟨Z974,(R Z4486 u106 106),Z974,Z974⟩,⟨(R Z2054 u38 38),(R Z5176 u106 106),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u63 Z2823 63),(R Z6652 u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z370,Z3794,Z370,Z370⟩,⟨(R u32 Z1190 32),Z4732,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u36 Z2257 36),Z5452,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3018,(R (R (R Z6907 u34 34) u82 82) u98 98),Z3018,Z3018⟩⟩,⟨⟨Z586,Z4032,Z586,Z586⟩,⟨(R Z1469 u31 31),Z4880,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2454,(R Z5818 u106 106),Z2454,Z2454⟩,⟨Z3197,(R Z7245 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z743 79),Z4206,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1826 36),(R Z4997 u76 76),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2647,(R (R Z6130 u34 34) u98 98),Z2647,Z2647⟩,⟨(R Z3316 u96 96),(R Z7517 u88 88),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3324,(R (R (R Z7523 u34 34) u88 88) u98 98),(R u1 Z4 1)⟩,⟨(R u79 Z748 79),Z4232,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1837 36),(R Z5031 u76 76),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u36 Z2666 36),Z6159,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3596,(R Z7716 u104 104),(R (R Z193 u76 76) u100 100)⟩,⟨Z979,Z4496,Z979,Z979⟩,⟨Z2093,Z5184,Z2093,Z2093⟩,⟨(R u127 Z2840 127),Z6675,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z377,Z3823,Z377,Z377⟩,⟨Z1201,(R Z4739 u76 76),Z1201,Z1201⟩,⟨(R u36 Z2262 36),Z5486,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u63 Z3035 63),(R (R (R Z6972 u34 34) u92 92) u98 98),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z591,Z4042,Z591,Z591⟩,⟨Z1480,(R Z4885 u106 106),Z1480,Z1480⟩,⟨Z2478,Z5823,Z2478,Z2478⟩,⟨Z3202,(R (R (R Z7253 u34 34) u82 82) u98 98),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3417,(R Z7560 u88 88),(R u65 Z27 65)⟩,⟨(R u15 Z765 15),Z4322,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1900 102),(R Z5048 u76 76),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2700,(R (R Z6410 u34 34) u98 98),Z2700,Z2700⟩⟩,⟨⟨Z244,Z3663,(R (R (R Z7749 u34 34) u98 98) u104 104),Z244⟩,⟨(R (R Z1019 u82 82) u88 88),Z4638,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2140,(R Z5240 u106 106),Z2140,Z2140⟩,⟨Z2880,(R Z6753 u82 82),Z2880,Z2880⟩⟩,⟨⟨(R u1 Z426 1),Z3866,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1320 90),Z4764,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2327,Z5505,Z2327,Z2327⟩,⟨Z3087,(R (R Z7083 u88 88) u92 92),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z660 79),(R Z4092 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 Z1516 32),Z4903,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2518 49),(R Z5840 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3227,(R Z7317 u88 88),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3465,(R (R (R Z7644 u34 34) u92 92) u98 98),(R u65 Z66 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4358,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u102 (R Z1975 u98 98) 102),Z5071,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨Z2750,(R (R Z6534 u34 34) u98 98),Z2750,Z2750⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3704,(R (R Z7767 u34 34) u98 98),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u86 Z1112 86),(R Z4672 u106 106),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2217,Z5290,Z2217,Z2217⟩,⟨(R u49 Z2932 49),(R Z6803 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z474,Z3915,Z474,Z474⟩,⟨Z1356,Z4801,Z1356,Z1356⟩,⟨Z2355,(R Z5636 u106 106),Z2355,Z2355⟩,⟨(R Z3120 u92 92),(R (R Z7134 u34 34) u98 98),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z708,Z4130,Z708,Z708⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z4929 u76 76),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2540 113),Z5857,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3250 127),(R (R Z7404 u88 88) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z141,Z3539,(R Z7679 u92 92),Z141⟩,⟨Z960,Z4450,Z960,Z960⟩,⟨Z2029,(R Z5131 u106 106),Z2029,Z2029⟩,⟨(R u86 Z2792 86),(R (R Z6558 u34 34) u98 98),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u79 Z343 79),Z3756,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1154 u31 31),Z4704,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2246,Z5311,Z2246,Z2246⟩,⟨(R Z2987 u26 26),(R (R Z6843 u34 34) u98 98),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z556 79),Z3998,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1402,Z4837,Z1402,Z1402⟩,⟨(R u102 Z2394 102),(R Z5690 u106 106),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3165 127),(R (R Z7210 u82 82) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4178,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1791,(R Z4965 u76 76),Z1791,Z1791⟩,⟨(R u49 Z2610 49),Z5931,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3270 63),(R (R (R Z7491 u34 34) u88 88) u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3352,(R (R (R Z7527 u34 34) u88 88) u98 98),(R u1 Z8 1)⟩,⟨(R u79 Z752 79),Z4240,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 (R Z1842 u34 34) 36),(R Z5035 u76 76),(R u36 (R Z1842 u34 34) 36),(R u36 (R Z1842 u34 34) 36)⟩,⟨Z2680,(R (R Z6255 u34 34) u98 98),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z200 1),Z3616,(R (R Z7735 u34 34) u98 98),(R u1 Z200 1)⟩,⟨Z983,Z4504,Z983,Z983⟩,⟨Z2108,Z5189,Z2108,Z2108⟩,⟨(R u127 Z2849 127),(R Z6717 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z390,Z3830,Z390,Z390⟩,⟨Z1247,(R Z4746 u76 76),Z1247,Z1247⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5490 u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u127 Z3049 127),(R (R (R Z6994 u34 34) u98 98) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4050 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1491,Z4889,Z1491,Z1491⟩,⟨Z2496,Z5827,Z2496,Z2496⟩,⟨Z3210,(R (R Z7273 u82 82) u104 104),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3434,(R (R (R Z7568 u34 34) u92 92) u98 98),(R u65 Z31 65)⟩,⟨(R u79 Z786 79),Z4340,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1911,(R Z5052 u76 76),Z1911,Z1911⟩,⟨(R u49 Z2712 49),(R (R (R Z6454 u34 34) u92 92) u98 98),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3670,(R (R (R Z7753 u34 34) u98 98) u104 104),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1046 u22 22),Z4648,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2148,Z5245,Z2148,Z2148⟩,⟨Z2886,(R Z6765 u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z441 65),Z3875,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z4769,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2331,(R Z5591 u106 106),Z2331,Z2331⟩,⟨Z3094,(R (R (R Z7108 u34 34) u92 92) u98 98),Z3094,Z3094⟩⟩,⟨⟨Z689,(R Z4100 u76 76),Z689,Z689⟩,⟨(R u86 Z1534 86),(R Z4909 u76 76),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2527 113),(R Z5845 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3233 63),(R Z7341 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3491,(R (R (R Z7648 u34 34) u92 92) u98 98),(R u1 Z92 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4362,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1980,Z5094,Z1980,Z1980⟩,⟨(R Z2774 u38 38),(R (R (R Z6542 u34 34) u98 98) u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z305 15),Z3715,Z7787,(R u15 Z305 15)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z4682,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2224,(R Z5295 u106 106),Z2224,Z2224⟩,⟨(R u113 Z2947 113),(R (R (R Z6819 u34 34) u92 92) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z485 u26 26),Z3958,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1366 u31 31),Z4808,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2364,Z5642,Z2364,Z2364⟩,⟨Z3124,Z7163,Z3124,Z3124⟩⟩,⟨⟨Z713,Z4142,Z713,Z713⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4934 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2545 49),Z5863,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3254 127),(R Z7429 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z158,Z3551,(R Z7684 u92 92),Z158⟩,⟨Z966,Z4458,Z966,Z966⟩,⟨Z2038,Z5167,Z2038,Z2038⟩,⟨(R u102 Z2796 102),(R (R Z6566 u34 34) u98 98),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z353,Z3761,Z353,Z353⟩,⟨(R Z1176 u88 88),Z4712,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u36 Z2250 36),Z5439,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u90 Z2995 90),(R (R Z6847 u34 34) u98 98),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z573,Z4018,Z573,Z573⟩,⟨(R u32 Z1413 32),Z4846,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5698,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3182,(R (R Z7227 u82 82) u92 92),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z732 15),Z4188,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1813 u100 100),(R Z4986 u76 76),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2624 113),(R (R Z5991 u34 34) u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R (R (R Z7502 u34 34) u88 88) u92 92) u98 98),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3376,(R Z7534 u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z757 79),Z4246,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1885,(R (R Z5039 u76 76) u106 106),Z1885,Z1885⟩,⟨Z2688,Z6339,Z2688,Z2688⟩⟩,⟨⟨(R u1 Z213 1),Z3620,(R (R Z7739 u34 34) u98 98),(R u1 Z213 1)⟩,⟨Z987,(R Z4622 u106 106),Z987,Z987⟩,⟨Z2125,Z5214,Z2125,Z2125⟩,⟨Z2859,(R Z6731 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3847,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1264 90),(R Z4750 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2295,Z5494,Z2295,Z2295⟩,⟨(R u127 Z3057 127),(R (R Z6999 u34 34) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4061 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1495,Z4895,Z1495,Z1495⟩,⟨Z2503,Z5832,Z2503,Z2503⟩,⟨Z3216,(R Z7291 u82 82),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3451,(R (R (R Z7633 u34 34) u92 92) u98 98),(R u1 Z36 1)⟩,⟨Z811,Z4348,Z811,Z811⟩,⟨(R u102 Z1958 102),(R Z5056 u76 76),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2731 113),(R Z6475 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3686,(R (R Z7757 u34 34) u98 98),(R u86 Z281 86)⟩,⟨(R u86 Z1053 86),(R Z4656 u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2157 u34 34),Z5254,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6793 u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z450 65),Z3879,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z4777 u106 106),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2344,Z5596,Z2344,Z2344⟩,⟨Z3099,(R (R Z7118 u34 34) u98 98),Z3099,Z3099⟩⟩,⟨⟨Z694,(R Z4108 u76 76),Z694,Z694⟩,⟨(R u86 Z1546 86),(R Z4916 u76 76),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2531 113),(R Z5849 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3238 63),(R (R Z7356 u34 34) u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3498,(R (R Z7653 u92 92) u104 104),(R u65 Z117 65)⟩,⟨Z939,Z4368,Z939,Z939⟩,⟨Z2002,Z5099,Z2002,Z2002⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6547 u34 34) u98 98),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z318 15),Z3722,(R Z7825 u104 104),(R u15 Z318 15)⟩,⟨Z1129,Z4692,Z1129,Z1129⟩,⟨Z2237,Z5300,Z2237,Z2237⟩,⟨(R u113 Z2956 113),(R Z6826 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z512,(R Z3975 u76 76),Z512,Z512⟩,⟨(R Z1388 u92 92),Z4812,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u102 Z2376 102),Z5647,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3140 63),(R (R Z7181 u82 82) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z717,(R Z4162 u106 106),Z717,Z717⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4954 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2568 113),Z5867,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3261 127),(R (R Z7448 u34 34) u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z162,Z3572,(R (R (R Z7690 u34 34) u98 98) u104 104),Z162⟩,⟨Z971,Z4468,Z971,Z971⟩,⟨(R u36 Z2048 36),(R Z5173 u106 106),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2806,Z6611,Z2806,Z2806⟩⟩,⟨⟨Z366,Z3765,Z366,Z366⟩,⟨Z1181,Z4726,Z1181,Z1181⟩,⟨Z2254,(R Z5447 u106 106),Z2254,Z2254⟩,⟨(R u90 Z3006 90),Z6874,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z581,Z4026,Z581,Z581⟩,⟨Z1464,Z4877,Z1464,Z1464⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5704,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3194,(R (R Z7234 u82 82) u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z739 15),Z4196,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u36 Z1823 36),(R Z4990 u76 76),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2635 113),(R (R Z6063 u34 34) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3295 127),(R (R Z7508 u88 88) u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3395,(R (R Z7550 u88 88) u104 104),(R u65 Z23 65)⟩,⟨(R u32 (R u15 Z761 15) 32),Z4252,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1894 u38 38),(R Z5043 u76 76),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2696 u100 100),(R Z6371 u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z227 65),Z3654,(R (R Z7743 u34 34) u98 98),(R u65 Z227 65)⟩,⟨Z995,Z4630,Z995,Z995⟩,⟨(R Z2134 u106 106),Z5219,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2872,(R Z6741 u104 104),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z408 1),Z3860,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1271 90),Z4756,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2313,Z5500,Z2313,Z2313⟩,⟨Z3071,(R (R Z7041 u82 82) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z656 79),(R Z4072 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1500,Z4899,Z1500,Z1500⟩,⟨(R u49 Z2510 49),Z5836,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3223,(R Z7309 u88 88),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3460,(R Z7640 u92 92),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4354,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),(R Z5066 u106 106),(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R u113 Z2739 113),(R (R Z6494 u34 34) u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3697,(R (R Z7761 u34 34) u98 98),(R u86 Z287 86)⟩,⟨Z1063,(R Z4660 u106 106),Z1063,Z1063⟩,⟨Z2211,Z5286,Z2211,Z2211⟩,⟨Z2912,(R Z6797 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z460,Z3883,Z460,Z460⟩,⟨Z1344,Z4781,Z1344,Z1344⟩,⟨Z2349,Z5630,Z2349,Z2349⟩,⟨Z3109,(R (R (R Z7130 u34 34) u98 98) u104 104),Z3109,Z3109⟩⟩,⟨⟨Z702,(R Z4118 u76 76),Z702,Z702⟩,⟨(R u32 Z1617 32),(R Z4920 u76 76),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2535 113),Z5853,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3244 63),(R Z7380 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3519,(R (R Z7670 u92 92) u104 104),(R u65 Z128 65)⟩,⟨Z949,Z4440,Z949,Z949⟩,⟨(R Z2024 u104 104),Z5121,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u102 Z2787 102),(R (R Z6552 u34 34) u98 98),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3739,Z7844,(R u79 Z334 79)⟩,⟨Z1142,Z4698,Z1142,Z1142⟩,⟨Z2242,Z5307,Z2242,Z2242⟩,⟨Z2971,Z6836,Z2971,Z2971⟩⟩,⟨⟨(R u15 Z531 15),Z3982,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1393,Z4833,Z1393,Z1393⟩,⟨(R u102 Z2383 102),(R Z5680 u106 106),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3154 127),(R (R (R Z7203 u82 82) u88 88) u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z721,Z4170,Z721,Z721⟩,⟨(R u36 Z1771 36),(R Z4961 u76 76),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2594,Z5872,Z2594,Z2594⟩,⟨(R u63 Z3266 63),Z7463,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3589,(R (R Z7695 u34 34) u98 98),(R (R Z189 u76 76) u100 100)⟩,⟨Z975,(R Z4488 u106 106),Z975,Z975⟩,⟨Z2083,(R Z5177 u106 106),Z2083,Z2083⟩,⟨(R u63 Z2824 63),Z6655,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z372,Z3810,Z372,Z372⟩,⟨(R u32 Z1191 32),(R Z4733 u76 76),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2258,Z5453,Z2258,Z2258⟩,⟨(R u63 Z3024 63),(R (R Z6947 u88 88) u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z587,Z4034,Z587,Z587⟩,⟨(R Z1470 u31 31),Z4881,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2465,(R Z5819 u106 106),Z2465,Z2465⟩,⟨Z3198,(R (R (R Z7248 u34 34) u82 82) u98 98),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z744 79),Z4208,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1827 36),(R Z4999 u76 76),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u36 Z2655 36),(R (R Z6131 u34 34) u98 98),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3317,(R Z7518 u88 88),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,(R (R (R (R Z7524 u34 34) u88 88) u98 98) u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z749 79),Z4234,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1838 36),(R Z5032 u76 76),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u36 Z2667 36),(R (R (R Z6194 u34 34) u82 82) u98 98),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z194,Z3613,(R Z7717 u104 104),Z194⟩,⟨Z980,Z4498,Z980,Z980⟩,⟨Z2104,Z5185,Z2104,Z2104⟩,⟨(R u127 Z2841 127),Z6679,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z378,Z3826,Z378,Z378⟩,⟨(R u32 Z1202 32),(R Z4743 u76 76),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2274,Z5487,Z2274,Z2274⟩,⟨(R u63 Z3036 63),(R (R Z6975 u92 92) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z618,Z4044,Z618,Z618⟩,⟨Z1482,(R Z4886 u106 106),Z1482,Z1482⟩,⟨Z2479,Z5824,Z2479,Z2479⟩,⟨Z3203,(R (R (R Z7254 u34 34) u82 82) u98 98),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3418,(R Z7562 u88 88),(R u65 Z28 65)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4323,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u102 Z1901 102),(R Z5049 u76 76),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2705 49),(R (R Z6411 u34 34) u98 98),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z247,Z3665,(R (R (R Z7750 u34 34) u98 98) u104 104),Z247⟩,⟨(R (R Z1021 u88 88) u92 92),Z4640,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2142,Z5241,Z2142,Z2142⟩,⟨Z2881,(R (R (R Z6754 u34 34) u82 82) u98 98),Z2881,Z2881⟩⟩,⟨⟨(R u65 Z434 65),Z3868,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1321 90),Z4765,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2328,Z5506,Z2328,Z2328⟩,⟨Z3091,(R (R (R Z7085 u34 34) u88 88) u98 98),Z3091,Z3091⟩⟩,⟨⟨Z669,(R (R Z4095 u76 76) u106 106),Z669,Z669⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z4904 u76 76),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2524 49),(R Z5841 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3228,(R (R (R Z7333 u34 34) u92 92) u98 98),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3467,(R (R (R (R Z7645 u34 34) u92 92) u98 98) u104 104),(R (R Z87 u82 82) u98 98)⟩,⟨(R (R Z886 u22 22) u26 26),Z4359,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),Z5072,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨Z2753,(R (R Z6535 u34 34) u98 98),Z2753,Z2753⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3706,(R (R Z7768 u34 34) u98 98),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u86 Z1122 86),Z4676,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2218,Z5291,Z2218,Z2218⟩,⟨(R u113 Z2940 113),(R Z6805 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z482 u26 26),(R Z3946 u106 106),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1357,Z4805,Z1357,Z1357⟩,⟨Z2358,(R Z5637 u106 106),Z2358,Z2358⟩,⟨(R Z3121 u92 92),(R (R Z7135 u34 34) u98 98),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z709,Z4132,Z709,Z709⟩,⟨(R u32 (R Z1630 u31 31) 32),(R (R Z4930 u76 76) u106 106),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨Z2541,Z5858,Z2541,Z2541⟩,⟨(R u127 Z3251 127),Z7419,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3540,(R Z7680 u92 92),(R u36 Z150 36)⟩,⟨Z961,Z4452,Z961,Z961⟩,⟨(R u36 Z2035 36),Z5134,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u102 Z2793 102),(R (R Z6559 u34 34) u98 98),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3758,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1155 u31 31),Z4706,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u36 Z2247 36),Z5312,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R Z2989 u26 26),(R (R Z6844 u34 34) u98 98),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z557 79),Z4000,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1404,Z4841,Z1404,Z1404⟩,⟨(R Z2397 u106 106),(R Z5692 u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3166 127),(R (R Z7211 u82 82) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4180,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1808,(R Z4979 u76 76),Z1808,Z1808⟩,⟨(R u113 Z2621 113),Z5935,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7494 u88 88) u104 104),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3357,(R (R (R Z7528 u34 34) u88 88) u98 98),(R u1 Z9 1)⟩,⟨(R u79 Z753 79),Z4242,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1843 36),(R (R Z5036 u76 76) u106 106),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2682,(R (R Z6310 u34 34) u98 98),Z2682,Z2682⟩⟩,⟨⟨(R u1 Z201 1),Z3617,(R (R Z7736 u34 34) u98 98),(R u1 Z201 1)⟩,⟨Z984,Z4506,Z984,Z984⟩,⟨Z2109,Z5191,Z2109,Z2109⟩,⟨(R u127 Z2850 127),(R Z6719 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3831,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1259 u26 26),(R Z4747 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R Z5491 u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨(R u127 Z3050 127),(R (R Z6996 u34 34) u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4052 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1492,Z4890,Z1492,Z1492⟩,⟨Z2499,Z5828,Z2499,Z2499⟩,⟨Z3211,(R (R Z7275 u82 82) u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3436,(R Z7581 u104 104),(R u65 Z32 65)⟩,⟨(R u79 Z788 79),(R Z4341 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1912,(R Z5053 u76 76),Z1912,Z1912⟩,⟨(R u49 Z2713 49),(R (R (R Z6455 u34 34) u92 92) u98 98),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3680,(R (R Z7754 u34 34) u98 98),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1048 u22 22),(R Z4650 u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2149,Z5246,Z2149,Z2149⟩,⟨Z2896,(R Z6767 u92 92),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z446 65),Z3876,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z4771,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2338,Z5592,Z2338,Z2338⟩,⟨Z3095,(R Z7109 u92 92),Z3095,Z3095⟩⟩,⟨⟨Z691,(R Z4102 u76 76),Z691,Z691⟩,⟨(R u86 Z1535 86),(R Z4913 u76 76),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2528 113),(R Z5846 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3234 63),(R (R Z7343 u34 34) u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3493,(R (R (R Z7649 u34 34) u92 92) u98 98),(R u1 Z104 1)⟩,⟨Z917,Z4363,Z917,Z917⟩,⟨Z1989,(R Z5095 u106 106),Z1989,Z1989⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R (R Z6543 u34 34) u98 98) u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z308 15),Z3716,Z7791,(R u15 Z308 15)⟩,⟨(R (R u86 Z1126 86) u88 88),Z4684,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2229,(R Z5296 u106 106),Z2229,Z2229⟩,⟨(R u113 Z2952 113),(R Z6820 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u90 Z491 90),Z3970,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1381,Z4809,Z1381,Z1381⟩,⟨Z2367,Z5643,Z2367,Z2367⟩,⟨(R u63 Z3125 63),(R (R Z7174 u82 82) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z714,Z4144,Z714,Z714⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4935 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2546 49),Z5864,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3255 127),(R Z7430 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3553,(R Z7685 u92 92),(R u36 Z159 36)⟩,⟨Z967,Z4460,Z967,Z967⟩,⟨Z2039,Z5168,Z2039,Z2039⟩,⟨(R u86 Z2797 86),(R (R Z6567 u34 34) u98 98),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z354,Z3762,Z354,Z354⟩,⟨(R Z1177 u88 88),Z4718,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u36 Z2251 36),Z5440,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u90 Z2998 90),(R Z6849 u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z577,Z4020,Z577,Z577⟩,⟨(R Z1418 u26 26),Z4847,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5699,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3184,(R (R (R (R Z7228 u34 34) u82 82) u92 92) u98 98),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z734 15),Z4193,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1814 u100 100),(R Z4987 u76 76),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2632 113),Z6011,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3291 127),(R (R Z7504 u88 88) u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3378,(R Z7541 u88 88),(R u65 Z20 65)⟩,⟨Z758,Z4247,Z758,Z758⟩,⟨Z1891,(R (R Z5040 u76 76) u106 106),Z1891,Z1891⟩,⟨Z2691,(R Z6359 u88 88),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z221 65),Z3642,(R (R Z7740 u34 34) u98 98),(R u65 Z221 65)⟩,⟨Z988,(R Z4624 u106 106),Z988,Z988⟩,⟨(R Z2130 u106 106),(R Z5215 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2860,(R Z6734 u88 88),Z2860,Z2860⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3854,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1265 90),Z4751,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2300,Z5496,Z2300,Z2300⟩,⟨(R u127 Z3061 127),(R (R Z7000 u34 34) u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4062 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1496,Z4896,Z1496,Z1496⟩,⟨(R Z2504 u104 104),Z5833,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3217,(R Z7295 u92 92),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3452,(R (R Z7636 u92 92) u104 104),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4350,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1959 102),Z5058,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2732 113),(R Z6476 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3688,(R (R Z7758 u34 34) u98 98),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u86 Z1057 86),(R Z4657 u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2159,Z5255,Z2159,Z2159⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6794 u88 88) u92 92),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z452 65),Z3880,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z4778,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2345,Z5626,Z2345,Z2345⟩,⟨Z3100,Z7123,Z3100,Z3100⟩⟩,⟨⟨Z695,(R Z4110 u76 76),Z695,Z695⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4917 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2532 113),(R Z5850 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3239 63),(R (R Z7357 u34 34) u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3500,(R Z7655 u92 92),(R u65 Z118 65)⟩,⟨Z940,Z4422,Z940,Z940⟩,⟨Z2015,Z5100,Z2015,Z2015⟩,⟨Z2781,(R (R Z6548 u34 34) u98 98),Z2781,Z2781⟩⟩,⟨⟨(R u15 Z320 15),Z3733,(R Z7828 u104 104),(R u15 Z320 15)⟩,⟨Z1130,Z4694,Z1130,Z1130⟩,⟨Z2238,Z5303,Z2238,Z2238⟩,⟨(R u113 Z2958 113),(R (R Z6829 u34 34) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z518 15),(R Z3976 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1389 u92 92),Z4826,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2377,Z5648,Z2377,Z2377⟩,⟨(R u127 Z3151 127),(R Z7185 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z718,(R Z4164 u106 106),Z718,Z718⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4958 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2569 113),Z5868,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3263 127),(R (R Z7449 u34 34) u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z173,Z3575,(R (R Z7692 u34 34) u98 98),Z173⟩,⟨Z972,Z4482,Z972,Z972⟩,⟨(R u36 Z2049 36),(R Z5174 u106 106),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z2814 63),Z6619,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z367,Z3773,Z367,Z367⟩,⟨(R u32 Z1187 32),Z4728,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2255,Z5450,Z2255,Z2255⟩,⟨(R u90 Z3009 90),Z6876,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z582,Z4028,Z582,Z582⟩,⟨Z1465,Z4878,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5706,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3195,(R (R Z7235 u82 82) u92 92),Z3195,Z3195⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4202,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u36 Z1824 36),(R Z4994 u76 76),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2636 113),Z6083,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3296 127),(R (R Z7509 u88 88) u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3397,(R Z7552 u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z762 15),Z4318,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1896 u38 38),(R Z5044 u76 76),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2697 u100 100),(R Z6383 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3656,(R (R Z7744 u34 34) u98 98),(R u65 Z232 65)⟩,⟨Z1006,Z4632,Z1006,Z1006⟩,⟨Z2135,Z5220,Z2135,Z2135⟩,⟨Z2874,(R Z6748 u82 82),Z2874,Z2874⟩⟩,⟨⟨(R u1 Z411 1),Z3861,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1277,Z4760,Z1277,Z1277⟩,⟨Z2318,Z5501,Z2318,Z2318⟩,⟨Z3080,(R (R (R Z7043 u34 34) u82 82) u98 98),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z657 79),(R Z4074 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 Z1503 32),Z4900,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2511 49),Z5837,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3224,(R (R (R Z7310 u34 34) u88 88) u98 98),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3462,(R Z7641 u92 92),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4355,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),Z5068,(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨(R u113 Z2743 113),(R (R Z6495 u34 34) u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3699,(R (R Z7762 u34 34) u98 98),(R u102 Z288 102)⟩,⟨Z1075,(R Z4662 u106 106),Z1075,Z1075⟩,⟨Z2212,Z5287,Z2212,Z2212⟩,⟨(R u49 Z2920 49),(R (R Z6799 u88 88) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z463,Z3884,Z463,Z463⟩,⟨Z1345,Z4782,Z1345,Z1345⟩,⟨Z2351,(R Z5633 u106 106),Z2351,Z2351⟩,⟨Z3111,(R (R Z7131 u34 34) u98 98),Z3111,Z3111⟩⟩,⟨⟨Z703,(R Z4120 u76 76),Z703,Z703⟩,⟨(R u32 Z1623 32),(R Z4922 u76 76),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u113 Z2536 113),Z5854,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z7399 u88 88) u92 92),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3524,(R (R Z7671 u92 92) u104 104),(R u65 Z129 65)⟩,⟨Z950,(R Z4442 u106 106),Z950,Z950⟩,⟨(R Z2025 u104 104),Z5124,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u86 Z2788 86),(R (R Z6554 u34 34) u98 98),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u79 Z335 79),Z3741,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1150 u31 31),Z4699,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2243,Z5308,Z2243,Z2243⟩,⟨Z2976,(R (R Z6839 u34 34) u98 98),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z550 79),Z3984,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 Z1399 32),Z4834,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u102 Z2388 102),Z5681,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3162 127),(R (R Z7204 u82 82) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z722,Z4172,Z722,Z722⟩,⟨(R u36 Z1772 36),(R Z4962 u76 76),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2597 49),Z5903,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3267 63),(R Z7469 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3591,(R (R Z7696 u34 34) u98 98),(R Z190 u100 100)⟩,⟨Z976,Z4490,Z976,Z976⟩,⟨Z2084,Z5178,Z2084,Z2084⟩,⟨(R u63 Z2826 63),Z6659,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z374,Z3813,Z374,Z374⟩,⟨Z1192,(R Z4734 u76 76),Z1192,Z1192⟩,⟨(R u36 Z2259 36),(R Z5481 u106 106),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u63 Z3025 63),(R (R (R Z6949 u34 34) u88 88) u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z588,Z4036,Z588,Z588⟩,⟨(R Z1471 u31 31),Z4882,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2475,(R Z5820 u106 106),Z2475,Z2475⟩,⟨Z3199,(R (R (R (R Z7250 u34 34) u82 82) u98 98) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z745 79),Z4224,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1828 36),(R Z5000 u76 76),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u36 Z2661 36),(R (R Z6132 u34 34) u98 98),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3318,(R Z7520 u88 88),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3326,(R (R (R Z7525 u34 34) u88 88) u98 98),(R u1 Z6 1)⟩,⟨(R u79 Z750 79),Z4236,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 (R Z1840 u34 34) 36),(R Z5033 u76 76),(R u36 (R Z1840 u34 34) 36),(R u36 (R Z1840 u34 34) 36)⟩,⟨Z2669,(R (R (R Z6195 u34 34) u82 82) u98 98),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z195 1),Z3614,Z7723,(R u1 Z195 1)⟩,⟨Z981,Z4500,Z981,Z981⟩,⟨Z2105,Z5186,Z2105,Z2105⟩,⟨(R u127 Z2846 127),Z6691,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z379,Z3828,Z379,Z379⟩,⟨(R Z1205 u22 22),(R (R Z4744 u76 76) u106 106),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z5488 u106 106),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u63 Z3037 63),(R Z6977 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4046,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1483,(R Z4887 u106 106),Z1483,Z1483⟩,⟨Z2492,Z5825,Z2492,Z2492⟩,⟨Z3208,(R (R (R Z7255 u34 34) u82 82) u98 98),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3432,(R Z7563 u88 88),(R u65 Z29 65)⟩,⟨(R u15 Z767 15),Z4324,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1905 102),(R Z5050 u76 76),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2706 49),Z6431,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3666,(R (R (R Z7751 u34 34) u98 98) u104 104),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z4644,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2143,Z5243,Z2143,Z2143⟩,⟨Z2883,(R Z6759 u82 82),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z437 65),Z3873,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1324 90),Z4766,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2329,Z5507,Z2329,Z2329⟩,⟨Z3092,(R Z7090 u88 88),Z3092,Z3092⟩⟩,⟨⟨Z671,(R (R Z4096 u76 76) u106 106),Z671,Z671⟩,⟨(R u90 Z1532 90),(R Z4906 u76 76),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2525 113),(R Z5843 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3229,(R (R Z7336 u92 92) u104 104),Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z88,Z3488,(R (R (R Z7646 u34 34) u92 92) u98 98),Z88⟩,⟨(R Z887 u22 22),Z4360,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1977,Z5089,Z1977,Z1977⟩,⟨Z2755,(R (R Z6538 u34 34) u98 98),Z2755,Z2755⟩⟩,⟨⟨Z300,Z3710,(R Z7776 u104 104),Z300⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4678,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2219,(R Z5292 u106 106),Z2219,Z2219⟩,⟨(R u113 Z2943 113),(R (R Z6808 u34 34) u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3951,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1361,(R Z4806 u106 106),Z1361,Z1361⟩,⟨Z2360,Z5639,Z2360,Z2360⟩,⟨(R Z3122 u92 92),(R (R Z7136 u34 34) u98 98),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z710,Z4138,Z710,Z710⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z4931 u76 76),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u49 Z2542 49),Z5859,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3252 127),(R (R (R Z7424 u34 34) u92 92) u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3542,(R Z7681 u92 92),(R u36 Z154 36)⟩,⟨Z964,Z4454,Z964,Z964⟩,⟨(R u36 Z2036 36),Z5135,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u86 Z2794 86),(R (R Z6562 u34 34) u98 98),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u79 Z346 79),Z3759,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1167,Z4708,Z1167,Z1167⟩,⟨Z2248,Z5435,Z2248,Z2248⟩,⟨(R Z2990 u26 26),(R (R Z6845 u34 34) u98 98),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z562 u76 76),Z4002,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u32 Z1411 32),Z4844,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2401,Z5693,Z2401,Z2401⟩,⟨Z3175,(R (R Z7212 u82 82) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z730 15),Z4184,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1809,(R Z4983 u76 76),Z1809,Z1809⟩,⟨(R u113 Z2622 113),Z5939,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3272 63),(R Z7496 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3372,(R (R (R Z7529 u34 34) u88 88) u98 98),(R u1 Z12 1)⟩,⟨(R u79 Z754 79),Z4244,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 (R Z1844 u34 34) 36),(R (R Z5037 u76 76) u106 106),(R u36 (R Z1844 u34 34) 36),(R u36 (R Z1844 u34 34) 36)⟩,⟨Z2684,(R (R Z6311 u34 34) u98 98),Z2684,Z2684⟩⟩,⟨⟨(R u1 Z206 1),Z3618,(R (R Z7737 u34 34) u98 98),(R u1 Z206 1)⟩,⟨Z985,Z4510,Z985,Z985⟩,⟨Z2121,Z5209,Z2121,Z2121⟩,⟨(R u127 Z2852 127),(R (R Z6721 u34 34) u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3832,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1260 u26 26),(R Z4748 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5492 u106 106),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u127 Z3051 127),(R (R Z6997 u34 34) u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4054 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1493,Z4891,Z1493,Z1493⟩,⟨(R Z2501 u104 104),Z5830,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3214,(R Z7284 u82 82),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3437,(R (R (R Z7590 u34 34) u98 98) u104 104),(R u65 Z34 65)⟩,⟨(R u79 Z793 79),(R Z4342 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1913,(R Z5054 u76 76),Z1913,Z1913⟩,⟨(R u49 Z2719 49),(R (R Z6467 u92 92) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u86 Z276 86),Z3683,(R (R Z7755 u34 34) u98 98),(R u86 Z276 86)⟩,⟨(R u86 Z1051 86),(R Z4652 u106 106),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2152,(R Z5251 u106 106),Z2152,Z2152⟩,⟨(R Z2906 u104 104),Z6776,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z447 65),Z3877,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u90 Z1337 90) u92 92),Z4772,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2342,Z5593,Z2342,Z2342⟩,⟨Z3096,(R (R Z7111 u92 92) u104 104),Z3096,Z3096⟩⟩,⟨⟨Z692,(R Z4104 u76 76),Z692,Z692⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R Z4914 u76 76) u106 106),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2529 113),(R Z5847 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3235 63),(R Z7346 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3495,(R (R (R Z7650 u34 34) u92 92) u98 98),(R u65 Z115 65)⟩,⟨Z922,Z4364,Z922,Z922⟩,⟨Z1998,Z5097,Z1998,Z1998⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R (R Z6544 u34 34) u98 98) u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3718,Z7793,(R u15 Z309 15)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z4688,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2230,(R Z5297 u106 106),Z2230,Z2230⟩,⟨(R u113 Z2953 113),(R (R Z6822 u92 92) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u90 Z502 90),(R Z3973 u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1382,Z4810,Z1382,Z1382⟩,⟨(R Z2369 u38 38),Z5644,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3127 63),(R (R Z7176 u82 82) u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z715,Z4158,Z715,Z715⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4936 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2548 49),Z5865,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3257 127),(R Z7437 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3555,(R Z7687 u92 92),(R u36 Z160 36)⟩,⟨Z969,Z4464,Z969,Z969⟩,⟨Z2040,Z5169,Z2040,Z2040⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6583,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨Z359,Z3763,Z359,Z359⟩,⟨(R Z1179 u88 88),Z4720,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2252,Z5441,Z2252,Z2252⟩,⟨Z3002,Z6850,Z3002,Z3002⟩⟩,⟨⟨Z579,(R Z4022 u106 106),Z579,Z579⟩,⟨Z1447,Z4848,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5700,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3186,(R (R (R Z7231 u82 82) u92 92) u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z735 15),Z4194,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1815 u100 100),(R Z4988 u76 76),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2633 113),Z6015,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3292 127),(R (R (R Z7505 u88 88) u92 92) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R (R Z7547 u88 88) u104 104),(R u65 Z21 65)⟩,⟨(R u15 Z759 15),Z4248,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1892 u38 38),(R (R Z5041 u76 76) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2694 u100 100),(R (R (R Z6362 u34 34) u88 88) u98 98),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z225 65),Z3651,(R (R (R Z7741 u34 34) u98 98) u104 104),(R u65 Z225 65)⟩,⟨Z989,Z4626,Z989,Z989⟩,⟨(R Z2131 u106 106),Z5216,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2863,Z6737,Z2863,Z2863⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3858,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1267 90),Z4753,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2303,Z5497,Z2303,Z2303⟩,⟨(R u127 Z3062 127),(R Z7017 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4063 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1497,Z4897,Z1497,Z1497⟩,⟨(R Z2505 u104 104),Z5834,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3220,Z7303,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3456,(R Z7638 u92 92),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4352,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1960 102),Z5061,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2733 113),(R Z6479 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3690,(R (R Z7759 u34 34) u98 98),(R u86 Z285 86)⟩,⟨(R u86 Z1058 86),(R Z4658 u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2189,Z5256,Z2189,Z2189⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6795 u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z455,Z3881,Z455,Z455⟩,⟨Z1341,Z4779,Z1341,Z1341⟩,⟨Z2347,Z5628,Z2347,Z2347⟩,⟨Z3105,(R (R Z7128 u34 34) u98 98),Z3105,Z3105⟩⟩,⟨⟨Z696,(R Z4112 u76 76),Z696,Z696⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4918 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2533 113),(R Z5851 u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3241 63),(R (R Z7359 u34 34) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3510,(R Z7662 u92 92),(R u65 Z126 65)⟩,⟨Z941,Z4424,Z941,Z941⟩,⟨Z2016,Z5101,Z2016,Z2016⟩,⟨(R u102 Z2782 102),(R (R Z6550 u34 34) u98 98),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3735,(R Z7829 u104 104),(R u79 Z328 79)⟩,⟨Z1132,Z4696,Z1132,Z1132⟩,⟨Z2240,Z5304,Z2240,Z2240⟩,⟨Z2961,Z6834,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z519 15),Z3978,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1390 u92 92),Z4830,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2378,Z5650,Z2378,Z2378⟩,⟨(R u127 Z3152 127),(R (R (R Z7192 u34 34) u82 82) u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z719,Z4166,Z719,Z719⟩,⟨Z1765,(R (R Z4959 u76 76) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2572 113),Z5869,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3264,(R (R Z7450 u34 34) u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z179,Z3578,(R (R Z7693 u34 34) u98 98),Z179⟩,⟨Z973,Z4484,Z973,Z973⟩,⟨Z2050,(R Z5175 u106 106),Z2050,Z2050⟩,⟨(R u63 Z2815 63),(R Z6632 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z369,Z3774,Z369,Z369⟩,⟨Z1188,Z4730,Z1188,Z1188⟩,⟨(R u36 Z2256 36),Z5451,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R Z3012 u106 106),(R (R Z6891 u34 34) u98 98),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z585,Z4030,Z585,Z585⟩,⟨(R Z1468 u31 31),Z4879,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5817 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3196,(R (R Z7237 u82 82) u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z742 79),Z4204,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1825 36),(R (R Z4995 u76 76) u106 106),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2645,Z6091,Z2645,Z2645⟩,⟨(R u127 Z3298 127),(R (R (R Z7512 u34 34) u88 88) u98 98),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3399,(R Z7557 u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z763 15),Z4320,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1897,(R Z5045 u76 76),Z1897,Z1897⟩,⟨(R Z2698 u100 100),(R Z6387 u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u65 Z237 65),Z3660,(R (R Z7747 u34 34) u98 98),(R u65 Z237 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z4634,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2137,Z5221,Z2137,Z2137⟩,⟨Z2875,(R (R Z6750 u82 82) u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z414 1),Z3863,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1280,(R Z4761 u106 106),Z1280,Z1280⟩,⟨Z2319,Z5503,Z2319,Z2319⟩,⟨Z3085,(R Z7048 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z658 79),(R Z4076 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 Z1504 32),Z4901,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2514 49),(R Z5838 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3225,(R (R Z7313 u88 88) u104 104),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3463,(R Z7642 u92 92),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4356,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z5069,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u113 Z2744 113),Z6519,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3701,(R (R Z7765 u34 34) u98 98),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u86 Z1110 86),(R Z4664 u106 106),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2214,Z5288,Z2214,Z2214⟩,⟨(R u49 Z2921 49),(R Z6800 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z470,Z3885,Z470,Z470⟩,⟨Z1350,Z4783,Z1350,Z1350⟩,⟨Z2352,(R Z5634 u106 106),Z2352,Z2352⟩,⟨Z3114,(R (R Z7132 u34 34) u98 98),Z3114,Z3114⟩⟩,⟨⟨Z704,Z4122,Z704,Z704⟩,⟨(R u32 Z1624 32),(R Z4924 u76 76),(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u113 Z2537 113),Z5855,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3248 127),(R Z7400 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3525,(R (R Z7672 u92 92) u104 104),(R u65 Z130 65)⟩,⟨Z951,(R Z4444 u106 106),Z951,Z951⟩,⟨(R Z2027 u104 104),Z5125,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R (R Z6555 u34 34) u98 98),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3745,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1151 u31 31),Z4700,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u36 Z2244 36),Z5309,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z2977,(R (R (R Z6841 u34 34) u98 98) u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z551 79),Z3990,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 Z1400 32),Z4835,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u102 Z2389 102),Z5683,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3163 127),(R (R (R (R Z7205 u34 34) u82 82) u88 88) u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z723,Z4174,Z723,Z723⟩,⟨(R u36 Z1773 36),(R Z4963 u76 76),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2598 49),(R Z5907 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7485,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3594,Z7699,(R (R Z191 u76 76) u100 100)⟩,⟨Z977,Z4492,Z977,Z977⟩,⟨Z2087,Z5179,Z2087,Z2087⟩,⟨(R u127 Z2834 127),Z6663,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z375,Z3814,Z375,Z375⟩,⟨(R u32 Z1199 32),(R Z4736 u76 76),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u36 Z2260 36),Z5484,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u63 Z3030 63),(R Z6954 u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z589,Z4038,Z589,Z589⟩,⟨Z1478,(R Z4883 u106 106),Z1478,Z1478⟩,⟨Z2476,(R Z5821 u106 106),Z2476,Z2476⟩,⟨Z3200,(R (R (R Z7251 u34 34) u82 82) u98 98),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z746 79),(R Z4228 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1835 36),(R (R Z5029 u76 76) u106 106),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u36 Z2664 36),Z6151,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3320,(R Z7521 u88 88),Z3320,Z3320⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39337 ok39337)
