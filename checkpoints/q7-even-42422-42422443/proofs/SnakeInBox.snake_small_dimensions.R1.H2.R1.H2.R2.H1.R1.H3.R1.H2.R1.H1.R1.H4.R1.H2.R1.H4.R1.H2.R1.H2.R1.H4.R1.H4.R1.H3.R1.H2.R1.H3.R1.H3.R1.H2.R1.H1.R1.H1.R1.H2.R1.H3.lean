import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s26189 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424627) (lf 57349) (lf 57349)) (node (lf 12282355879) (lf 8043699260418551283784) (lf 12282355879) (lf 12282355879)) (node (lf 51132458639373) (lf 1564776) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194343) (lf 8707836073776157229098) (lf 16175194343) (lf 16175194343))) (node (node (lf 13490004101) (lf 14631067738) (lf 13490004101) (lf 13490004101)) (node (lf 133603213631667) (lf 860264503768612872) (lf 133603213631667) (lf 133603213631667)) (node (lf 65426915254343) (lf 7969885227341442498568) (lf 65426915254343) (lf 65426915254343)) (node (lf 2039929) (lf 882808888037507132) (lf 2039929) (lf 2039929))) (node (node (lf 10109185075051814371347) (lf 927827290783072284) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 9224227823600260169882) (lf 115461539381284) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555767837) (lf 9002893890470824935436) (lf 53332555767837) (lf 53332555767837)) (node (lf 3195139) (lf 9002956974950468698186) (lf 3195139) (lf 3195139))) (node (node (lf 10537361549) (lf 8043744285419708792884) (lf 10537361549) (lf 10537361549)) (node (lf 98531217821735768159698950) (lf 122610042732600) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564549) (lf 1062957271447273508) (lf 7852564549) (lf 7852564549)) (lf 3260741))) (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (node (lf 1053944579064422562) (lf 119860189937736) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 990904631520952460) (lf 118760074444888) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140753663541484) (lf 8707755013380910923826) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13624500363) (lf 7084360451406527102992) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864357) (lf 12818907144) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798001593970114710) (lf 1098953083654569992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905708437720) (lf 8117540273311982485564) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12147990661) (lf 102266258800686) (lf 12147990661) (lf 12147990661)) (node (lf 864795044787683484) (lf 14966636582) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 794719) (lf 8117540246923703418892) (lf 794719) (lf 794719)) (node (lf 3457297) (lf 134156257230956) (lf 3457297) (lf 3457297))) (node (node (lf 221199) (lf 1116992771199762486) (lf 221199) (lf 221199)) (node (lf 57729259987013) (lf 1062954528037240892) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 118754235842596) (lf 16577781927) (lf 16577781927)) (lf 3359055))) (node (node (node (lf 1155205) (lf 100066497560630) (lf 1155205) (lf 1155205)) (node (lf 1351139264657915916) (lf 136353133035596) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 1071978770998018190) (lf 846751500763168776) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315699) (lf 1098981670956531768) (lf 16846315699) (lf 16846315699))) (node (node (lf 918820095555379338) (lf 918813494458548240) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 135801968320663) (lf 1004411577950584844) (lf 135801968320663) (lf 135801968320663)) (node (lf 136904298930391) (lf 7231889365801174908940) (lf 136904298930391) (lf 136904298930391)) (node (lf 909407) (lf 118760409858116) (lf 909407) (lf 909407))) (node (node (lf 1319049) (lf 131953073193006) (lf 1319049) (lf 1319049)) (node (lf 11806492703664705568800) (lf 1004423674591936554) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9445746397716005191840) (lf 990885382684229668) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3211559)) (node (node (lf 1826967) (lf 123157785346106) (lf 1826967) (lf 1826967)) (node (lf 972888033719779464) (lf 1062972120760156228) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7181262891) (lf 108862791794726) (lf 7181262891) (lf 7181262891)) (lf 3359067))) (node (node (node (lf 7305658333200028598407) (lf 109964249694280) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1581231) (lf 1117012562409111636) (lf 1581231) (lf 1581231)) (node (lf 981902380672499858) (lf 801715507442368520) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 134706416615604) (lf 852024) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 13892706439) (lf 98966515908636) (lf 13892706439) (lf 13892706439)) (node (lf 94905178124558541550665754) (lf 105015306240036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733439131) (lf 76972793724940) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445859000902036996286) (lf 1062957271447568452) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550627475) (lf 7527172400960118521908) (lf 12550627475) (lf 12550627475)) (node (lf 97926681079912863791333380) (lf 1004423675128807474) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 6979780644) (lf 1892547) (lf 1892547)) (lf 3326265)) (node (node (lf 1843361) (lf 963875879145603136) (lf 1843361) (lf 1843361)) (node (lf 129206375243915) (lf 1004418179181199434) (lf 129206375243915) (lf 129206375243915)) (node (lf 13429734148749317144652) (lf 7231970447087142141994) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3309923)))) (node (node (node (node (lf 548869) (lf 3342709) (lf 548869) (lf 548869)) (node (lf 15503646887) (lf 112163608428616) (lf 15503646887) (lf 15503646887)) (node (lf 12249124504285601103884) (lf 15838576735) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040911055) (lf 846774590507515954) (lf 16040911055) (lf 16040911055))) (node (node (lf 1646729) (lf 15033983072) (lf 1646729) (lf 1646729)) (node (lf 8929043885775664726162) (lf 1004393985495842824) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151126) (lf 115457848393736) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926621122617) (lf 7969885255928744820796) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1728659) (lf 10469670940) (lf 1728659) (lf 1728659)) (node (lf 35738222026781) (lf 122610311200804) (lf 35738222026781) (lf 35738222026781)) (node (lf 105180088500219139439820828) (lf 8707754992490189996044) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3293443) (lf 14093713490) (lf 3293443) (lf 3293443))) (node (node (lf 10805813389) (lf 119858847760436) (lf 10805813389) (lf 10805813389)) (node (lf 127008023060679) (lf 129757338239032) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676933) (lf 108858631045156) (lf 15906676933) (lf 15906676933)) (lf 3211591))) (node (node (node (lf 1335443) (lf 13087408144) (lf 1335443) (lf 1335443)) (node (lf 4093992997) (lf 131954818023496) (lf 4093992997) (lf 4093992997)) (node (lf 1062970472097415308) (lf 1098999268176199772) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7852679219) (lf 11946229810) (lf 7852679219) (lf 7852679219))) (node (node (lf 5167521805) (lf 7084369458605781860368) (lf 5167521805) (lf 5167521805)) (node (lf 16443154611) (lf 105012488110088) (lf 16443154611) (lf 16443154611)) (node (lf 66526426882133) (lf 846753699786424332) (lf 66526426882133) (lf 66526426882133)) (node (lf 8255135803) (lf 990895279094595644) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237139) (lf 105564793733166) (lf 1237139) (lf 1237139)) (node (lf 103916332548252) (lf 1099000915765919782) (lf 103916332548252) (lf 103916332548252)) (node (lf 1843423) (lf 8707854071681992327180) (lf 1843423) (lf 1843423)) (node (lf 3375389) (lf 9003002015344788996178) (lf 3375389) (lf 3375389))) (node (node (lf 86441664369572614215221262) (lf 9150666024534118629430) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729259986953) (lf 891820491177246788) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642341) (lf 1062970465587003428) (lf 66528037642341) (lf 66528037642341)) (lf 3539279))) (node (node (node (lf 2617319431) (lf 12215148598) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594852366) (lf 1117005965339295822) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63227757764691) (lf 972852292208590856) (lf 63227757764691) (lf 63227757764691)) (node (lf 66528306159701) (lf 972885277557686328) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1140973579) (lf 1008885487811330064) (lf 1140973579) (lf 1140973579)) (node (lf 1107989974220062870) (lf 9396019212) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711885015) (lf 8117333081340843999244) (lf 16711885015) (lf 16711885015)) (node (lf 2105583) (lf 134153572876356) (lf 2105583) (lf 2105583))) (node (node (lf 118757994446984) (lf 819754093865517108) (lf 118757994446984) (lf 118757994446984)) (node (lf 565315) (lf 105015306289202) (lf 565315) (lf 565315)) (node (lf 942181) (lf 846774590507466788) (lf 942181) (lf 942181)) (lf 3375405)) (node (node (lf 2214830097) (lf 900825484228100160) (lf 2214830097) (lf 2214830097)) (node (lf 50033081294923) (lf 13289119814) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726059) (lf 11140923430) (lf 15906726059) (lf 15906726059)) (lf 3277149))) (node (node (node (lf 9740205138888510980100) (lf 13423370312) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1974465) (lf 16107044948) (lf 1974465) (lf 1974465)) (node (lf 48933972369477) (lf 7305757404690416893960) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147447) (lf 990907372917112888) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143082815497) (lf 9150449837458353291292) (lf 18143082815497) (lf 18143082815497)) (node (lf 138001394393267) (lf 105015977410596) (lf 138001394393267) (lf 138001394393267)) (node (lf 8191345281055680184474) (lf 7969840193544191967244) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657969249) (lf 120959567364166) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698373275) (lf 8265042163909842763828) (lf 14698373275) (lf 14698373275)) (node (lf 112713432342661) (lf 105015977410616) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 12616957988) (lf 1925283) (lf 1925283)) (lf 3522875)) (node (node (lf 1335331) (lf 8265105220901695832128) (lf 1335331) (lf 1335331)) (node (lf 8043708269824413548682) (lf 1062960575552520266) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131957302051044) (lf 8707709972986590625834) (lf 131957302051044) (lf 131957302051044)) (lf 3260777)))) (node (node (node (node (lf 155659) (lf 3506553) (lf 155659) (lf 155659)) (node (lf 1360008) (lf 981894675970031688) (lf 1360008) (lf 1360008)) (node (lf 130306960629963) (lf 16375513183) (lf 130306960629963) (lf 130306960629963)) (node (lf 1974385) (lf 1098976173398360114) (lf 1974385) (lf 1974385))) (node (node (lf 9597722763) (lf 16644333688) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286643) (lf 105012487716872) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804250415303) (lf 129751499767816) (lf 135804250415303) (lf 135804250415303)) (node (lf 66527500640313) (lf 7969903270327254335548) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161240211) (lf 131951865233436) (lf 14161240211) (lf 14161240211)) (node (lf 4362575925) (lf 134153237332004) (lf 4362575925) (lf 4362575925)) (node (lf 123709890977949) (lf 115458116829196) (lf 123709890977949) (lf 123709890977949)) (node (lf 3383707) (lf 14496366680) (lf 3383707) (lf 3383707))) (node (node (lf 14832345229) (lf 7379562420672666271798) (lf 14832345229) (lf 14832345229)) (node (lf 127008023044231) (lf 1004410481660166204) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449944167) (lf 14496235556) (lf 7449944167) (lf 7449944167)) (lf 3342663))) (node (node (node (lf 2483101701) (lf 11678277678) (lf 2483101701) (lf 2483101701)) (node (lf 7315365931) (lf 981896874993287244) (lf 7315365931) (lf 7315365931)) (node (lf 12322920488879339945998) (lf 630578717038575624) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 111830139851395719213236274) (lf 8707836078174203740210) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 112709673787531) (lf 9150449830861283524624) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339772796967) (lf 1098983321566609416) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287332425) (lf 972854491231846412) (lf 53332287332425) (lf 53332287332425)) (node (lf 16846250171) (lf 1098981670956892220) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159251) (lf 8265042160611307880494) (lf 12282159251) (lf 12282159251)) (node (lf 516143) (lf 882810541734133802) (lf 516143) (lf 516143)) (node (lf 1843297) (lf 801734195516096548) (lf 1843297) (lf 1843297)) (node (lf 3473695) (lf 1098997064119681112) (lf 3473695) (lf 3473695))) (node (node (lf 1564833) (lf 105565599039546) (lf 1564833) (lf 1564833)) (node (lf 57730333745161) (lf 13154902084) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282196222757368004680) (lf 1099008059235991588) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3277139))) (node (node (node (lf 10134560903) (lf 1116994973108994106) (lf 10134560903) (lf 10134560903)) (node (lf 16040452267) (lf 9150593980134220103758) (lf 16040452267) (lf 16040452267)) (node (lf 63228026183699) (lf 91268592222216) (lf 63228026183699) (lf 63228026183699)) (node (lf 112434528969722038816768052) (lf 1098986069003108408) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5301985295) (lf 123154966773776) (lf 5301985295) (lf 5301985295)) (node (lf 66524816023607) (lf 122604942589964) (lf 66524816023607) (lf 66524816023607)) (node (lf 1117015867454570696) (lf 6936777489418304241676) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2056431) (lf 9002956971651933814852) (lf 2056431) (lf 2056431))) (node (node (lf 3959644179) (lf 7084387492795500675124) (lf 3959644179) (lf 3959644179)) (node (lf 1614019) (lf 882810542271004722) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 97863514603556) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408175)) (node (node (lf 6509830161) (lf 8855337980866691924032) (lf 6509830161) (lf 6509830161)) (node (lf 99740291179273090748661770) (lf 1004418178912763974) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250155) (lf 6936777505910978658346) (lf 16846250155) (lf 16846250155)) (lf 3440993))) (node (node (node (lf 1188989885118226436) (lf 13825761358) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 32439284441139) (lf 9150593984532266614870) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158341) (lf 8707709954294892953608) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130775) (lf 1098999263142838328) (lf 16712130775) (lf 16712130775))) (node (node (lf 1224996691971768328) (lf 900805693018800156) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 102816351084699) (lf 122608700391460) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810525) (lf 9002857861673805905932) (lf 1810525) (lf 1810525)) (node (lf 17249018081) (lf 972886378143219782) (lf 17249018081) (lf 17249018081))) (node (node (lf 51129505521677) (lf 8043699249423435006004) (lf 51129505521677) (lf 51129505521677)) (node (lf 1026930679425286276) (lf 108864469516344) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 1062952873400696868) (lf 1876069) (lf 1876069)) (lf 3440961)) (node (node (lf 417827) (lf 9150593972437638709312) (lf 417827) (lf 417827)) (node (lf 1679437) (lf 14093639762) (lf 1679437) (lf 1679437)) (node (lf 131957302001868) (lf 8707755008982864412714) (lf 131957302001868) (lf 131957302001868)) (lf 3244397)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 90068884532267569981440010) (lf 8043744296414825070664) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793800333) (lf 1004423677276291154) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657395039200723048) (lf 107764085456946) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11476787339) (lf 85771570872336) (lf 11476787339) (lf 11476787339)) (node (lf 64325524299827) (lf 891817738707189768) (lf 64325524299827) (lf 64325524299827)) (node (lf 9076798002144061571270) (lf 972852293282758664) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956283609) (lf 12617318460) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12147990675) (lf 98967723868206) (lf 12147990675) (lf 12147990675)) (node (lf 106115557187765) (lf 1004410480183771174) (lf 106115557187765) (lf 106115557187765)) (node (lf 1008927827197264028) (lf 129751768203276) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3326217) (lf 129757136912476) (lf 3326217) (lf 3326217))) (node (node (lf 270363) (lf 105565330604086) (lf 270363) (lf 270363)) (node (lf 8486466154191170060422) (lf 14966816828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 16375513124) (lf 6912794663) (lf 6912794663)) (lf 3260747))) (node (node (node (lf 4630814725) (lf 13087703092) (lf 4630814725) (lf 4630814725)) (node (lf 7315169293) (lf 13690896460) (lf 7315169293) (lf 7315169293)) (node (lf 131405532717199) (lf 76974940848136) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662515) (lf 12616958008) (lf 16443662515) (lf 16443662515))) (node (node (lf 112710479093893) (lf 900799095949033488) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424633258023) (lf 860280996711710732) (lf 65424633258023) (lf 65424633258023)) (node (lf 103972048137830297584173128) (lf 6936723446222775697420) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1056879) (lf 111063828348996) (lf 1056879) (lf 1056879))) (node (node (lf 14429905047) (lf 981880382318870574) (lf 14429905047) (lf 14429905047)) (node (lf 1564847) (lf 12819185706) (lf 1564847) (lf 1564847)) (node (lf 12987084341976450695200) (lf 891806189405683748) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3260709)) (node (node (lf 1564827) (lf 112162668904506) (lf 1564827) (lf 1564827)) (node (lf 119310502109321) (lf 1004418178778546244) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742795) (lf 97867675353126) (lf 7315742795) (lf 7315742795)) (lf 3424599))) (node (node (node (lf 13355835527) (lf 1116998271643877440) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971431) (lf 1117010363385823316) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438020455122562727954) (lf 8707628889501600137224) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136355885498596) (lf 13556596792) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 13892722831) (lf 95667980976156) (lf 13892722831) (lf 13892722831)) (node (lf 1405189058732695604) (lf 1099000914021089292) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 51133398212635) (lf 846753699786588172) (lf 51133398212635) (lf 51133398212635)) (node (lf 2023647) (lf 9002983993249698086980) (lf 2023647) (lf 2023647))) (node (node (lf 10537361555) (lf 864790090139303988) (lf 10537361555) (lf 10537361555)) (node (lf 1613893) (lf 1004413779524010034) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 107756703383588) (lf 1876163) (lf 1876163)) (lf 3195187)) (node (node (lf 12953329821) (lf 9150503900445091135552) (lf 12953329821) (lf 12953329821)) (node (lf 129206509478091) (lf 1098987173548294214) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129722712141) (lf 882798990016839722) (lf 62129722712141) (lf 62129722712141)) (lf 3539297))) (node (node (node (lf 13490004103) (lf 1335380) (lf 13490004103) (lf 13490004103)) (node (lf 102816619602099) (lf 136354072559706) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327672045637) (lf 7969876220142187741192) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781975) (lf 107764756545596) (lf 16577781975) (lf 16577781975))) (node (node (lf 720655664502898824) (lf 109961632350236) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7010609527555859234970) (lf 122609103093796) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398294605) (lf 7969876222341210996748) (lf 51133398294605) (lf 51133398294605)) (node (lf 17248821441) (lf 120959835799626) (lf 17248821441) (lf 17248821441))) (node (node (lf 10478164998020239958042) (lf 963869282075836468) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 98531217821735768226848834) (lf 778296) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047258149) (lf 945863679390810148) (lf 7047258149) (lf 7047258149)) (lf 3547567)) (node (node (lf 10773348927598900822020) (lf 136352327729216) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59929625469003) (lf 14967046232) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211023) (lf 11409358890) (lf 7584211023) (lf 7584211023)) (lf 3457393))))) (node (node (node (node (node (lf 90117) (lf 3178869) (lf 90117) (lf 90117)) (node (lf 11745419399) (lf 8265060189303468556360) (lf 11745419399) (lf 11745419399)) (node (lf 59928551661581) (lf 852063) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194319) (lf 9002983978956046925866) (lf 16175194319) (lf 16175194319))) (node (node (lf 13490004101) (lf 1080987066810892384) (lf 13490004101) (lf 13490004101)) (node (lf 133603213598867) (lf 1004379691844468744) (lf 133603213598867) (lf 133603213598867)) (node (lf 48934106488855) (lf 8117459179931387346952) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528440393833) (lf 8707746011679214305340) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1237139) (lf 963856087936303132) (lf 1237139) (lf 1237139)) (node (lf 1548349) (lf 122609640030244) (lf 1548349) (lf 1548349)) (node (lf 53332555702301) (lf 108861046964236) (lf 53332555702301) (lf 53332555702301)) (node (lf 3219847) (lf 8707854105766852788298) (lf 3219847) (lf 3219847))) (node (node (lf 12684861595) (lf 8265105214304626065460) (lf 12684861595) (lf 12684861595)) (node (lf 118211393167559) (lf 122610311200824) (lf 118211393167559) (lf 118211393167559)) (node (lf 7852564517) (lf 1098986069003108388) (lf 7852564517) (lf 7852564517)) (lf 3293509))) (node (node (node (lf 1597575) (lf 1335363) (lf 1597575) (lf 1597575)) (node (lf 1053937981793255562) (lf 9150593976835685220424) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1062962225558880396) (lf 1098997069152944216) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1990771) (lf 115460666966066) (lf 1990771) (lf 1990771))) (node (node (lf 7453250302387237781643) (lf 7379508356586416799760) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325524299813) (lf 9127583752) (lf 64325524299813) (lf 64325524299813)) (node (lf 1777753) (lf 765688905285795852) (lf 1777753) (lf 1777753)) (node (lf 140754200477912) (lf 972880880585080892) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 98966516678788) (lf 7379562416274619760686) (lf 98966516678788) (lf 98966516678788)) (node (lf 105565801365684) (lf 1004418176765280294) (lf 105565801365684) (lf 105565801365684)) (node (lf 778331) (lf 972854492306014220) (lf 778331) (lf 778331)) (node (lf 3490065) (lf 8117540285406610391122) (lf 3490065) (lf 3490065))) (node (node (lf 188431) (lf 12214501430) (lf 188431) (lf 188431)) (node (lf 40136939708425) (lf 1062972120223285308) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 1062968266563715108) (lf 15503777959) (lf 15503777959)) (lf 3440975))) (node (node (node (lf 13221601413) (lf 963870386754863158) (lf 13221601413) (lf 13221601413)) (node (lf 1351139265865924620) (lf 963883575726997582) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 8781650092016033906830) (lf 882780298319003656) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 891820483057057848) (lf 16309182643) (lf 16309182643))) (node (node (lf 918820095354028164) (lf 9150503874056812068880) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 855784546461073558) (lf 909832137485139980) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101272279) (lf 7305676342096147333132) (lf 15101272279) (lf 15101272279)) (node (lf 115457138689183988937637950) (lf 120959433146436) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1777825) (lf 136351119769646) (lf 1777825) (lf 1777825)) (node (lf 12953559201) (lf 105014769811498) (lf 12953559201) (lf 12953559201)) (node (lf 1153045214564941984) (lf 93465468026916) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3309863)) (node (node (lf 1564815) (lf 136351925076026) (lf 1564815) (lf 1564815)) (node (lf 118760746303624) (lf 1098986074036666436) (lf 118760746303624) (lf 118760746303624)) (node (lf 16040960235) (lf 115459861659686) (lf 16040960235) (lf 16040960235)) (lf 3391835))) (node (node (node (lf 1122313) (lf 963880284506996808) (lf 1122313) (lf 1122313)) (node (lf 1433745) (lf 14630469716) (lf 1433745) (lf 1433745)) (node (lf 1089988771729391762) (lf 9127264264) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136355885383860) (lf 15838576696) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 13892968591) (lf 9150422815860589019164) (lf 13892968591) (lf 13892968591)) (node (lf 94905178124558541550600218) (lf 122607492284452) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407855819) (lf 1062926485121597452) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658034801) (lf 1098986069003403332) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698111123) (lf 7600959377255090946100) (lf 14698111123) (lf 14698111123)) (node (lf 97926681115941660810297348) (lf 1062954527366152242) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 129749620293668) (lf 1892515) (lf 1892515)) (lf 3359035)) (node (node (lf 12953329809) (lf 1008911876090396736) (lf 12953329809) (lf 12953329809)) (node (lf 129207314800843) (lf 1004421477716131914) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507057873101) (lf 103365502009386) (lf 132507057873101) (lf 132507057873101)) (lf 3342691)))) (node (node (node (node (lf 90119) (lf 3252619) (lf 90119) (lf 90119)) (node (lf 15503515783) (lf 9150512912042392404040) (lf 15503515783) (lf 15503515783)) (node (lf 121509793849541) (lf 15839518828) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911023) (lf 11945836594) (lf 16040911023) (lf 16040911023))) (node (node (lf 1138699) (lf 1117024659922944112) (lf 1138699) (lf 1138699)) (node (lf 8929061900174174208146) (lf 860280996443275272) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 103367511432038939215052822) (lf 118756383326216) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306077785) (lf 8117459208518689669180) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12013723795) (lf 8265123215508996046876) (lf 12013723795) (lf 12013723795)) (node (lf 4094124085) (lf 12818645028) (lf 4094124085) (lf 4094124085)) (node (lf 12839366271999406604316) (lf 111060070252556) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3318163) (lf 129756465823826) (lf 3318163) (lf 3318163))) (node (node (lf 12684894365) (lf 123157382692916) (lf 12684894365) (lf 12684894365)) (node (lf 118210990497927) (lf 134153237332024) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 1062958370958917668) (lf 16443547845) (lf 16443547845)) (lf 3227975))) (node (node (node (lf 7158066364012550996100) (lf 819744752848519196) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2885984269) (lf 136352864600136) (lf 2885984269) (lf 2885984269)) (node (lf 1695823) (lf 129755190755432) (lf 1695823) (lf 1695823)) (node (lf 7986896947) (lf 129754318340146) (lf 7986896947) (lf 7986896947))) (node (node (lf 5167620109) (lf 9150404794865009737744) (lf 5167620109) (lf 5167620109)) (node (lf 16443220149) (lf 74773770788872) (lf 16443220149) (lf 16443220149)) (node (lf 53332287348809) (lf 882782497342259212) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846315739) (lf 8707854098070271393852) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237127) (lf 7527172397661583638574) (lf 1237127) (lf 1237127)) (node (lf 105565801316508) (lf 860285396771553322) (lf 105565801316508) (lf 105565801316508)) (node (lf 1827035) (lf 1062926485121990668) (lf 1827035) (lf 1827035)) (node (lf 3391773) (lf 9003074072938827055186) (lf 3391773) (lf 3391773))) (node (node (lf 1319067) (lf 136351656640566) (lf 1319067) (lf 1319067)) (node (lf 57730333745221) (lf 1004411581708681284) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642313) (lf 1098999263142838308) (lf 66528037642313) (lf 66528037642313)) (lf 3162451))) (node (node (node (lf 4764803079) (lf 927843788759089210) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594819598) (lf 8855419053356566134862) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63228026200147) (lf 990866690986508296) (lf 63228026200147) (lf 63228026200147)) (node (lf 66528305913909) (lf 990899676335603768) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1140973575) (lf 1116971880478834704) (lf 1140973575) (lf 1140973575)) (node (lf 9076653868811560468630) (lf 14966423564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272265) (lf 765688909446594572) (lf 15101272265) (lf 15101272265)) (node (lf 2105567) (lf 7969939303522319876164) (lf 2105567) (lf 2105567))) (node (node (lf 1269787) (lf 8264961099116549947444) (lf 1269787) (lf 1269787)) (node (lf 581699) (lf 122607492333618) (lf 581699) (lf 581699)) (node (lf 876647) (lf 11945787428) (lf 876647) (lf 876647)) (lf 3391789)) (node (node (lf 4362346525) (lf 7896107289032050409536) (lf 4362346525) (lf 4362346525)) (node (lf 58829174317131) (lf 13288333382) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040943819) (lf 129753513033766) (lf 16040943819) (lf 16040943819)) (lf 3318163))) (node (node (node (lf 9740205138888510980100) (lf 13691543628) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1974417) (lf 16643981396) (lf 1974417) (lf 1974417)) (node (lf 64327403610195) (lf 103363220307976) (lf 64327403610195) (lf 64327403610195)) (node (lf 7986667575) (lf 1098993765584617528) (lf 7986667575) (lf 7986667575))) (node (node (lf 10035172900632860393480) (lf 105563585773596) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 103916399583387) (lf 103360468844580) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675162) (lf 8117414146134136815628) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8657969217) (lf 13288407110) (lf 8657969217) (lf 8657969217))) (node (node (lf 8043618171440365453450) (lf 8855337974269622157364) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1026932878649893058) (lf 122608163455032) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990851) (lf 972880879511109668) (lf 1990851) (lf 1990851)) (lf 3350935)) (node (node (lf 303139) (lf 9150548936441364922432) (lf 303139) (lf 303139)) (node (lf 8634004080183119200394) (lf 1098989372571549770) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080994218402152652) (lf 9002857878166480322602) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3309929)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 1008916274136907848) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 16376389748) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856946281) (lf 103366038880306) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10403029131) (lf 6641530507245635469328) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579237) (lf 122604673761288) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441649815) (lf 134149546344456) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955258445950812216) (lf 9002920938456868274236) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161436819) (lf 136349911810076) (lf 14161436819) (lf 14161436819)) (node (lf 35738221977629) (lf 134155384815652) (lf 35738221977629) (lf 35738221977629)) (node (lf 121510733389981) (lf 118756651761676) (lf 121510733389981) (lf 121510733389981)) (node (lf 3211529) (lf 129756868477016) (lf 3211529) (lf 3211529))) (node (node (lf 14832607389) (lf 864791189650931766) (lf 14832607389) (lf 14832607389)) (node (lf 8486466157489772093634) (lf 891817742196850748) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047274567) (lf 14764703780) (lf 7047274567) (lf 7047274567)) (lf 3162443))) (node (node (node (lf 4630585349) (lf 13087653934) (lf 4630585349) (lf 4630585349)) (node (lf 7315218445) (lf 1008918473160163404) (lf 7315218445) (lf 7315218445)) (node (lf 12322920488879339913230) (lf 6272523563778688778248) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577896691) (lf 1062947375842918450) (lf 16577896691) (lf 16577896691))) (node (node (lf 112710479093899) (lf 105562780467216) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339772796951) (lf 105012755988492) (lf 31339772796951) (lf 31339772796951)) (node (lf 66526963769429) (lf 990868890009763852) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846119099) (lf 108864805060676) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 9150485876150976970798) (lf 14429642899) (lf 14429642899)) (node (lf 1581247) (lf 882798991828877354) (lf 1581247) (lf 1581247)) (node (lf 12987084341976450695256) (lf 93462246801444) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3490079) (lf 9003074076237361938520) (lf 3490079) (lf 3490079))) (node (node (lf 1826977) (lf 900822185693216826) (lf 1826977) (lf 1826977)) (node (lf 119310502125765) (lf 13154115652) (lf 119310502125765) (lf 119310502125765)) (node (lf 13282196226605860044872) (lf 6567806593440074252326) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3293523))) (node (node (node (lf 11208302727) (lf 12483584058) (lf 11208302727) (lf 11208302727)) (node (lf 11745419407) (lf 136353267253326) (lf 11745419407) (lf 11745419407)) (node (lf 102158438020456222141603906) (lf 765686707202113544) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724904574675183108148) (lf 13288128568) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9731956875) (lf 131951059927056) (lf 9731956875) (lf 9731956875)) (node (lf 66524816023605) (lf 1062954524816015372) (lf 66524816023605) (lf 66524816023605)) (node (lf 1794139) (lf 97865930522636) (lf 1794139) (lf 1794139)) (node (lf 2056415) (lf 8117540277710028996676) (lf 2056415) (lf 2056415))) (node (node (lf 6107127827) (lf 7379535397975390371892) (lf 6107127827) (lf 6107127827)) (node (lf 1630403) (lf 882803389875388466) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 1062947375842476068) (lf 1892581) (lf 1892581)) (lf 3506479)) (node (node (lf 6510092321) (lf 9150485886046581620800) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233316286277107722) (lf 1004421477447696454) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15772246187) (lf 97867943788586) (lf 15772246187) (lf 15772246187)) (lf 3473761))) (node (node (node (lf 9731907719) (lf 117660831105108) (lf 9731907719) (lf 9731907719)) (node (lf 63225878437907) (lf 123159664394326) (lf 63225878437907) (lf 63225878437907)) (node (lf 51133264076869) (lf 7305793433487435923464) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130743) (lf 129749620686904) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956877) (lf 7896107269240841109532) (lf 9731956877) (lf 9731956877)) (node (lf 138001260109995) (lf 108864469516324) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555817045) (lf 7305793435686459179020) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249018049) (lf 9002983994349209714758) (lf 17249018049) (lf 17249018049))) (node (node (lf 51131384569869) (lf 8265060178308352278580) (lf 51131384569869) (lf 51131384569869)) (node (lf 1026932878448541828) (lf 122608834625592) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315726437) (lf 1098981670956531748) (lf 7315726437) (lf 7315726437)) (lf 3473729)) (node (node (lf 1368227) (lf 123158187999296) (lf 1368227) (lf 1368227)) (node (lf 51132458688581) (lf 14966997074) (lf 51132458688581) (lf 51132458688581)) (node (lf 1957999) (lf 115460130095146) (lf 1957999) (lf 1957999)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (node (lf 102816082649227) (lf 8265105225299742343240) (lf 102816082649227) (lf 102816082649227)) (node (lf 130305886822541) (lf 1062964973599031378) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657395039200706664) (lf 108863597101106) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13624270987) (lf 7379481334988652527632) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412517) (lf 1004411577682149384) (lf 64324987412517) (lf 64324987412517)) (node (lf 8191327264458147414166) (lf 9002983960264349253640) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315284696) (lf 129754989428796) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1286277) (lf 7084369475098456277038) (lf 1286277) (lf 1286277)) (node (lf 106115557187741) (lf 1004413778718703654) (lf 106115557187741) (lf 106115557187741)) (node (lf 123160135155868) (lf 134149814779916) (lf 123160135155868) (lf 123160135155868)) (node (lf 3244301) (lf 134155183489116) (lf 3244301) (lf 3244301))) (node (node (lf 270351) (lf 900819986669961270) (lf 270351) (lf 270351)) (node (lf 8486466157489704943750) (lf 1004418178241675324) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 990907372917112868) (lf 16040911047) (lf 16040911047)) (lf 3293515))) (node (node (node (lf 9463472261) (lf 837769597188259894) (lf 9463472261) (lf 9463472261)) (node (lf 7315365901) (lf 119860458373196) (lf 7315365901) (lf 7315365901)) (node (lf 1071978770998051014) (lf 8707493781512778776584) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880275) (lf 972880879511109688) (lf 16577880275) (lf 16577880275))) (node (node (lf 702640716170477700) (lf 8265042144118633463824) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 65424633159703) (lf 122604942196748) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691792317210438565960) (lf 91268860657676) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1056863) (lf 8117477227315245695044) (lf 1056863) (lf 1056863))) (node (node (lf 1237129) (lf 11677630510) (lf 1237129) (lf 1237129)) (node (lf 1581121) (lf 11409285162) (lf 1581121) (lf 1581121)) (node (lf 12987084341976450662432) (lf 11408850980) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3309861)) (node (node (lf 1826971) (lf 1116994970223018042) (lf 1826971) (lf 1826971)) (node (lf 118760746303684) (lf 1004421477313478724) (lf 118760746303684) (lf 118760746303684)) (node (lf 7315742763) (lf 11140530214) (lf 7315742763) (lf 7315742763)) (lf 3211609))) (node (node (node (lf 11208417415) (lf 12886237248) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971407) (lf 14362001492) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438020456222074355730) (lf 7305712368694143107080) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1117027414004498612) (lf 14093533240) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 11745222795) (lf 7379508363183486566428) (lf 11745222795) (lf 11745222795)) (node (lf 1531963) (lf 122606686879780) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 882782497342423052) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023615) (lf 990899677141106756) (lf 2023615) (lf 2023615))) (node (node (lf 10537361547) (lf 8265006135112823734324) (lf 10537361547) (lf 10537361547)) (node (lf 46734412128261) (lf 12819251250) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876131) (lf 458788) (lf 1876131) (lf 1876131)) (lf 3178809)) (node (node (lf 15100813469) (lf 112163071557696) (lf 15100813469) (lf 15100813469)) (node (lf 113813212455051) (lf 1099000917913403462) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584194667) (lf 11408965674) (lf 7584194667) (lf 7584194667)) (lf 3162467))) (node (node (node (lf 13490004103) (lf 1008923977362178134) (lf 13490004103) (lf 13490004103)) (node (lf 100617462112403) (lf 131956428636256) (lf 100617462112403) (lf 100617462112403)) (node (lf 12544308438262711230546) (lf 8117450172732132589576) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16577781943) (lf 7748515319844572790844) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 918820091528314908) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029098) (lf 1564708) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398294557) (lf 8117450174931155845132) (lf 51133398294557) (lf 51133398294557)) (node (lf 1157561459784024256) (lf 13556842570) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 85837127663781805736280076) (lf 981883680853753908) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98530627489893313900199942) (lf 1826872) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852630117) (lf 972885277557686308) (lf 7852630117) (lf 7852630117)) (lf 3178821)) (node (node (lf 1368103) (lf 7600977402648716738632) (lf 1368103) (lf 1368103)) (node (lf 51132458688525) (lf 14764728412) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584210991) (lf 129753781469226) (lf 7584210991) (lf 7584210991)) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3195253) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 8855355999663247949896) (lf 15503581351) (lf 15503581351)) (node (lf 59929625468941) (lf 1826920) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943823) (lf 8707854088174666743850) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187977) (lf 1117015865977405536) (lf 1187977) (lf 1187977)) (node (lf 6863008549520194945170) (lf 105012487553032) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 65426781003847) (lf 891787499989942280) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440295481) (lf 9002893916859104002108) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1269907) (lf 1008892084881096732) (lf 1269907) (lf 1269907)) (node (lf 35738222026805) (lf 118760074313764) (lf 35738222026805) (lf 35738222026805)) (node (lf 51132995575837) (lf 7969885229540465754124) (lf 51132995575837) (lf 51132995575837)) (node (lf 3252619) (lf 118761349382226) (lf 3252619) (lf 3252619))) (node (node (lf 14832345243) (lf 117659824472116) (lf 14832345243) (lf 14832345243)) (node (lf 127007486189767) (lf 12818645048) (lf 127007486189767) (lf 127007486189767)) (node (lf 6778560549) (lf 13288128548) (lf 6778560549) (lf 6778560549)) (lf 3342661))) (node (node (node (lf 1204363) (lf 1008895936393117712) (lf 1204363) (lf 1204363)) (node (lf 1053944578863022218) (lf 123158724870216) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1062970472097464460) (lf 1099000919121363032) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8255348851) (lf 118759201898546) (lf 8255348851) (lf 8255348851))) (node (node (lf 1155085) (lf 8855247882485865283600) (lf 1155085) (lf 1155085)) (node (lf 12685058227) (lf 14966390792) (lf 12685058227) (lf 12685058227)) (node (lf 53332287348821) (lf 801717702841630732) (lf 53332287348821) (lf 53332287348821)) (node (lf 140754200461528) (lf 8707836083671761879100) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 1237015) (lf 8265006131814288850990) (lf 1237015) (lf 1237015)) (node (lf 864795044787683484) (lf 1004421475300212774) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 778327) (lf 8707836057283482812428) (lf 778327) (lf 778327)) (node (lf 3522833) (lf 8707836095766389784658) (lf 3522833) (lf 3522833))) (node (node (lf 516111) (lf 8265105215404137693238) (lf 516111) (lf 516111)) (node (lf 57730333745223) (lf 1098983325056270396) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108016365720617126) (lf 1098997064119549988) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3457359))) (node (node (node (lf 1613957) (lf 1080963977066709046) (lf 1613957) (lf 1613957)) (node (lf 1433647) (lf 981897974504915022) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 891787497707962376) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 13153894456) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 918820095555379332) (lf 8043708236831480463376) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1107989974220161190) (lf 1004413776973873164) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136903762043081) (lf 93467883945996) (lf 136903762043081) (lf 136903762043081)) (node (lf 2105595) (lf 13154189380) (lf 2105595) (lf 2105595))) (node (node (lf 1777801) (lf 6863008549512073887796) (lf 1777801) (lf 1777801)) (node (lf 17248559293) (lf 1062954526829281322) (lf 17248559293) (lf 17248559293)) (node (lf 1153045214564909216) (lf 1098971775351734308) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3326247)) (node (node (lf 1826959) (lf 7527172407557188288576) (lf 1826959) (lf 1826959)) (node (lf 118760746287240) (lf 1099000917779185732) (lf 118760746287240) (lf 118760746287240)) (node (lf 16846266603) (lf 118758396592166) (lf 16846266603) (lf 16846266603)) (lf 3178845))) (node (node (node (lf 40133315338245) (lf 1008916280780783688) (lf 40133315338245) (lf 40133315338245)) (node (lf 1974447) (lf 1117015860944044116) (lf 1974447) (lf 1974447)) (node (lf 1089990970752647314) (lf 1062924286098341896) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2023543) (lf 16375513144) (lf 2023543) (lf 2023543))) (node (node (lf 7600842263877932630150) (lf 102265050841116) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916399648939) (lf 12818251812) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003407790235) (lf 1098955282677432332) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658034785) (lf 9003074065242245660740) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550627467) (lf 900818887158333492) (lf 12550627467) (lf 12550627467)) (node (lf 97926681115943859833552900) (lf 1062972119552196658) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 134148203675684) (lf 1990891) (lf 1990891)) (lf 3391803)) (node (node (lf 15100813457) (lf 1116998268757901376) (lf 15100813457) (lf 15100813457)) (node (lf 129206509461643) (lf 1004423676739420234) (lf 129206509461643) (lf 129206509461643)) (node (lf 132507057823949) (lf 7969840210036866383914) (lf 132507057823949) (lf 132507057823949)) (lf 3178857)))) (node (node (node (node (lf 155655) (lf 3424633) (lf 155655) (lf 155655)) (node (lf 8486322024707295297670) (lf 113263120072776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886871749) (lf 16375513151) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040714415) (lf 972875381952938034) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033271307) (lf 16107462768) (lf 5033271307) (lf 5033271307)) (node (lf 8929061901273685835922) (lf 860285394489851912) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441748167) (lf 120955406614536) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528306077753) (lf 891816087292264508) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161207443) (lf 119857237147676) (lf 14161207443) (lf 14161207443)) (node (lf 33539064504349) (lf 129755190755364) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839352759550854397980) (lf 8117477196528920117260) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3326211) (lf 134154512400466) (lf 3326211) (lf 3326211))) (node (node (lf 14832378013) (lf 131953475846196) (lf 14832378013) (lf 14832378013)) (node (lf 127008023109831) (lf 134155384815672) (lf 127008023109831) (lf 127008023109831)) (node (lf 134156258156740) (lf 13556596772) (lf 134156258156740) (lf 134156258156740)) (lf 3260743))) (node (node (node (lf 1089541) (lf 10940022812) (lf 1089541) (lf 1089541)) (node (lf 7315218469) (lf 927853679062138956) (lf 7315218469) (lf 7315218469)) (node (lf 61028197556295) (lf 134153237332072) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255332403) (lf 134152364916786) (lf 8255332403) (lf 8255332403))) (node (node (lf 81000833945388945089052676) (lf 7379535378184181071888) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134153036538034) (lf 1062954524547579912) (lf 134153036538034) (lf 134153036538034)) (node (lf 66526963769431) (lf 891789696731217932) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846315707) (lf 9003002003250161090620) (lf 16846315707) (lf 16846315707))) (node (node (lf 1499287) (lf 7600959373956556062766) (lf 1499287) (lf 1499287)) (node (lf 532543) (lf 105014769418282) (lf 532543) (lf 532543)) (node (lf 1827031) (lf 1098955282677825548) (lf 1827031) (lf 1827031)) (node (lf 3490077) (lf 9003002018643323879512) (lf 3490077) (lf 3490077))) (node (node (lf 1319063) (lf 7379562422871689527354) (lf 1319063) (lf 1319063)) (node (lf 48933166948361) (lf 909834883244310596) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282196226605860044900) (lf 129749620686884) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3195219))) (node (node (node (lf 4765048839) (lf 1008908582051905594) (lf 4765048839) (lf 4765048839)) (node (lf 11745452199) (lf 119860592590926) (lf 11745452199) (lf 11745452199)) (node (lf 50033483997203) (lf 74773770305544) (lf 50033483997203) (lf 50033483997203)) (node (lf 13724918087124272316500) (lf 107759119401016) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3154255887) (lf 9664364560) (lf 3154255887) (lf 3154255887)) (node (lf 35737953558581) (lf 945860934504169484) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711950553) (lf 9002776796880513089548) (lf 16711950553) (lf 16711950553)) (node (lf 2105535) (lf 8117513256112264724548) (lf 2105535) (lf 2105535))) (node (node (lf 3959660571) (lf 8855256909476329340980) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 860290894866645042) (lf 614467) (lf 614467)) (node (lf 942183) (lf 972875381952888868) (lf 942183) (lf 942183)) (lf 3457325)) (node (node (lf 6509830173) (lf 8043681241621995257920) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233317385855918146) (lf 14966898758) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943787) (lf 134151559610406) (lf 16040943787) (lf 16040943787)) (lf 3375457))) (node (node (node (lf 1188989884648439812) (lf 1008919577168183374) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 131954281660560) (lf 8265123247394833252438) (lf 131954281660560) (lf 131954281660560)) (node (lf 51132995625029) (lf 8117414143935113560072) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130803) (lf 118754235842616) (lf 16712130803) (lf 16712130803))) (node (node (lf 1224996691971784716) (lf 7527172387765978988572) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 138001394393259) (lf 122608163455012) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029609626) (lf 846753702739410956) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657838145) (lf 129755660517446) (lf 8657838145) (lf 8657838145))) (node (node (lf 1286173) (lf 109963242962996) (lf 1286173) (lf 1286173)) (node (lf 918844288368394372) (lf 107764957872184) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990819) (lf 990895278289027108) (lf 1990819) (lf 1990819)) (lf 3375425)) (node (node (lf 319523) (lf 117660629778496) (lf 319523) (lf 319523)) (node (lf 8634058123378647646346) (lf 1099000918181838922) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131957302051020) (lf 107763548586026) (lf 131957302051020) (lf 131957302051020)) (lf 3342697)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 3959808043) (lf 1117002666804412488) (lf 3959808043) (lf 3959808043)) (node (lf 130305886871693) (lf 972892981051457618) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657386792662171752) (lf 7969840214434912895026) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11476770955) (lf 7379400270195359711248) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864371) (lf 846751503112175624) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116164807) (lf 8117513223126915891208) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445145505848) (lf 118759872987196) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1286291) (lf 6715425586424339398702) (lf 1286291) (lf 1286291)) (node (lf 4362575901) (lf 1004400584578973734) (lf 4362575901) (lf 4362575901)) (node (lf 123709890863261) (lf 120955675049996) (lf 123709890863261) (lf 123709890863261)) (node (lf 3227913) (lf 134154915053656) (lf 3227913) (lf 3227913))) (node (node (lf 121508719730829) (lf 8265006136212335362102) (lf 121508719730829) (lf 121508719730829)) (node (lf 7896134315035445444742) (lf 1004411581171810364) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047274535) (lf 852004) (lf 7047274535) (lf 7047274535)) (lf 3195211))) (node (node (node (lf 2483134469) (lf 981883680853491747) (lf 2483134469) (lf 2483134469)) (node (lf 4093943821) (lf 1080976068271833164) (lf 4093943821) (lf 4093943821)) (node (lf 131405532717255) (lf 6936606350433440595976) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 1098976173398753330) (lf 16846332147) (lf 16846332147))) (node (node (lf 112709673787525) (lf 7527172381168909221904) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339772698647) (lf 122604942032908) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426865737) (lf 76972793561100) (lf 66526426865737) (lf 66526426865737)) (node (lf 1130536563082215610) (lf 7969885260326791331908) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 12282159239) (lf 109962840309806) (lf 12282159239) (lf 12282159239)) (node (lf 1564859) (lf 891817740988891178) (lf 1564859) (lf 1564859)) (node (lf 12986944728738600517664) (lf 846770192460890148) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178789) (lf 1099008059235991656) (lf 3178789) (lf 3178789))) (node (node (lf 1269911) (lf 9150485882748046737466) (lf 1269911) (lf 1269911)) (node (lf 110514274869385) (lf 14966882372) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196226605860028488) (lf 765703199876530214) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3342675))) (node (node (node (lf 13355786375) (lf 1008911880586788928) (lf 13355786375) (lf 13355786375)) (node (lf 16040452263) (lf 981902372551442516) (lf 16040452263) (lf 16040452263)) (node (lf 102157552558725185994768402) (lf 6936741458422261956616) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905641320629) (lf 972886377069330488) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9731956871) (lf 136349106503696) (lf 9731956871) (lf 9731956871)) (node (lf 11511308769138242404404) (lf 1062972117002059788) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 51133398278219) (lf 801717706465624076) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056383) (lf 972885278631592004) (lf 2056383) (lf 2056383))) (node (node (lf 3959644171) (lf 102266661453876) (lf 3959644171) (lf 3959644171)) (node (lf 1663171) (lf 891817741525762098) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 1098976173398310948) (lf 1925349) (lf 1925349)) (lf 3522863)) (node (node (lf 1319069) (lf 109964048269376) (lf 1319069) (lf 1319069)) (node (lf 99740291233317385788735498) (lf 1004423676470984774) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234301610) (lf 9002812842170206535722) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490145))) (node (node (node (lf 9731907719) (lf 123158389325908) (lf 9731907719) (lf 9731907719)) (node (lf 92487031301390908245950482) (lf 136353804124246) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327672078421) (lf 107761266884616) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880279) (lf 1099008059235991608) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731940489) (lf 8265042150715703230492) (lf 9731940489) (lf 9731940489)) (node (lf 138001260109979) (lf 122608834625572) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555817037) (lf 7453367388276404027404) (lf 53332555817037) (lf 53332555817037)) (node (lf 17248952545) (lf 990900776652734534) (lf 17248952545) (lf 17248952545))) (node (node (lf 10478020867438799962124) (lf 112162266251316) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1630279) (lf 122609103093816) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 891820483057057828) (lf 7852597349) (lf 7852597349)) (lf 3506497)) (node (node (lf 1400995) (lf 9150666030031676768320) (lf 1400995) (lf 1400995)) (node (lf 59928551710789) (lf 14497079384) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584211051) (lf 118758665027626) (lf 7584211051) (lf 7584211051)) (lf 3375473)))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 129204361715851) (lf 9150548940839411433544) (lf 129204361715851) (lf 129204361715851)) (node (lf 130306960629901) (lf 1098993770618060882) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194349) (lf 7969885250431186681906) (lf 16175194349) (lf 16175194349))) (node (node (lf 11476885643) (lf 95667175669776) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286629) (lf 909832137216704520) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061571222) (lf 990866691792273416) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140754200477940) (lf 134153036005436) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1482909) (lf 9150404811357684154414) (lf 1482909) (lf 1482909)) (node (lf 103916399665309) (lf 12819152934) (lf 103916399665309) (lf 103916399665309)) (node (lf 1008927827197264028) (lf 7969939272735994298380) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3375377) (lf 15838576744) (lf 3375377) (lf 3375377))) (node (node (lf 778273) (lf 9150485880549023481910) (lf 778273) (lf 778273)) (node (lf 1646665) (lf 1004423675799896124) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 1098993765584617508) (lf 16040911015) (lf 16040911015)) (lf 3342667))) (node (node (node (lf 1122437) (lf 864791194952532022) (lf 1122437) (lf 1122437)) (node (lf 1351112876378849292) (lf 9150593979034708475980) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 999912930287337614) (lf 765686706262540296) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880243) (lf 103361072824376) (lf 16577880243) (lf 16577880243))) (node (node (lf 7526974222789667537028) (lf 9150485859658302554128) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 135801968418983) (lf 860290892316508172) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691900407449987498056) (lf 765688906225369100) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1007727) (lf 8707773037675025088580) (lf 1007727) (lf 1007727))) (node (node (lf 1777815) (lf 9150593962542034059310) (lf 1777815) (lf 1777815)) (node (lf 11806208975238779568160) (lf 14966669354) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1153045214564942040) (lf 945849385739436068) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3326245)) (node (node (lf 1237135) (lf 12482936890) (lf 1237135) (lf 1237135)) (node (lf 972888033719779464) (lf 107764958167108) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7449960523) (lf 8117414160427787976742) (lf 7449960523) (lf 7449960523)) (lf 3277145))) (node (node (node (lf 13355901063) (lf 13087801408) (lf 13355901063) (lf 13355901063)) (node (lf 131403384938639) (lf 1008926169741606996) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410953375891) (lf 97865662087176) (lf 120410953375891) (lf 120410953375891)) (node (lf 136355885498548) (lf 14496235576) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 13892706443) (lf 810733700471226396) (lf 13892706443) (lf 13892706443)) (node (lf 33539064487979) (lf 105014769303588) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439179) (lf 9395699724) (lf 121510733439179) (lf 121510733439179)) (node (lf 1958111) (lf 8707854102468317904964) (lf 1958111) (lf 1958111))) (node (node (lf 12550643867) (lf 8855301945472603127860) (lf 12550643867) (lf 12550643867)) (node (lf 97926681115943860034904130) (lf 11946156082) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925351) (lf 118753161838628) (lf 1925351) (lf 1925351)) (lf 3211577)) (node (node (lf 1319057) (lf 8265069192104676802624) (lf 1319057) (lf 1319057)) (node (lf 129207314784459) (lf 13556768842) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742797) (lf 1062942977796014122) (lf 7315742797) (lf 7315742797)) (lf 3228003))) (node (node (node (lf 9731907717) (lf 1117010368419266646) (lf 9731907717) (lf 9731907717)) (node (lf 133602945179827) (lf 136354475212896) (lf 133602945179827) (lf 133602945179827)) (node (lf 1761367) (lf 9002893888271801679880) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 7969876248729490063420) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570256915) (lf 8043699236229295472668) (lf 5570256915) (lf 5570256915)) (node (lf 9224227824150620029082) (lf 778276) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398229021) (lf 882782499758440460) (lf 51133398229021) (lf 51133398229021)) (node (lf 3162371) (lf 129755928952906) (lf 3162371) (lf 3162371))) (node (node (lf 10478164998020038606860) (lf 1008905279020630068) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 98531217785703672605851654) (lf 122609640030264) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 990899676335603748) (lf 7315693637) (lf 7315693637)) (lf 3195205)) (node (node (lf 10847144907794593103878) (lf 918844280784126024) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928551710733) (lf 14967079004) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449731119) (lf 134151828045866) (lf 7449731119) (lf 7449731119)) (lf 3506545))))) (node (node (node (node (node (lf 286725) (lf 3277173) (lf 286725) (lf 286725)) (node (lf 12282290311) (lf 9150503904843137646664) (lf 12282290311) (lf 12282290311)) (node (lf 12249124504285601153036) (lf 15839256684) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943791) (lf 1062942977796407338) (lf 16040943791) (lf 16040943791))) (node (node (lf 13490069641) (lf 15033720928) (lf 13490069641) (lf 13490069641)) (node (lf 8929061901273753084066) (lf 122604673597448) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 47834326425623) (lf 9002902895471056437256) (lf 47834326425623) (lf 47834326425623)) (node (lf 70926621122665) (lf 108864268189756) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1466515) (lf 1116978477548601372) (lf 1466515) (lf 1466515)) (node (lf 4362575931) (lf 120959097602084) (lf 4362575931) (lf 4362575931)) (node (lf 12839366271999406669900) (lf 891789699013197836) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3285391) (lf 120960372670546) (lf 3285391) (lf 3285391))) (node (node (lf 103914386186381) (lf 8265123228703135580212) (lf 103914386186381) (lf 103914386186381)) (node (lf 113812943986823) (lf 129755190755384) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443613413) (lf 972886377069330468) (lf 16443613413) (lf 16443613413)) (lf 3162439))) (node (node (node (lf 1335435) (lf 10939924496) (lf 1335435) (lf 1335435)) (node (lf 8633913991695749628042) (lf 9150666034429723279432) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8707854107422429315212) (lf 1062972122370768988) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852679251) (lf 120958225186866) (lf 7852679251) (lf 7852679251))) (node (node (lf 1946296333) (lf 98965710602256) (lf 1946296333) (lf 1946296333)) (node (lf 134702859460787) (lf 1004418174752014344) (lf 134702859460787) (lf 134702859460787)) (node (lf 48934106603593) (lf 76969572335628) (lf 48934106603593) (lf 48934106603593)) (node (lf 8255332411) (lf 9002983988851651575868) (lf 8255332411) (lf 8255332411))) (node (node (lf 5838921751) (lf 9150449847353957941294) (lf 5838921751) (lf 5838921751)) (node (lf 105565801365660) (lf 1004423674323501094) (lf 105565801365660) (lf 105565801365660)) (node (lf 778319) (lf 9002983962463372509196) (lf 778319) (lf 778319)) (node (lf 3522835) (lf 9002984000946279481426) (lf 3522835) (lf 3522835))) (node (node (lf 778255) (lf 9150593966940080570422) (lf 778255) (lf 778255)) (node (lf 48933166964745) (lf 1099000917242314812) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642343) (lf 120953259130916) (lf 66528037642343) (lf 66528037642343)) (lf 3490127))) (node (node (node (lf 1105927) (lf 1116992774085738550) (lf 1105927) (lf 1105927)) (node (lf 11142112669538808283150) (lf 1008919572671791182) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 50033618231379) (lf 9127100424) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 945863679390810168) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 8265069165716397735952) (lf 1171471) (lf 1171471)) (node (lf 1107989974220161174) (lf 12818939916) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564384969) (lf 7969759128750899150860) (lf 14564384969) (lf 14564384969)) (node (lf 2105591) (lf 129755526299716) (lf 2105591) (lf 2105591))) (node (node (lf 14563942537) (lf 7379517383576880857140) (lf 14563942537) (lf 14563942537)) (node (lf 1153027620231151776) (lf 1098983323848310826) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 843877) (lf 97860293378084) (lf 843877) (lf 843877)) (lf 3326251)) (node (node (lf 8191210140627507527822) (lf 7600959383852160712768) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 1004413780866187334) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 120957419880486) (lf 15906726091) (lf 15906726091)) (lf 3244381))) (node (node (node (lf 1188959098322862084) (lf 1117002671837872200) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1581201) (lf 15033172052) (lf 1581201) (lf 1581201)) (node (lf 51133264076883) (lf 7231970428395444469768) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121147479) (lf 972892974139195448) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 7379562406379015110684) (lf 1187857) (lf 1187857)) (node (lf 103916399648923) (lf 14965735460) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675210) (lf 103363488743436) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034753) (lf 118760544075846) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111115) (lf 7896107282434980642868) (lf 14698111115) (lf 14698111115)) (node (lf 125907840344261) (lf 1099000916571226162) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 882808885621522468) (lf 1925315) (lf 1925315)) (lf 3506491)) (node (node (lf 15101075617) (lf 12885590080) (lf 15101075617) (lf 15101075617)) (node (lf 8634058124478226456770) (lf 111063493050442) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1080994218402152652) (lf 8117414162626811232298) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3211625)))) (node (node (node (node (lf 286727) (lf 3449251) (lf 286727) (lf 286727)) (node (lf 1368201) (lf 963880277192114248) (lf 1368201) (lf 1368201)) (node (lf 112713566560397) (lf 16376127604) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855513644349823500462) (lf 990889780730855474) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5033517067) (lf 16107724912) (lf 5033517067) (lf 5033517067)) (node (lf 1482805) (lf 1004400582565707784) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 9127657480) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528305946681) (lf 8707755018878469062716) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013756563) (lf 123155772080156) (lf 12013756563) (lf 12013756563)) (node (lf 4094124061) (lf 129757338239012) (lf 4094124061) (lf 4094124061)) (node (lf 123709890977997) (lf 8707773006888699510796) (lf 123709890977997) (lf 123709890977997)) (node (lf 3350935) (lf 120960775323736) (lf 3350935) (lf 3350935))) (node (node (lf 12684861581) (lf 136351522422836) (lf 12684861581) (lf 12684861581)) (node (lf 127007486173319) (lf 882810542942093372) (lf 127007486173319) (lf 127007486173319)) (node (lf 1892455) (lf 14093533220) (lf 1892455) (lf 1892455)) (lf 3293511))) (node (node (node (lf 872488965) (lf 13087506460) (lf 872488965) (lf 872488965)) (node (lf 4093992973) (lf 963882476215369804) (lf 4093992973) (lf 4093992973)) (node (lf 43435743043599) (lf 1099008064269221996) (lf 43435743043599) (lf 43435743043599)) (node (lf 7718199347) (lf 972875383026942002) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321394720907) (lf 7379562399781945344016) (lf 86321394720907) (lf 86321394720907)) (node (lf 1499191) (lf 1062972116733624328) (lf 1499191) (lf 1499191)) (node (lf 66526426882121) (lf 9395535884) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846250203) (lf 1062952873401057340) (lf 16846250203) (lf 16846250203))) (node (node (lf 1761431) (lf 7896107279136445759534) (lf 1761431) (lf 1761431)) (node (lf 516155) (lf 860290894329774122) (lf 516155) (lf 516155)) (node (lf 1827023) (lf 11140382756) (lf 1827023) (lf 1827023)) (node (lf 3359007) (lf 1062968266563846232) (lf 3359007) (lf 3359007))) (node (node (lf 1319055) (lf 9150449853951027707962) (lf 1319055) (lf 1319055)) (node (lf 57729259970569) (lf 1004413780731969604) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 134148204068900) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3227987))) (node (node (node (lf 9597689991) (lf 1080966176089964602) (lf 9597689991) (lf 9597689991)) (node (lf 11745452175) (lf 8855446074954330406990) (lf 11745452175) (lf 11745452175)) (node (lf 63227623530515) (lf 1062924286098178056) (lf 63227623530515) (lf 63227623530515)) (node (lf 13724918087124272316468) (lf 1062957271447273528) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5301739535) (lf 119856431841296) (lf 5301739535) (lf 5301739535)) (node (lf 66524279136309) (lf 1004423672578670604) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711885001) (lf 801717703244398604) (lf 16711885001) (lf 16711885001)) (node (lf 2056439) (lf 8707809066472044118084) (lf 2056439) (lf 2056439))) (node (node (lf 6107144219) (lf 100067638165556) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 1004406082942500914) (lf 680003) (lf 680003)) (node (lf 942187) (lf 990889780730806308) (lf 942187) (lf 942187)) (lf 3359023)) (node (node (lf 4362346513) (lf 8265042170506912530496) (lf 4362346513) (lf 4362346513)) (node (lf 99739700883462732043010058) (lf 945864786217418822) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846250187) (lf 801734195918815274) (lf 16846250187) (lf 16846250187)) (lf 3408225))) (node (node (node (lf 1188989885118226438) (lf 1080977171206242382) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1466419) (lf 119861129461846) (lf 1466419) (lf 1466419)) (node (lf 64327672045651) (lf 846751503716155400) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130791) (lf 1098997064119550008) (lf 16712130791) (lf 16712130791))) (node (node (lf 1224996691971784712) (lf 7600959364060951412764) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 138001394393243) (lf 107764957872164) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956382669815962) (lf 8707709956493916209164) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018097) (lf 134153707094086) (lf 17249018097) (lf 17249018097))) (node (node (lf 51129237069837) (lf 918833285667848244) (lf 51129237069837) (lf 51129237069837)) (node (lf 8412634141899923931268) (lf 122608700391480) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 103361072824356) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408193)) (node (node (lf 352291) (lf 119859653066816) (lf 352291) (lf 352291)) (node (lf 8634058124478159274122) (lf 14094426194) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 130307833233612) (lf 8707746001783609655338) (lf 130307833233612) (lf 130307833233612)) (lf 3178861)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 7181033515) (lf 13422461000) (lf 7181033515) (lf 7181033515)) (node (lf 130306960629957) (lf 1004421478253002834) (lf 130306960629957) (lf 130306960629957)) (node (lf 1657395039200723052) (lf 9002857882564526833714) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13624254603) (lf 702640712344371216) (lf 13624254603) (lf 13624254603)) (node (lf 33538661834789) (lf 882810539452432392) (lf 33538661834789) (lf 33538661834789)) (node (lf 118211661586583) (lf 9002956938666584981512) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775554777) (lf 120958896275516) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1482899) (lf 7084360467899201519662) (lf 1482899) (lf 1482899)) (node (lf 4094074909) (lf 122606687027238) (lf 4094074909) (lf 4094074909)) (node (lf 123160135155916) (lf 9396092940) (lf 123160135155916) (lf 123160135155916)) (node (lf 3293449) (lf 14764802140) (lf 3293449) (lf 3293449))) (node (node (lf 8117414157133615939724) (lf 8855301946572114755638) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8486430125394151096454) (lf 12617244732) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986798631) (lf 15838576676) (lf 7986798631) (lf 7986798631)) (lf 3244363))) (node (node (node (lf 4630618117) (lf 12080930868) (lf 4630618117) (lf 4630618117)) (node (lf 7315365925) (lf 1117004865827668044) (lf 7315365925) (lf 7315365925)) (node (lf 113813078204559) (lf 7231754255613330292744) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 882808885621522488) (lf 16443662547) (lf 16443662547))) (node (node (lf 112710479126669) (lf 7600959357463881646096) (lf 112710479126669) (lf 112710479126669)) (node (lf 30239992635415) (lf 1004393985764278284) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769417) (lf 1098955282677268492) (lf 66526963769417) (lf 66526963769417)) (node (lf 1056891) (lf 8117459212916736180292) (lf 1056891) (lf 1056891))) (node (node (lf 14429642887) (lf 9150503890549486485550) (lf 14429642887) (lf 14429642887)) (node (lf 1564855) (lf 909832139498405930) (lf 1564855) (lf 1564855)) (node (lf 106390194929471084095537184) (lf 882798990016725028) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3195173)) (node (node (lf 1269903) (lf 109963645616186) (lf 1269903) (lf 1269903)) (node (lf 119310502125705) (lf 945863680263340100) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925227) (lf 6936741474914936373286) (lf 1925227) (lf 1925227)) (lf 3391829))) (node (node (node (lf 11208351879) (lf 1080969474624847936) (lf 11208351879) (lf 11208351879)) (node (lf 96218744414351) (lf 1008923970718318676) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438002440724053245970) (lf 93467615510536) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905641205941) (lf 108858631045176) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11745239183) (lf 7379481341585722294300) (lf 11745239183) (lf 11745239183)) (node (lf 1405189058262908980) (lf 1098983321835044876) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 67626206978123) (lf 9002812825677532119052) (lf 67626206978123) (lf 67626206978123)) (node (lf 2023663) (lf 8707836088069808390212) (lf 2023663) (lf 2023663))) (node (node (lf 6107389979) (lf 7379562419573154644020) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 1004411580500721714) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 103358120001572) (lf 1990885) (lf 1990885)) (lf 3162419)) (node (node (lf 10805813393) (lf 918839882737614912) (lf 10805813393) (lf 10805813393)) (node (lf 120410416455883) (lf 108864469794886) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941613) (lf 846770192461004842) (lf 1941613) (lf 1941613)) (lf 3514795))) (node (node (node (lf 1122439) (lf 136352529055828) (lf 1122439) (lf 1122439)) (node (lf 92487031319405306755432466) (lf 123159932829786) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327403610181) (lf 7748515291257270468616) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880247) (lf 7305793462074738245692) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805715085) (lf 9150485866255372320796) (lf 10805715085) (lf 10805715085)) (node (lf 138001260044443) (lf 111063492804644) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555816989) (lf 107761535320076) (lf 53332555816989) (lf 53332555816989)) (node (lf 17248952513) (lf 1098987168515031110) (lf 17248952513) (lf 17248952513))) (node (node (lf 10478164982626875817996) (lf 113261777895476) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 47834058006599) (lf 1564728) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 13153894436) (lf 7047258181) (lf 7047258181)) (lf 3522881)) (node (node (lf 1466531) (lf 131954281152576) (lf 1466531) (lf 1466531)) (node (lf 42336231399437) (lf 14496292952) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211047) (lf 120957688315946) (lf 7584211047) (lf 7584211047)) (lf 3441009)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 837765199679471754) (lf 117661166649416) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062970472097464516) (lf 1099000918718709842) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17248952557) (lf 891810589734125618) (lf 17248952557) (lf 17248952557))) (node (node (lf 13624369291) (lf 6715425569931664982032) (lf 13624369291) (lf 13624369291)) (node (lf 64325524332597) (lf 1004413776705437704) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798002144061472918) (lf 9003001974662858768392) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410315284696) (lf 8117513251714218213436) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1482885) (lf 100067235512366) (lf 1482885) (lf 1482885)) (node (lf 106115557138589) (lf 11140849702) (lf 106115557138589) (lf 106115557138589)) (node (lf 123160135041180) (lf 9002956940865608237068) (lf 123160135041180) (lf 123160135041180)) (node (lf 3408145) (lf 16375513192) (lf 3408145) (lf 3408145))) (node (node (lf 221207) (lf 109963377180726) (lf 221207) (lf 221207)) (node (lf 48933166964805) (lf 105015977771068) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 990910671452045348) (lf 16577781959) (lf 16577781959)) (lf 3391821))) (node (node (node (lf 13221568645) (lf 900819991971561526) (lf 13221568645) (lf 13221568645)) (node (lf 1351139265865924644) (lf 123158993305676) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 1071978770998050958) (lf 74770549080072) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315731) (lf 1062952873400696888) (lf 16846315731) (lf 16846315731))) (node (node (lf 918813498284261508) (lf 109960827043856) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135801968418967) (lf 1004410478438940684) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709622509769) (lf 6936741460621285212172) (lf 123709622509769) (lf 123709622509769)) (node (lf 974959) (lf 115461874925636) (lf 974959) (lf 974959))) (node (node (lf 14563860617) (lf 123156980039726) (lf 14563860617) (lf 14563860617)) (node (lf 11806492703664705601568) (lf 972882534281707562) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1013431976714764448) (lf 972870983906312228) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3162407)) (node (node (lf 1564823) (lf 8855446063959214129210) (lf 1564823) (lf 1564823)) (node (lf 110514207752328) (lf 107759119622212) (lf 110514207752328) (lf 110514207752328)) (node (lf 8255266891) (lf 107763280150566) (lf 8255266891) (lf 8255266891)) (lf 3293529))) (node (node (node (lf 13356032135) (lf 918844286085726280) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 1080983764853276756) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089990970954113218) (lf 7969795155348894924808) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1117027414004498612) (lf 14764703800) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 11745222791) (lf 8855247889082935050268) (lf 11745222791) (lf 11745222791)) (node (lf 94902964506261946789871642) (lf 122606955348004) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 138003542139091) (lf 972854491232010252) (lf 138003542139091) (lf 138003542139091)) (node (lf 1958079) (lf 9003002007648207601732) (lf 1958079) (lf 1958079))) (node (node (lf 14698127515) (lf 105565196386356) (lf 14698127515) (lf 14698127515)) (node (lf 97926090784102505085681668) (lf 1004418177570586674) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990887) (lf 120952453529636) (lf 1990887) (lf 1990887)) (lf 3277113)) (node (node (lf 1581217) (lf 113262583201856) (lf 1581217) (lf 1581217)) (node (lf 120410282221707) (lf 14966931530) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584194637) (lf 1098971775351849002) (lf 7584194637) (lf 7584194637)) (lf 3260771))) (node (node (node (lf 1122437) (lf 1117012565295038554) (lf 1122437) (lf 1122437)) (node (lf 133603213615283) (lf 136355548954736) (lf 133603213615283) (lf 133603213615283)) (node (lf 48934106587207) (lf 108860778528776) (lf 48934106587207) (lf 48934106587207)) (node (lf 9150697582724241866934) (lf 8117450201319434911804) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570453523) (lf 112160655638556) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150619963546) (lf 1826852) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555767885) (lf 8707745985290935238668) (lf 53332555767885) (lf 53332555767885)) (node (lf 3187075) (lf 134153975529546) (lf 3187075) (lf 3187075))) (node (node (lf 10478164998020239958028) (lf 12080283700) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 98531217821732469624815622) (lf 118760074313784) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 107759119400996) (lf 7315693605) (lf 7315693605)) (lf 3227973)) (node (node (lf 10847144912192639614982) (lf 7896125307828606435400) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59929625468997) (lf 852031) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194347) (lf 8117540263416377835562) (lf 16175194347) (lf 16175194347)) (lf 3539313))))))
set_option maxRecDepth 524288 in
private def p26189 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9740e34feb80be168c1cd4fe981be036c015436386920d8a7f3c3370ce604b4163446386ae118a7f2c12f1fbd3f760e98fdc9f23055c354844709b505de0538f9102ed14ee290853a86e300fc1b84fe38a5a14a426845ff8c0217fc2b74fe1866e04b416149af8fa22036407880c91d3093411044638c86118a471c9af11d20c1c4714fdf8a5a19e41c4849e88c7044c2314fdd8a421bb429b8f8700f93f6e1aa85d30add3f6602087028e83010c3a042fd866a0bf23a3c76b0e8d0dce20583729faf04242324fd58a5614b422f49bb8b421674370427583e209d24d7c30f062a26ba483c90713760c244f24fd386ae04242314fd186ae118a3f1c593009616c43c3c06d0e9f1fac38bc7cb0e2d1c3e0ee81488c571e1c3a74597819a092a15cc5970c560ae42a881ff0e1e1f8a17fc33505fd3f3e0ae81969de3174c05082249dab15dc2d84eb58c16181c2b7435f86920d7a2a2c6f50a8934a645a80a711d934366868ed507523ad2686c3af07463bc267accf51a1a33ec1fa8d289a1b33d468683f319fd343e1d7857706c534361fc8cf59a1e34341ff8cf49f9b1b3c36286a29f9704bc24e4fc9866a18d431c83009dbb0fec1fb8edc9f8f00dc7e2c57d06c91e0e3e587829f8706ac0da8148993f161c32d4c95992a327c2388c7a9f8315742af86b49f7f15542ab86b49f7b1b44369838308753eee25985369f730ccc37c81e7068d3ede37c85429f6b17ec19880cd04913ece29086e90a713ec61a9852f0a5a0e6a7d7c6f91f5d1d5e40a87569f5f14a40f385449f5b036407c4fab80660d840348fa98e261df27c2c32d1f093e9e01983609f4b025c1f44fa38eda3e8640e874e9f3f06c40e180f89f3b148429c81771f371f3c395c8190e553e660ef8f97825e0522062c7870f410306060801701893e5604b83ea9f1f3e4c7638f8f1d713e4e7c983f707ea34627c9cefd0806342a7c8c1a101d93e3e1fe83f519ed10fe29780e3087d3e3604b83ec9f173e2c76384011a313e2e1ff840519ed3e2668a8f1908063b0a7c3c7750fab1f5c3ea4f8583a60d027c1c12d03be05227c0c3350d6217fc3704f7f8a560cd435986e09efb190c08982889ef715e40fc4f798b3201341bf4f7780d63dd639b8713902e1c4a7b9c1071ee301040c781229edf012c03646a583d61cd43bd87e503f20d8c32585b08d431a9436386a09ec31c143bd4f5d807603d405f4f55817606040c481c68fe3202c3f84f4f8546194a7a0c67d02720b1a3c9c793102a1dea3f7c793102a1cd23c4c1410276071a2b5c56b0aae1d0620c83728e7f1904359828a8e1719f409c849c8e07025405d46ff8a521512309c3550ba602841f545a78aea1c4c38b87030e1620143f586510a9a16c2003c007000a3d020d2c095049a088a081c1050206071a032c0651e9e3d5401885a706a200b41b980310b12365a0cdc5950d0e16c4309873e80cb066c0668065019e039c0638f4f1ec23d541a88031005a00240018f6f07e2103c6c68aff15f616e41e887950e061d043c486871ed234bc6c281f300be06940c0818901661fba0d2c031081e36342dc83f1000600241e887950e061e247b48d850f261bfc40187e50832364c57f85731ee20ecc0d28d911eba36627b8c8ef11ae10fe306843e9edf00b406280bf031e02547b6cd3b046235a2221c52f0c1a110a7aec4750d163d8a7a8c2311a810db61a8836c9c2f07dc1548e169e8318a413a47ef9e82071a3a2c52f087d1c3e38787448f1f1f2c3c74787903a1fd2394c8150f251c461a883728e0b1bfc3c34687800e00042ca81fc8d071e1c309c8150fc9066e0738031005a05b47a78f55033603142d3c41b1b2d066e7a7816d01ce00c40cd8d99034b00c401680bb1eba00941188123055635a20cdc61307e200c47a78f55081e36342dc80030012033c1e887970e0a1f743c986ff0fde3d842b9816d00ca039c0d0819b005e00b42f080bb1eba009411881750e521c4440d81a50b4d18961a88f508c273d3c0b6802d01ce03122d3c8030fca15cc2d8854d1ed9069634186870ae6069c0d28009000e184c2d386c30c4a15427b6c64f051e048a7b5cf5f0f291ec609781c68ec31c3c3b0475b8eb60b5a383c7070f613da600480011ecf164c1be4f658b621f9e38187e69ec716c42a6864c9ec300c46ca4f5f8e061e227aec0bb012a34ea7adc79710161eba7acc35106e13d5e3a088170eb13d5601980311aed3d4e40b87409ea3162c1b94f4f806200bc6574f4d820e048a3cdc70b0f353d2e40a873e9e9316542d84f478212048a390c0f10be31f4c09bc7fb0e4104ce0998137005517b62f885550bd93d1609a813100553d0e0958f41825200aa79fc0cd01dd0cfe29583d7087d01f6196833e80eb01d403e802a8cc7029c075465d8cc6155c32e4f3d83e6095c10f4e17820e18e41444e1383aa04b40a44e1182b6057c1f6456183e6008c2b0820c9a9306bc0db81969a8f11e42368e6a99030e841d783ab19010a6614c8d491a8d355679e8d5505220a746a54d559c260a4c6b44d499a9235cc1498e1685330a6414f8291053a3552704c6cd0d8a057417e4d49852a0a846a44d479c120a6670882990546351a708cd65052e3842704cd571c120a6c7204f3d9c16356c14b8e389e77015c02d81c69e6f010c79b4f398082048a79bc40f06e5) (q (ReplayFast.packedGroup 6 0x42161c38440a10708b46f15081882a17b283fc6d10c4141f60d583468f871f0c3e7507b83b61454829507980fa05ec3968774a0ef033c0765075a07a0d8a839c5f9019e3d52838c12f094141be315861682b305640ad802aa0c310cc1d286188f5318dc7e94727826e1c9a3aac7f50c2d1c962fd80cd0f521e8439287550fea4182836c5fb019a1f343e98fa1026e1f84830cfb520c203b2835c6750dc141a62fe8430a0cf1ab417e863d8c7a1b82832c5fd0491418e0ec8fcea0c308cc30b505f8b6241763f38736a0b71dd43ea853aa0b31e6c39750578d620bfa82ac0cd01d9414e37a8542a0a31724110504f8b163d623d8c52d0f61408608d9020a09b0854171504b8f72122a824c4c31f2d40460af9010a08f074c7fd4fc59f8a185a822c1e10a85410e1e38430a083029c81d503f80860db281ec73d0f0940ee066821501da3ed47d0871ca073034421950378d6613ba7ffc1cd014e3fcc7ff87d3034204dc07650358a3e13b2819c66b024e122a818c12d058d3fe62fc8ff8a05f033c21983a90c3140b60669028a057010405e502980fa400c07642838d5a058414183009efb3df4180502782d213b2812c2391989408e66382391c01408608a802aa03f04b4164501d8b120daa80dd00300f940660ed85150a85405e0af84eca02b168c1cc5013836e03e2808c3d709d9403e0f285429fff07347ff500d87ae10fa805c3d7201305a435984ec8c370e0c21e46158c361ae430a500783964016375807ca0071c8c3ba50018dda01f27ffcff31f373e6c0bd4ffd8faa1d4a7fdc6ed00fa3e1c29c4ff9819e10c27fbc7e10c313fd604b80c28fff1ddc3ff4fc783c2132c37f4fc59f6e14ea7ddc5391f6f1f543fe4fab8bfa092a7d3cf4f0c313e7638387809f230fdc6bb4f8b837a05227c4c09901421d12390c1d101521c8429c4f7b809e01440e34f678e121cba7b1c1a90fb93d5607686171e9f1c943ff4f3f8c06188276ec383093d343e06780ee8ed31da43ec48e98226190c145423f8e9608fa410c015003e048a352c5810d49097619c825c82ef07240bb481f80823d5240ec5751ec50ae60f682b88fc70ea43f1481b839a3e7240cc3491f55205e3728fba902b160c7a7480f9f163e22331c1c90cc5202e2918f90900f0ff476e480188063f1a3fdc0331a1d1fe60f988e886e70d541b945978662165a3f9c5291f6d1f5e1a48fc48f970d247d347a786963d9a1a0c1eb1ef506960fa81a4865b0cb41a042498662092210cc1ef04310f561a683d48ef3073c79f45398a4214e21bcc34b06f10dfe1a5837e83ff07b40ff41fd83da07f2125c3310495091e198824687a30d341e841f983d607e213bc1f104ed0cf6196833c86c30d241b0435d86920d721b2c34906c9115e1a7845686f70d2c1bd437d86960df21c0c34b0701114e1a7845288b70d3c22d4455869e1152218c527086104063bc81008eef1de43bb47698ef21da23aac7790ea91c963bc872483531f5c0d4472d8fae1cb23b5c7d70f4d1c8e3eb872280271dac009473d8ed61cf238cc76b0e311c263e587088f7f1f2c3df47b38f961eca3f0c7fb0ff11e963fd87a48e9b1fec3a64631901e18c23dcc80f0f711f0e40c87c28f6f20643db479f90321e7a3b2c8190ec91d2e40c874a8fb720743ed470d903a1c323e0c81d0f811e8640e87a08ec720743b147df8fe6201a3e4c7f30f911ef63f987bc8ebf1fcc3af47c790161f1a3cbc80b0f2d1c6e405871a8f77205c3dd475d902e1d72398c8150e611bf640a86fc8f5720543d546c390421b0a3eec81f0d851f6e40d86c28c63200431845518fbe1542399c7dd0aa11cc63ed85508e5f1f842a841a98e6606a2393c73103511c3639781a882031c9c08040138e1a004a384c70900251c0638080128dfb1bf4009432f808a1c4216fc32f05bd0b8619782e085c70cbc17144db8a46136a244c5250911122e292848a8867149c21943cf869a0f3a1e9c34d07a50f361a683cc88b30d3c22c45378a4214da299c5210a6514d629085349fdb07d47f6437186a20dc22a2c5290a891d061a887409f9714b47e54fdb83ea3f6a7ebc3571fad3fce0e88fb29f0b1bb47c24fa586aa3e927c6c3551f191cfe0fb873e9f2b0d547ca4f7986963de22b5c0430ad5097e19c825e843f07d410f422383ea088a110c1f504413cde1aa8f3686df0d441b744e78a56139a1b5c35106d50fbe1aa83ee87d30d541f443e786aa0f9a21ec52f087910ee297843a888314bc22042c5866e0b12164c33705910b2e19b82ca88bf0d5c22f4301866a0c0217dc33505f50be619a82f8841b07cc106422583ea089279ec0991e790a160fb8284851307dc144446186ae11821ccc3530731128629684a0893f14b424f449d8a5a1272161c33705850b1e19b82c6851b07dc146428783ee0a1a145c1f70515089e0fa822687370d4c1cd439786a60e5a1c9c35307250e561a9839487d70d541f543ed86aa0fb2232c35708c912662968498893714b424d434786660d1a2a0c5290a8113be29584ee89d714ac27544e98a5613a2276c52b09d938461aa8e108a7f14a429f453d8a5214f22a1c5290a853fae1a98fea9fcb131c7f24fd586ae3f52778c1f51de11c2e296870a9efb07dc7be4f41866e3d027f8c0450c493fbe0c181c69fdb093c04c82228b43168434e425d8dc2) (ReplayFast.packedGroup 6 0x2cae5f383350666442c595822906462d322ecc7370fce43ec340865c878f0f1c2ec8afb051e2f9c14d82a1169117661e391370bb22ea45de8aef0b26083c54b83a9006207e439b87e70b622b763468b6c8c9341742d645d9878e19245e48b430bb22c3401c8b8703f21a34546c7370fce43ea2eccb430bb22bea324c3c7180244dc3248af316aa00e488b8bcf0c4e11c40fc87390fbe194a324c3a1151a445c3248b0d183600e423886a5a0ea07e2324d117066a0cdc19c85d91602189c2388c2b07420d2419a83370672011c00e801f00a60a3454285650ff6089c3bd8add03de452a2ecc03903d60e842c9834903f21a9439d87370f061f9c1b1836121f616bc32485d90e610f1e89b8335066e0f1c6008b63051e2a3489c801f00a60a3431c8bc317b22ac45888033158607e289ccb63051e2a3419a8337067230ae106855f16a3041c1464a8da26e2d445aa8ae100722a341a04b63866a0ce45f38ae116c630ac2ae822d22712a36561820f151930ae19a83370672083400e822d22752f9e19a833706720a1c142855f003e08325c2cb8517520ea45564b85a26e0e841d79150878f0f1c5de8b43961630ac1078aa9226e2f5c1d1803916862f9c1fa87cb0f0a1cf40fc829317092d1604a822696872d141168b42957315742c78f9508560df21e3cab9078e4522556c20f152d0f1e1e38a9d841e2ab21e3c3c7228e083c54e5147968a083c8a343c7878e45328a9d137066e0ce42c78593041a014c54c514d8daa0cd436f8337067245342ae85d5041a007410f5151841e2a628a6c335067208b41108a8b841e2a2a8a4cab9227f083c5424ab995722f2689b8bc895732ae457d4c2f8aba0832561c033185d2ae65d8806b07522ae43e5406b8062164c1d4804b06720ccc3c2877d0e321f9c03585af01ce18441364ab980620cd41998ac3180e100c6178341051e0a5c1168b2f06422ae2617c3a917d3012c89f4b47866a0ccc1a0822b051e0a5c569832117412b0e5618b4517d20fdc8868ad2968b0cd419c85d30142089a561c40307ea2d1404a80a115852d1619a8339043d2cde3c2871900d91e9e58e9137066a0cdc19c832f0aa615c42aa85570b1616241068047003a007c0298227229245343d38b11185e08b45a347a7866a0cdc1468339044e1e9c5708b2b045a2d8a3d3cbc918020d2c31481f1073a0cd419c82270b264544382873122961e9c5a2842b0b720fac59b51518e6a2bec8a7c03105360d028a5c5930696452a8a6cb1d065e0ce419b8553041a00541b6514b8e0a1cc43d385c10b7610ac1f58be8a2932ab45429147845a2a2a8a2c0190e21450e383878ca0bf15e482f8340a283160c14d81f8a27f3dd4036513d8a4e03440d4513b843e2caa89cc22116551ece3d9873aa26f0cdc19c91358b46017c1064b8b971644d4611868d184144d6348868f18592e2e5bf8b850d162e2a899c55d003a0832898c5c71f1944be1da8370a25b1cf40fc512b808206447fa51298b260de2893c4dd1f194496246912380aa0e62890c08f0b820f4a88fc58b0e81447639c87df0c9d446e20d8710a23318dc32c5117866a0cdc88ac1130c860a32889c5c70bcd0dbe01f836ea223010c388510f88360dba886c33506724402885c33506724142884c1450d3d0c860c78320a20f064479c51058c6e1982881c33506660c8a880c095043d43fe1d4859300960dfa87ec58b06e143ee1d085931da943e631090f786720ccc13650f5891a3f4a22bc62f01fe115a879c6cd0db61a8a878c58b21df0ee41b850ed8ca21f7c39c50eb8c521942874c6371fad439e2f890c8a1cb17ec30b50e38dd640a60e790288c7b190431e50e183c204bc2a086c7093d41a60689068a1bf02dc0eb8196a1bb0eac76a50db8062160c15090d980da435e7ba81f8a1ab0124019806d06bf3ea41af50d382d21acc27550d181a603540155003a0060cb2867c1e70fe5433637690c8a0ef074483b50cb8b1217a2864c1d10a75431e2c28362a18b3d14015827b058d430e27d8a669f3707340a784f70a6f3e6c29b4e759cea39cc3478f349ceb1a2c3488e74894304e42504f038cce1a4a75dccf5100e3aec2018f02a183044408681c6a17f140c27a890ca17b140c27f8908a1770cd40ae81c6a10b0384301908480eb057417f4023803e0084011801d03ae02dc03a80d501f10f760af83dd09d942e6100825ea11f088c302908ea16f18340718440a16b0a3c8538298a13b02543a65001a13a0d823a6c5c904451d260e990008487085418382430e921d347d0877304921ae403e48ab859a22aa859c6390cbd1d960a2821082f3053c27d81788d531aa43b247558fb61d52858c5f101d941ce37481d120e51c9e39380eca15f00ec05d50ad809207fa855c5d1044942a636786770cfa3f4c275473f8d9e1cfc16347a58f4a1f4a853c1070509429609c849ea14704bc24f4765842a3ed43b282e2a0c318e464f504b87be059c27647a18bf21c7439187a10ffa41823d1d04b0f45428627681b70e891d963b28750a0b3010405d4431886610c42c9905907a5427e0a882e0a13b16c484dc7e70ef942660ed9052a12f132c29f5067866a419a84ac03d1ef600aa849c03f06d9424618a9078a11f174c3a2508d8dea3f1a845c4cb1f5d42262aa85650cbd409e111821f0ba6409a843c26b0bd9))) (q (q (ReplayFast.packedGroup 6 0x2d8e26a8a3096b717242f74b55849a1d325a6c5d307d92d261268222968f165402481fc968b0b941454b438b2a42b259fc593075216c259ccf351b5e08e46964b37825e126a59ac40306c1128633e84a096630e4c1cd805507892cae01a8031186d2c7615490b2962318dc585c4dd1fad2c1e2c28b05807207e2580c5830c5207e413a87570e691c36386876c95ef072c83c4af381fe18bc22c4aef8b0e198256bc5872209204e3bb8812959b104c89346938dce1a4c409877706591fee2b2865886fb2bec1be87fa955b007405f49078032009405e47fb955a2ef419b8335214e0a3c01c87fb225a20223fdc337066a429c15287fb0c46385c88b8907159a2b5c55e84711029241e19b8335214e0a943fd85651c2e2b844838aef185a2bcc596868f028a2cfa579c229173d2ac62ab8ab095df0cd419c8b44920f445c19b8e1715de00e419a90a7054a0a3c3fd85650c461b540dc81f90e761e0c1b2865107e22e9448384eb18523e341f98bea920f064419a86cd0db60ccc884890695df2bbc60e8469028a308a577c47708e2051460a4ae180d607ec1084add809201b2556d117066a0cdc5d880391c2e1fec8538623051e0d0439c87df17de303c5bb847115431a343284a81882a44c21adc4d507a501ae57d8b1d00d600e40188a81155901ae58e83c915ba01ac57d8c010af20d6c1f88c0716b62ce45f3822b051e2b1c1a0841b041e1cec5d88aa10f060ebc1b04add95f62c7411683c916712a761d48f6e80d72bec58e83c900d62b1c545c22b167101ae57d806b163a0f241ad841b180e08b459c4a8195f60d6c58e8a8b1502106c207914d15392a2e58e83c915f608ac54545e78d2216c2035cb1d041e2b745d88b1d15f630042bc835b07e244dc2f3836115421e1439e8b1d07922b7457d8c010af244dc0358341166a2d0c1168b4695032c741078a8095bb2c741078afb00622a8255cc3c31eb12ace36f86cd21f12a662c985ae952f00547ac4a858c6e3f424a9c1f9207a0d824a8c6370add089e2b28226928b0a840fc47a780662cda2f3c3a1075e2a622b0c55d0bdd0f2619a833706720f1e1109133043d0d6e3d3835b06fb0df42bc857715dd0df65de858516150d6e6008b1d0f4e0df41e38b43226e1b3419b86db06720d6c340869d0b0e15845d48a8507920ea42ae8a9700a608322b0c03903f22a3439b87e70ac20ebc4a985b48ac344dc19b833922a62a642d680530c2215821adcb1d0f4e0df41e38b4306b6179c01c81f90e6e1f9c4a283af226e0cdc19c89510b1e164c1068b71008e436a4a8c3af1daa1a345bb4945878e2d0c1be803903f21cdc3f39137066e0ce48a9894500a608342a9855d12a218442f549518b5a16bc34683a116e1251632391371532254454645e7963a1e9c2f3894503f1179e58e91370f4e2ea42c987370fce179c56e85ac8bcf1cdc3f38b1d226e1e9c5d48593066e0ce43088add0b620ea454b8053079608321e4d1371752164c1e485e70e6e18443f385ac86b72c743d39137170a0d6a542cb1d226e1e9c5d4859307921cdc3f385af12a718442f643c9866e0ce40fc8031152e17bc0298c2e86b72c743d3837d06b60f1c5a183c90fda1cf40fc80391786442c1558b3104522e3a1e4cb1d0f4e44dc1e48ba90b2616bc58e87a7078e2f0c30885870cb215942f3494580622ab21e4cb1d0f4e0f1c89b894507922f621e5c5530795251658e87a7078e2d0c1be803903f21cec38b8f6f041e2a823fdc335066e2d42315d0e50c56165a2b0c20d079715742f3437d878e2bbc4a28b0b06fa44dc5798ae507922c4434690fa86fb44dc5798b0b07421f943f587050f060df458383cb162211e41b1835d006e3da41f98ab308562bdc2e38f94879744dc5798337067215840f9858707960d8c1b0846d07e610045808af7156618dc08485c7012e01042b7802b008e2ae21e5c033227d0df658587eb0f061f941be8b110793161c595437d8e0a44dc57983a10b260d2436a81b9066e0ce41be87fb06c60d745428001006e3da4029837f15660834572847d0abe2ae43468fd315ee13bc1e48a6086fb1c141a4847108ee2c04582911715c207c4314873106fa1f2c4a9437da26e2bcc19b833906fa08342af8fd31fae11f426e837907962bda1bec5b7008e00741be842b07960fac57b4b2b8cb22ac62b285ee9553161c32c49458d0244dc5798b0b227e00cc3f145d989ba117a1adc3c7168644dc36686db0bb22bbc5858af30742251432e86810d46133c4b0896506b61f8c4a9c145150925165858b111522263c3468ae48bb30f1c5a191370d9a1b6c2ec894517ae2f6434e9137131e1a345b84945928a254c616803903f21cec38b878315620e8c1cf8aa9028a3082558c36308ee30840a28f6f15512a4636686db0d392a3601c8a8d03f1254e1d080390d9a1b6c34e898f041e2d244a8cab10d1a2a424a2c6cd0db62ef45e18b6d0d3a1a344c745d9878e2d0c5a685d9128a0e8c025803921b125160318b2b168644dc5eb83af22162cd489b8b71128a440c5c94945866a0cdc19982dd12a225144a982d10782133c4c745d9a26e2d542ec915096ab083c55445d9969a00e42ec81f8969b44dc5d48bbd155a00c41d48b49809643625a1c28f17ce2d0c5708ae5051e0cd4199829106462ba25a1c28f16560a5c149910316d1) (ReplayFast.packedGroup 6 0x2c6e0008362962f11fc5f94b158d021f8a56dc52d0a5e2b6a57ac18f1e992ae6297852d16423fac5e64a97952e0e5255bc09501ea2a6e0c7905895130e747ac4a19838206cc0a440e98b26165407481c10a5a1b642978af515122ca450c829315363fac1648e1716292a6e074828f0b2616542228ab714320a4c14e8b571ee62e52544c0e9054228623f8c52d0a5e0ecc1c9477f808a2ae22f0c77f0fe21782074c5930b2a2a245928445156e2b4458b8a9b08ce11a42358b2701d2447c5944a9b8b2a164c5688b1715ea28642228ab700822a2459285470a9a14a429586a501d2309c58d8b5916522a6c40188090f561cf40fc800508b213546148b2696bf064428c4b59838206cc2c58f59164702240a446a580720eac3524b178a5a14bc5918feb17a12a6e2a3854d15412a262ca85930a8e163c50c8145151200c40fc873b0e2e2f34296852f07263ec41ce804700d92a26296852f15363fac5444af58a5a14bc5b98feb162d2ade296852f156d2b3e01c86a4943314b42978af486bb1114602852b15a228645818ab5150230746108af915e22c242bb83f308da0d743bd87ab186e29845714a83812a088a50cca83051e28645678c2117060a4c14e8b611ee62e72567c44517c62b3a50cca83180a15e4222852b202640545408b4f14322ebc01c846d06c61df43f38b7516360a3c2bc82930b622d643409060969f0a3c5688b7d05260a745af8f731735286626a9013150614b4295852f169e2eec5e18a1920ea3fac5f08bb516422a941f990d4a0eb2fe423f8bcc97c314b42978bbc97870a3c296852f07762cc42af86cb0db21a8c64f4bbb88da2eea5a7d0130a562f0c508846d17690a5e14b8293053a2d3a5e1c52d0a5e05145b5c3bf16973fac108429796d60a5c5a54bbb88ce2eea5b1c46d07e62d8a541cc050af22b44222852b20ea00e454181f915021cec3c1836106c60fc45e18be108da2ff283ac44520ea404c55f5075983a2ed2832c089077d30660a283be97c330641f98be0a02b2a0c55f5013888a30745654ff78b12010c8874f8d8a5614bc04b83ee9ecb010c7ac4c278a5614bc2078fa4984b0e941d08bba982f11145654be39506305455f47a78f4e1f2a5edc289060111162228afe9723426c76a4adf8756437484d8360958300bc3f144858c4e1942222c445090a08ac59e471b8b0e1c6a369c3af0f95111622286d318151bf6150898e82e301240b846d384722bfa222c445182a1b4c01a8bda8da714a42958ac11722305c5688b03180a30545f18aed045e2b7c36986fd16261e0423886270fbe19343468ae68da7172436981bb0b0e29842f482fd04ca088260bc5290a5608d428d819317312fb62ca85ae97cb14a42958ac097233054294852b15e208d45608b9097c715e42bb8af097b700dc5784bc78b92089237ecbc70dfa2f842388bec8dfb301436586d90d3a1bf25e3cc0717bd2bd62ca859315b72b6c7f58af494c318e41548aee8dfb0fdc53083610dfa0e747f14a6187ee0eac1b046fd97762f8c6128c1708e2301a228c6fd08a21cc2222cad117e611145fe8a6108de304a5d5c6cb0db21a747f14a61888a2ff45ef84d514c211146028c130d1a2dea58dc52d0a5e16542c98b1b1fd62f1a553c145154d2c665688bf282e30ebc3d340e98a5a14bc2ca859316323fac5d5406982e203a40344bd39eca2012530c6cb0db21a745304bb995a22ee2530c52b14c12c96296852f164a3fac5e94b298a5a14bc5948feb17b52f5626a8a609683041c1454b278a5a14bc2ca8593164e3fac5ea4445814a3e342228421161208e41158c271682161c5ad444597ca2ea43698ff720262fcc2368444a0270fec5d4852b1772135451d4ff7814a10827eac5c90bd13e567db861697cb2ea40528be117ca2ebc200846d084228e27c6cf8d17be2ff45d48bf31f2a119c5fc4f9589aa14a42958a5d0a5a295436586d917f212b43518a609f1b3e3457f823517313e362c580451eb23da61558f63899e197261bc4d515e530be31c810705520a2a616c0430b12446a001c3f50b721ebc38387970f020f4c00187d6985714a42958c298832145a611c5b907f213541e64c1b8a5a14bc60d45618aa61582610c5290a56107428b4c1d88363fc260dc055076a0e5260ac417181f16241974c0787ee0d92243c5290a56242453184f714cd1216295852f085f02842e983ee885b121c242842f085a3d8a5f7c01d01752fae295852f07d20f9c00b85550e212f9e172832294df10041b2471b8c72198238ac0d120c902b6296852b14b613cc537406980d202b438d871497b33edc30c4bd79fee1dca5e7c7191edd2b46296852b15892a0e5418ad0975318dc7ea4ac582121182560c1930a352a0e5628bcf150615dc1b087850efa1cf43f38ba915761a043468ad90cba0a3c0fc8ab4956f2b047f58ab6979f00e455a4ac587e22f245628bc3159d2f26295852f0b8e0f9a5e1c5290a56145a541c52d0a5e0e741d783a115062b045dec05507292ea62bb852d0a5e43ec5608feb156e16542d8839d075e0e5402a8a82958b0fcc2008ac4974b1acc0b482fe973f017c80a4b938dde1a8a5c7d09b0b5d2e1e0d5901283fb01340fe435b811a0fec1ad4b85845631622a7c54f08b12dde2b2822496e308e46234b6d8dae1882222c44509e2139c26a83fb1461)) (q (ReplayFast.packedGroup 6 0x11dc3524a5582c640d2380c7e70e0126be37284ad135e295267ac1b5037a028c7a1480799ea3aec403840508023af28aec04d03fd405e28890169e071b9c4f9481390263c0a8adce610d1639924ccce5d1e2a1a34788491d92be0b3c4cc491582261192458cec91dde0e8c64948ab85a60b4448a48a1859a247244fc89f114222c244fc8ab05a60b4444f48ab9156263a8acc51b083d44c613c913105f9455e0ed86fea2ab0e1c0304e6d87422a6272ace551cda0e847244e9199d23a441fb8e7ca2a7166c1cd51518c720a228a6cc8b1dce0ea478850c5826a4312508c4f70a0228428a5cc8b1d820ebc788513d8b360e4a24cc021003a00541038f4500c104ce24c8132933b0b4c4ce49e193c244f425784a9139124be25b84ad125d44ee25b84ad13951b7636f86d10dba1b2489d4ef59dea0e8c76d5149812602440e34d0d802a005c072448b80b20e5a1bbc66706ee343424551478b9a088a8a2c3bf078a131c1cd513f813a071a89ec9d3094e27924f0c9eb139612d44f0513b9376083289cc117005544ce0c080c2a26306d41635027824a0b2a7bed0d3204e3df2896c5cd0441449e2ef89748ed307340a690910ed20b7a88dcb310775445e3b587748f4b0ddc29d87a52071443e0839106a213170c2f4510383e607dc1624aa78c122a9a807c515201d3ec67d88c21173943e61018060a1c31b2436b84cf0d4512661ab8353093109f613e9030826704cc24f49e3896a278a86ec15f08c9436e07281c6a1b3026411150d79456285c325896c8cd72904325897488673c4476083a11dcd049e068812706ee19ac21950d582be144c27650c384f23d02859cdf9075e37b2856c6c90dae1a72630cd170d1a346a626cc391a2e0ebc67b47a3989a0a6c63044338f4610ca852c1b50595426e27684e702c63f42848c6e90a7514ce3748532a0f33fac1df4d0d834610ca63ccd0d18f141d66238d77075e3652033d0d700cd41862c9905ea09300e41b2502f82d20584232413982720b22816c4c10d4540566488f1d07523bb2809c4711be507f62cc81fca023047482c4fe39c8a318c1d18e5283330e9c775417f821e3f8a0bec17d033205fa454c4ef0a35228645482cf11412d161538b449ff710641b641878126061a504c5df141132660b4830099033ea40384c199832083263ccc99190231e27fac16902be0ca2249c05d09260e627f1c2e705152fbe00a8bee8f1f366414a8d4a830f061c05d47438e861e3c7bc4fb18986428a7c6c6c90dae195c34e4f7385d6089264fc107051106560ca80c098e71a347994c37804a02ea614c2010591309e100901e8cd319a434a49af935e14ea12cc2590c1d309604a80be984301541cb4b8f971e0d8260cc01d0445301e12c822095bf15dc56f4aa18aea2a8229ac4f30a691a962bb86a496030a6c580462b8bf618aa546c57715192c260e7902c95f32c2457c4af5821e2bd254fc1d1153d2f8e07a90ae97c3161c2f44bd1806e301a537c03714dd2f0e198913c977713dc8614b9b83a23fea40bc521102d2c962c28b9a826b04d45924baf862a401a595c03916552e8e26190e087bb144c1ee4b9d83c24122400c51320211fce1a4880083c7078c3f94b9b80720d825cac5930b2a3702184c85b10a60c244164b8983ee07d45c1c3230656057418046d38aee1b4a5bac043081e3fd25b9c4dd07d92dc6081812296cb00f42c583b51eb12c162bb8b0496c319f48524b598a2242625abc15f09d52d3e0ed853e967b01741ca4b298b360e5a593c059038d2c9610382c883af075c06a81c696432c845928b0907523b12592caf918e92c865908af918e52c865848eb2962f0e846c24b0f98722dc46484b09875e0e8c7754af9991e0e8463f4af5837606e4561c63d05152ae629780d9038d29562568a548f8f1f1c3d74aaf8bf2033c3ba87730e461dac3f0902f01dd2a9e302856e953f03348588ff2951f073437690909017033c2fc84328f87025411241d983b20d1a29ac4a510161f0c29a4a558dca3c0a4c0c4610aae45121aec62904e9003e60b835d1752003c55c911f184e2ff44c08bf309aa2f7a4c0cbf30a5a14ac23f846714a9003e0078bf886bb2ae41ba800f15a22c841ae820f07810d7636c86cb0d4630945fc852d16f61a4458b8a1c801f003c1ae8bb4906b063c7ec435d957220d41d4835d181611145908aff1596162c0228f59045a08dc59e8b99034a0aac2b284cf0cbd20d68788aa4801f003c60b437f888a2aea1a5c5871fa9003e55c800f0aee2b445818039169e07e45618aa6801f2ae41d0800f06fe0d745878b8906960a4c14e8b651ee62e8a224c587193e15942f4437f801e2ae4147834b874215dc1ae8b0f007207e439d8717028a3dbc557400f9572003c57f83a10aee0d641ba80e900720d8c3be87e70b621a0460c8fe2801f2ae423680410696003c147837f08922e0c149829d16c22bd45ce4449851e01045f281911e9a0a5a1bfc28f00822b9c5848be503222bb40918291020e2b8a1a5c03300720514543400f88da0e842bb834b01d214ac54f8af90e0a1124398800f03d607c41bf8ae3088e0aa441a4449874203a4296852b0892112c317837f1302012c1548145151d2be6294852b0e6a1dec0fc836116120fc45af4a9f8aee16dc2dc8f8d15f207e45618145153d153e26a854f06b5) (ReplayFast.packedGroup 6 0x6fc0d88148a3f700f45b881850f11049e2fe812688b3189c22c51138b12444a29bc1cd0a6d058e0b38162877b02241de51f1887647c43a243e38d5615bc1f184eca3eb05a4357846323e947e63888f8ea3ef05a48fac6b305f947ce0ef8346a3cb47941dd51df8ab615b432c435586aa161c8ef4edd8d921b1c76e51e5a3ca1c420b1c163005547c60db843709dd47be0f085448dff078437f50378d9e1b1434e46af82d240da355c6ab0d5e15ba8f6c6030e8947ae06c8440a3d301147ac51e7891a13745b9856508bd479601f83c2a3c71bc429e51e18b8a171c2734a498d1629228efc5c70add477601b91c10f260d828edc61d0dc144961db91248b83149c291808f0b820f528ecc60323af1bbc31051d58ce21a6a8e9c437091547461da836ca39f1eec25d5005808240128e6c0972397010405f51c9812e02fa8e0c5270a464702283c5230a42141a8e3c5230a4a189c22947c78a461494313846f238e1f1c22951c78a46148423785069f3b024c3c447d78a46149423886270fae3e7422951c58f7a1e321e6c5270a4616e41e651298a4e149489451c38f7a12ea8e0c08d079d2a260228a88a37f042401551bd8dea3cfa8ddc04b06f546e60228589081a1c42802c18f200946de317845a84eb18bc13a51b58d220ec42da51b3803e081c142470f89c211942308675214501ce039870e87a716e41e94f898c063e243a651b1866e19cc3704b4d81422d328d5c05f235546be0f0853ea35b19c434e4f3b8036009c05f4d059e76083267cccf91a0a0e8469151ab8b460e5a855c2ed215518ee31f863b0dc135e62378d789b3711c46cd48138c6a18cc370432d839e1b9c409832c9f57073c183807c970303447d54b7f97022dfc0e3417d88ea05f27c2c1d31f0946a6337866d0add469e2e487c2a1231bcc84850038bf2185a733c1cf200539267338e6f08e2392276ec3831dba06f42205003a00603ba8d2c673184d465613680e30c1a46528d1c6e92191468635f861897172e2c4c7519f892e01741cc40718ce2127a037c071000201ba8cec5c707dd466e2cf86e0a333109421091978b123d621bbc4af06ed150637884cd0a81463e08d811506723fa40e3815b2041461e0f9825e816f14540ed85430d92463405b907b231e461a8cac43f1de2097a8c3c4cb09860ce40ed8529022a04f408d814522c63fa485d81c702b600ac101900f04be461c778843ea1f3073c3ff500f80ee43e22b3c059072915668258fd683c717ec2b340b7816e145483d81db2326403c0f186c5023a15640118085170e03e40cb80d3171240828c9c51520f6433c136516793aa0c144db47f7839e1bac557807c8acf1b8c8b3455986aa0d442b385590bd2109a05bc515219e02da1bbc5f90dc616ac30c87f70ffa1ee41bb40b7a31a02dc059907b0a5209b419c813d028a207c8c8c25304210dde3b583768ff7161c3fd85e8a31f0d541a885670ab217a420f518d8a2a2d3a8c5c96d0622275280dc5f90ffd03c680d80f0a313154c2ae85e8a30f44f45cf8393167a0e542ae80592176089412f518587260e6402c8744a30701141b643e78b9e0f9a8bcc5c50bd1424618f81d8a0b71b8c848400f801e301281cc1e1099a3cc637886fe9de73cc41d48ef293ef1ba44fb50259c8a0eac73042598b9a0962770c5851dc13c0e3728f02980f17f481c4a1d8b9a301a509c031068109f633b827c827319f409c43dd8d5e0f72228c34f08a110b6293842c80d300bc0344a0f941e284c51184a51439381e11c8d3299df33746ed822b1ab5286e6518cee9427283c2598a1a941f284c50a84ad141d330681291791a3208ac6cb4ca9995208e41198d36995333041168caa9947328c6544cbf9b5a381c6954ca3847608c411b8ca29953416c654822d197d416e11c905aa303460475983a51d892ca602a8b28a3030e7c1d58eeaa2ff3bc4210517d8b120dc28bdc3f31a1513f627e850314b9378e1158de292a7161401c8952a00b025c20a80c29e573cac8025177a2ee45ca8bcd0251bf53e563748f950a653eee3748fbb0c2d09662ce8258a2ef34cc1198ca6a04b45dc1169024a2ef32bc1198d3aa2eb15e41d4804b1e4945ce6b18ce30456377282dc233047634d2619d05b18653cae7958d3f046632c28b8c233047234ea82dc233047230f2802ce011a4a08ac6d147ffa00a1ffc82d516f99d235ac1158de4992f11e42368c96a16716046d74ee18afa15dc6d6457f8af215fc2c28ee0a0e3365c1fa8d8c8ca7189c3294a1b8952286a811d07109a13dde7228c63075e398262bd0b318ad3cce6358e99075e39e2619cc33045a30c2703c22b1c0d2e1661d8b85189d3cae11690229e4b00c47bb81f89d0736046f782291d053b967a1814899031f2c0198c809daf08a47524ecf9e4a3b5c772846b1d9d3c96792846908ee3caa792cf3308e23c9248ac6270c9d190e321891498a715fc0fc4c3f98a608b461f50079bb208b46ac4bd78dd62f5c803516d898e3e5a8b5c4f7146139ce2688fc29bd339cc11c8d6099db33b411c8d6e99df33bc6f4822b1ae145a668c8e9b045e37ea848d0910b562f628b3c5ab0c314596375832ca0b71bac30b4fb79f6e18527c2d05b1f09458e0f982109f8b1ba47e2516183a63e1e376853b1f0e1d228afc59520bd3af63ff90049d7706b40de80f88d4b)))) (q (q (q (ReplayFast.packedGroup 6 0x1bb486687e0904b0c1c3fb47ff85b60cec3ff826510ae033c376855b0ad207d481480a51049212e25181488fef0c2441887f710960c0c67f8265109d212e41883090fee1ffc06786ed20520294132855b0ad207d4412c5e919811ffe866826510dd1fde37681d1219a1ffc3f0d0470e923e1c25188710eea1dac39184f121c61fdc80d87e11a1e202c202806306ea0f0c42f47ffa19a0c0c67f884b03ea1ffc8398231046e34ea3ffc1f5045e08d469d4309861220c4866886d04ca220c130826310aa20943ff8303060e33fc42647ff839e17e40fa90e322e21ffa50dcf191b2608b46fb43099062098c1844839839e1bac41c487d839e4592184d203016e0c2242bc857060e213a184c309004e006c05d4309a48207dc43e86c503ea07cc41886c904be06dc18086f92406099493083090ab615a40fa85e91435498628a8d48a483480c05b9240a48f0ee4108524183ee21f436281f503e620c4364825f036e0c0437c832690fb20c49018fc710f933fe0fb81f505f20bec0db86d119fd21f60f090cd203209942ad80270ad2006c2a1850f1eb20fbc2ad80270ad2006c43e51f98ad2009c1f5855b003647e2901c83104c620c479d82650ab615a40fa85eb19814336071860d19fd41f68ef8cc09bc7378c673505b8ada156c3304aaf82d22aba7c2c60704bd3b461a881dd0236408486880af01f13b3636786c7063241f417e45f18be2433274fc48d173d39ae17e82f90ba22a0a68fc6970d321b8263cc191012e40aa2f0c54b0bc131be33785a498cf31e46378c67073e31fa637cc7518cf0e9c1d68eb298cb11dc2358ecc987f11d423984671da130ce27d850114ed2abe0fb81f50d660c02447c51f09d122261a881bd01ba0384406814890bb217463383a91d0121761d183a118dd20e65579164906716041b1482f8dde1a6a414c6ed1f090d5e61f8c6486a30d4441483571112074c7c38315062220bc08e883890532174133888f106620a2447d247111d20ce920835106ae22244398832970b30cc5c24c9d8eba1cda641c6f30dde09b22f8c5f10ef1076618d81d8865b192c169832c8f6f192c196447b88f61edc3a84869811208421a9c27920610d46434835706a20d4c59081450865221673f84711d3d21a682d886890fb02ec930487b8456369243bccf710ee3442341c683167d21de2388d1a90eb31ec64183a1193921ce0e8920290cb01d436281d88f4b17f43d24863819e40a2430cd1f08ee11a4735435790c2128c1a8835306ae0eec431886486af0d5c25584a524c9219e375861890c7221443a48618946498c1ab8861094e12bc43b486190c212a481c886686af128c1ab926710f621cc251926310c612d481c887ca4cf21cc25184b124c6218a749c3f71d254996932886090ef40e443b52658946498e1a88353077535966b28ddf045633921abc35306ae2cda930c5e90845497e0538af6a4bb06ec370525b847235aa92cc2ab0655495e33982c4a4ab0ac413a87591ea61662929c15d05f13a2674483a11d454946292852308b5030e20e80c29cdf004c3ce83d49c1b383414d8e6ea49f164c5c8417182e21b4a926c18f0175492e2388acea4933d841b1515d8d9e1b1434f45998b324572923c26910b949160e880eca4871bbc34e50b183a242c429c4fbb83a23eea920c26110b9353e6d58d4f052a357a7e2c5f91f8948fe13c82aca0b70d441a9808909960f027a8c4b720b53cb60f085409e4705143504eab9e463b4c2388f2c910b0d5c25884b5094e221490e887a9c0b36a47558de7045a35b26d4ce051ea236a2702c229046e381291ec3a91d6d48ee301843a8887038c221523984ca088a85dc1d5217548de7328d99053a3a7291ac4b7096227924f1c9e313e148ce2088744a463195c350522f825a0b242cf867d224514de2808536a44b180c594495186a60e244a89224a45b170c2e286e0a1b7452486d411382261c2a8abc3f51cb13b8637891569b031b5c36486a287cb03741f2457f8afe3b846c085731afd48ae6d0868d1b4931ce6398f2ea40b1bcc902518f83aa463a68fce4708d6394268ecd1f1a3a11c469352298326048a913c59f0ce20e6a912c6710939488e52a851ca44315dc2ca8b8e9ac335843458d6487cb0f943a24acf8b0a2b3a90fc8e91e81454e3019152a43b04bc33884c90939486e2ef85031f752e461d78b910da548662ca85e6a42f168c7a0820c8ba702842e98222a42b18ec23252138b161982908c637241f13742324b2383c204b4591520d8ce6407a078c1cf062a029c078520b8de647ca904c5550aca1982821c955060e257a537c47914dd0c8619a833306411f863ba876b0bf2033c82180cf0eea1dcc39187e101da400c05285d7084941ae296906aa37f18f414651a18532263a7f7c103024604f47f7480d807a46fa34ac6e30ee21dcc40687e123421a52871c0cf21c5481e2a9855f0cc13ede7db8ff2a39b10548e6513f843e026489f52058ce61a8a5ecc5fb0dd22f648d152038dd241b48d1504183924102900c4df08bd19ae3358a388943190c250427581fe09d27c8cf911b1947fe2e383eca3bf15a42ad85eea33b10848ce8428a30f477c15650e98476329a859c64321d20ab26f7c5772165100e2018d969a3f11a423b8d1e99ff07d48c3427b84f60b0a654cca91bde36041158cfea3fb) (ReplayFast.packedGroup 6 0x5be147865b226603ba0a9cca719ca0a6c66740ef81de054c413804d0cb60c0c18481f7004e07cc0fa801b047e0abc92b82c50586222c36781b5060220ec354816f10fe3cec40080ba847f023c18481f703ea0aec11f884504e2085415c82a11a6108fe15d82db059505be413808f0cb60c0c184821502de3ed415c85d70ea20a8411f42cb86120914136828f0cb6156c2b482cb06510ff642382cd10b10aee18482450cb6156c2b4826d068a0aec0ec884f059717a40b780a522263cea15dc55b004e15a400d80bb0bd205be0fb81f502de0a8414a8ca51a6208cc6a9416f811e0ae40b7822b02f308cc6d8416f811e07dc15d8cd682a7209c32d830903ee07d407782d3059e20f41a2817905420a54698821502a61fdc0b78ca5014e20aa0bcc0ef059e023c3fb8845059e07cc1088179011216ac41f42bb811e0a4c0a98cb6857307dc0fa8dd5052635120bcc1f71c6a0a4c6d741538cb6009c00d924c81df023c32d802703ea006c077924d1ac903be184808f0cb6091413680ef042a0d142ad80270ad2006c0a9816f017617a47d3416f83b2214a0a9c08f01de196c0fb8027003608ac14d924d199d03be0fb81f51b9e34cc14d8dde811f0a3c82d404d8612054c0bc8827009a07443748724809b054c41388711ff2202c02684d302f2209c0e881530dd21484184856d005207d4439906d0a72135c26c84d5011e03bc11c823310d903be2518375061217ec19881f703e618ac30b87550ffa19942408bc3024a0aec165849f1085023e0e88309019a1ba429085fb066241dc393871d0f42120c7d087db04960aec2da404d904e054c438880b1ff205e40e88309019a1ba42fd80ef0ea61ff47da824b21ca18642ca8573009a023c89087990f2a21cc83687c90fce0e9429c850d096616c2047c3f907fa2a7a026c309019a17ec3a9824b101601347da8ff9011e1ba43fe90e5069a05b418485fb0dd21ff430c85730b761d4c1258521066207dc01381e900363b44119822d017610c4652862d05721f72077c30910e20744066872301da03bc37487d50a72468c29083311ff2202c04683fb074e150424184a5035205bc28687c50e520f4c890870c8a8303342fd85410fea3e847da824b22423dac7bc45418bf6439430c83d31ed643fa0bcc541110e054c0bc86110ab615a441685e920323cec8fc886a8a830c240a986110ffd05e6413817902a6072405390d082f3209c0e48309155e196c18180a720aa1c7c395888102f221e20a9c15304d222320a9c855104e216c44388710612196c18186ed16121d243ba87230ef200bc3b68fa10ed6411c8b085fd20d2301c38a8b8107f602340a984d7179d054e1d3804b069a196c18187490eee1bb40e885210612033419881e90d8612047bc87910f16004c3cb912102a613cc426854110812f3e8348c070e2a0e9c8908bcf0f392156446882720fa196c013801b04d202ec1938aaf10b621c44408855029e20b242ac527105a073c18480cd0cb60c0c19881f703e6029c84b872719a632ec37382b7112221544244d07873e341a899c269065541f60fa91331e7641f2899c309048a464a889c8270cb60c6c86881d1016e221a868c3092076214a80cc6f92031431628980b307be1082593c05d164d42962678b92a12f029c814507f8d8a41fa4eec0e1005524960d7804f1f2d049e4ee8925132a049c4f45095812644ca768c1cd24351d0e08a8ed08b6b1d0c2cc45b38b6a151c2d9459b8b36466a1a8c351231d20361a8880c87c70d441f146ab86a21aaa0b1c35102c505661a88158a0e70d448d44ee586a23b9267ac35119e912661a88498a0df0d44862502786a244e2553c351154d40861a890d0a0370d448104eb586a23ad2807c351212917fe1a885fe9e8b0d447a24f4386a23d0a015c351005515be1a8856e9f8f078484b4edd9dba3f1a41ec1f703e63f8441e4fe98ce21324155869e951f13dc5474fa783ea45da7d1c03719653e1e0dc925c98cb11d463248678bf6219a6f7c05f242d34f61fb91dc9a6b15e44a24d0f81be403a5c4cb890cb533fe31f92009647132c5914a6f8b0229ba13dc5851bdd01ce0958072826304c413d4cd1881a444a65cc41d032927de37689f68c0b025485543e58c0a0f92441c351048a0c247f447a589561e9227ec50509f921be07091548d53055c354486d88ca34f206cc0d90e89217e05485df1ea9215e3a48fa3049521362908309066207dc0f986ed0e921dd43b681a9109a1f6a428c3090fff0914136470d8bf61ba48378fb48cb7196c41381f3010a084232dc1f710a2212442a918706121ffc0fa885b0e1a214c183821510a2212442a8d3503ee37442b6855b0cb620dc14d8dea90a30c243ff81f510b61c344298307042a07dc6e881f31b6e20c61588dd68e1b1ffc42d81cf06120334073833103ee009c0f981f500362abc17c883102ba22040a58849017620b42918315014e32e466882b1056e1c3419e483b9076215442845418eda3e843ba8331019a073c2cb82bb035114560ed85150a8121560fb81f324ad21363329026906307dc0f981f505f60be436790a48fff482c2b681f70ab61ffc32d8299106d20960d683468fff07dc8c347f783ee07cc7f047e18dd217e47d39076861320c41848263104d0c26184883104c2216a184c30910621fdc3ff882503a2)) (q (ReplayFast.packedGroup 6 0xf7c05147498de61a7a393c16500551c966568d8b046634e2365c16502c200aa1bfc0410276050424386cb017a06041bf4723813e0fb2219d18108651c7e81080f88e1b0cdc09681c68e132e9432146e1822e047c441415184f20c640a846d99fb6172421146cb8036121c020901b01791b0e18c8fb88d531614824469b9106097a341c24d0ba50b7e14a82de8ccb016c02b81c68cc70ebc56746578aea3d2231ec4450c7706040e3462d813a071a315c6730d390fae5048a2887d30fac1f485cf09d517ae2c38aef241218cc31a81250bd116ee33884c50d45003e0078b268b37003c2cd4125801e04922b6c00f1a3d153e00790da8a83003c916452f801e4852296c00f21750d4600783508a57003c7f74529801e44fa286c00f237d13660078f9c89af003c8fd44d3801e2b0a243c00f2291120e007863a8903003c4094459801e341222bc00f236111160078b708863003c3c441d7801e075a202c00f0c790ff600790c087e7003c80743d3801e419a1bfc00f1ef50976007825c86bf003c40f433d801e26ea16dc00f1f01040e00781028567003c37041c7801e071a121c43f211d07060078b27072d06ce2ba8bd30ca105ee85f817a82e31bc426091d4805b18e45a2400f805a2fe40a2800e805b301401683ab02e22bfc1af802c82e300b41ac81c108d20aca016c02d17f205c458c402d976a00b400786cb0a5214b436c83b9048505c60168bb51826003c60d8bcd08fe11ac60284a3005a304c365852d0db21a2c34d8a5881d325a42568966815b12ac52c402d976a02b45fe911f182d003e552802d073a28640078baa805b02b45fe85290a56145c074802d07e2254c5da8a19001e0b6c60980e9006200b42c181f90e761c5c7b78bcc801f003c19e8c16801f0fc4074800f02e22ed2007c0450b163d641ce800e81d3301454381b301d202b45fe8445156a30ac19e8af107e22e440b8868d16250d7e0168ace867b02b45fe85290a562d7a13bc62f04ed0b2e25984a9130507164be84ad12f107060e08bc508d22b4460f41c188ee11ac5dc41bb8062417a0d9cae7152607140e085290a5a06cc0dd833d16fe0d7c268839d06fe2dbc1e98b8d001f00b4602800f0596284a1bfc0ad17fa30ac1bf43d395a22df41ce802d24950d7e3408031005a02b45fe8c05088a03a455d905f18560ebc5b7433d838206cc42542db8a5a14bc3f883b30aa62a5a15dc031218e3ea415d42cb9eea0aee0188adc805b00b45bd4297820e48a2016c28f015a2ff4294852b052e0f4c56882cb020e0b6c5818b1315b60a7c5768193067a051428c8123150e0fc4016804500962bc415d806d08e20d7a19ec3d3015a2ff416d8b13053e2bb40c982cb020e0a3c19e42db87a60a8414e82db174d0cf60e081b306790b6e0568be517f90b2e16582db16cd0f4e14b800e867b048c01e8148852f1b640e081fb05920a5c16580ad17fa0a3c222833d05422b648878b66867b11140568bfd156a443c5714297815a2ff470b8be5052e2b8c1488aec86631ca43d5854e85bf0ac413a42db85422b8a165c29505262c4a162c47f056e450c22b42bb95b62a1c1d18af0856f11fc7bc401187a6004422c42b5960e161481e904882e330140b8800e85672ea45f940ad815a121c294852b18660acc279890e856714ac2948c331219091e4be897b09ee2372121c69d09a108f62578a56815b02b40c78c1682ab12b453540ad837613c40d9819702aa08f40568b99014a437c295852f048e13cc2528a4d119e074406782b3056a090c29d42b58dca1bb453c909113dd0ace36581b30a562624188834713dd091e0d98b990d9604744bf8311068e279a121c7d3026e491211ecb190a5214b42958a7314ee111c533415582aa14a429581e9947e28e42798a3a835328fc0bdc17b0a0245aa0bdc8fd09e623ea0abc5650aae17aa0aac15517be0fcc5da815702aa2f7c1fd8c2d159505565e4815482df0054556415782aa302c1fc8bde82ab14ac2978fa517d605545e08405157d05561ff840115a905467669131058e1b1441241258c3e476a077c5e30bca15ba075c6570caa15ba047cb1d241a385a026c68321fd006e413808f106e196c00d81cf0392216c18f882c8037196c00d8853155e0c744168309019a0134331806322c50136440882d029e029c32d83030e3e1cac0bd84fb10f1006e0478309019a013432d8215024a052c0a6815502ae05444168881063e216c428801b0e3a04dc7d0877304921ae47d5401b8cb60c7c42d8309042a208c066830303d22d6444387490eda1dbc7d0874b048e006c12180eb047a00c402480ee803715b4014801b014a02a443583d71002144c0b79198824b0c2410a80cd03ea0aec59d8309066207dc0f981a9024a0acc1618848856707cc0fa82b505660adc6da42bb8612085432d83030ea61d9c15cc2490d7a413215ac65b06060c2419881f703e607d416f8db30ece06a415a8dce82df13a47de8fd081df1c2439d8c52811f03bc04781f703e605bc13482b9057620f41698fe1108d0aee15782cf07f90ae60f9823f9e4608420b7c0ef051e05bc37b823e82df03bc13480ef009a3cfc413816f01de0a3c32d91df17120c8c83d86cf155e221c42d888103a2196c181833d0eea1f54077808f05723f74251882f1122205c43c42b989e621e211fc6c51711) (ReplayFast.packedGroup 6 0x35ee6ca8d1704723c725bec23b24b52dee5be8b7b047208ec6b44b139626352a6bac5831e69328e65191689ab3363c2388d989aa7454c3104d419d0a11dc2358e7a9a731ba45334d3181fe00d45804d259f82166a68fcd11046a363a62ac40122f50f661c283d90add221e21f8fea8507058c277416182c20a0a085c10b18a9169607786010b49215644388549a1f1bc432e4d019a023952684cb730aca483a2e7c3ed0b97172c2e7446189ba11821fdccf707f63ae2683c31512bd341619b86730a8133ce67985d29a033404726839f1cad34061d283ab1c85089e178822705191b662ae85550aca1b6267ec0eb0d3d33ce85b861299d3140447c46458dae1b443228aa699c711b47934cdf8aae17a266bc3550841333e553844099971b442204c3d862a425a196c4a9065922260d7888889b3024426c4bdb8a0630f2356c6ad17b533260218ffa94f71b8c53d4cbd8072431a077ccbd01dd31e62098c78998f12fc76e4cc38256343a17ac64105e932f6135801a99671374205855507da0094232c55708c9021e041807b010e006c015433d83f60cf2658c34d1cdd25464a8807090cb0c6c4324cad862a497a387c1110e1d32662ff85a4905f0fc44174c73a2ae398a637cf0313f131a616391031e89318632d901a98b33be468a83f71d8526767e984ee909b2134166899c98ab043c0e34bdb84fe0bea11ec23d14c90596012816517b530f62828a66985748d44e984b31391307e85e8c1e815b12c425b80ac983f28e428088fe9837323476183af1e2d305e2438aac8cf319e41594119823204840154c13a1a6118c526433d80d60cf2605c0452331301e0b184e8980b32cc1178d40980308d41148cc897fb06d40518f4496d30c5c4704b2fa2162cba596c27905f12b965b48b2d04522b925dacbb5107d0bd617a810f05192fe66f38ceb045635b25f9d16f17e6331c1148cb097e708bc11a8d3e97d70edc6374be58b0e2ee2597cae9157a08ac5974bdf85122e0a5e9cdf90456345a5e7ccf7045637b25e6c2ef064e057c7df49d793ae45845194bc986560d4c1934bc59bee08ac6c94bc39f121d345e0c01d07352ee62408658976b2a945c34bab875630025d4cf91195d2e9e6ec8cdb045635625afcb5f189d2e66020844480cf00c40334a09831e28241954a11944a284447c46df8d9a1b7c310490d89e6243202ec05d025e0e6a5afcb5f18b12e466eb8d57045a38fa5b6c6c716d92e3e01c9220971b08b411c8cca90af034442b4b89971230f41188c40971308b411b8c5496ff37e41168d9494130a945044b7d9a32365c11a8e9a8edf32c43b78ce896f732bc11b8ce696e315547ac4b6f80823b925b3cd851b220e9c6234b5f845231c25a2c2a1159d2c9e76b8e00963b37ec1148e9a963337741148e3e95c7040c01548eb8472340a183cae3060e23aa589c6291b311dae752876b1b452c0e11a8ce295ff08dc11c8cd895e308e46d04aed996a08cc6a14ae7a2e62b9c1198e0695cf329c1168cbc91cb04bc33f4307860e2392571c315061e26c218bc311062e23aa56dc5c50bdd2b668238a2295ab121c54d4ad18b8e1d12565c67b20612b0e0c98420957f01148cb4abb813a3dca55ac49505652abe04e822494f71b9453d46b186021ab43584aad823e409a552c04121292a5e15089528d3f1b5c364869e911b19f4837411382263d0216dc2db1119213e4278528952739143468ec8950f161c53bc5410bd129662d0869d0ce6083250cc5d1143129363598c9894771a346a245698ad2156c2f4431d8e06025418e821e94330bb41104a0986020c9a4f8c3db0e8927be2b083969377487c38549959a461a3469348df814e237a4c8c6f30c55039601280e493070cf422c4979a136117a4b3c6cf05d20b1a47ec00f072923762af8fd0919f1abc28e48918b8a2236356856e8cf341ac33c856e8eef1ddc4f8488b911633cc1d28cfc91170eac6834887910e35d41d28d7e910f0eac1cf8d889103233c27988cc85070a0c18086b18d6215ba43fc1df088921e673a8c7290e334043468cfc87fb0ff47e8486d99be1a2c670486b8d1a3bbc1d48c9290bb318c73083a91ca519ee33d86770add216e355885982c613b22e7c5cf056521566d08d7b0742361a429c5c90add2146175809d178d213e17581c6909b264416789d2909702640724837906e212c758868f1d45212e34686911d4d212601b87f6908f1a347424845908a3a041d28e76908b0e7c1d58e8c907b31ac41e8e98908702ac05488949083029c473483f827a050c0e3481790ba205c73b483d87523a1a41dcc6119b920de7208e3d0d1638ea417c6131f1d20b604a8e6b043d20ae04980ba904f07ec0358405057a15042b74519911e1462412c9d5062a23e2411c9e7062a242240fc5870bdd205e74683af18d1204e3468d3520ba16ca400c5930fed1ffe7a1852c8fef15dc5c747f5827e051c0e347f1890e02fa3eecb930d42161c83947db996a1a3465b47a182b2071a3c8c10700551e2607b80f3038d1de62c591048eef0b3c4ca477385a2263a3a9c6ab09cd1cce8e284b88e4b027c04d84308b73101414445518e4a1544684822b1be11546116823919850bde17b8224802315ec2dc834d09aa189c39985510f2e1c1c00840e98ea603a23b7c2370ed708d46924753896e12bc4c1475182c6))) (q (q (ReplayFast.packedGroup 6 0x254c6c9422f845e254c3ed8ba697f330046028bf898db19ec51d4b51a2ea31b2438c9f107351f6e3ed823510e108be1178db316a134fe73c89531ad1065e0ac8196840b081412f4c29985206f485c4a7984021a6a4d8cd3f05650c2e188830b13610a1e53e84f714f1043e144810f050d2ff648c898d114e21cc4c54285820e0a12320cd471ca10a1664f86410509211e6ee884694772ff416348479d12221c10847db908e3a02117c7db147608bc6b78d72947728ec6a14ddd8422336e100826c994f3a9c7558de292fb336c5678ca684b7096c86c44fd8e4637748ff44f589fa13d44be4eb19682327c096852c980330045fc4ead840204e2755c23504523312753ccaf1a7608bc6b44ea5841e41e2751c68d0cad194e238865299cb339473242a3854648dc14f82a11ad126664cc8e9b9d36456a151d2370546356a74dc68f0d223c7a6b7c68d1add32562c483c49123224417f4a9395263b124b7c96f19293a4e10682109d2320dc4c74e8d99ea0522744c3bf1d0b44d41084e7b870a182421d48cf8e8a10f43048398864b233c1924e779e361a2c78b4aa7954e1d12737c43b087a015c36e4c9b9de6326a6c1d1ab087e06a2440c88111a135fe7878f1508de3c12422c8451d1239f24bdc97b04f6360c2ba8d7e9caf39fc15a8d6c888327742204e55820e021a727c335050927c601589dd13e123f655c88fc9297252c53e4d9d839a14ea6cdca6b1a83244c2808a7c81cb208422280e50245137e24184de94b7296c7424887910e0efa55ace91156a350227cc68b0c9d06a65cf870b226905ee0bd84f9035135e624684629a3b12347f546799f961b6c33c4ce3a296338c1d583b118e9338e76283ad191d0c364b688f9061a26da64bc435077d31f653d86e914fd261e4c382b293bb03744ee4c7780ae1102632cf1f1d920ebc6494c3f83a23f12538cb410531129e25a84a714e12ad668e846908ee0fdc7804a5b9d2633c20c6c18d030a071a4c3c33d0c1d137e7eb84df156a25c2485cec51e1211c478f450592161412320c64100e925ee13d85830af23b8a4b9c9731b3a25ea4b8c4831fa518fe4b8863e92f735e46c149739b56366c6be4885910a3ab24b7cc9718ee11bc63e44f592f613d44b74971987e25c423c8a5a92e330fc6718ed889e713cc4c444fd930e25c42798972835305ec27e81a89217242c23984751d09242e75384791cf919e6097849d0d8e19e217dcba50c860bea31fceab18ca3b7c2348f288a0b3a8475684771cfd0bee17d82f90c7e40ba27cc1a909f214144854e4d9e0e3c6c2388ec29c93057c27446798d9e1b5c33c498789fe13e44c348e991d2190a11ec23d141d23a65d288e89b3b11e42368d9c944328846bb4bb1806e32ba5d5cbb117562fd2391c5c70e4508f6056823c94b711bc76547098e1244520aaca5b02aa299a721cffd170139060c487f09c7f0c3c4db49a18632482a17bc09d05ed264e35584ee9293264c4a482d3059a26824f2c91d13f1264e4a48993059e279271dce3b12d138f65b6901e9c77288c16989ce8f0f01242ca878699cb39142388e5a96fb2df400e801f19c934b634786911a5928fe4f98315121d256e60f8a3e92b32a14277494b89e629e23bbc777131e256c168894a9293263c4ac82d1129138de04c883e9c6b003c0e381c101ba00aa4d3c09900551dde3bb82cd05a6269a703c67b203d22d64e289fd116a281c4ff832d12c1293619382a5149938066f690131bf9251e42689468c5b02643164947928e263a6f8c6e104bd34ce5d8895315f5251e4a382d112ad0f4e1e98d32986f006461b4de9a1b2213a05cc0b901663d0a6f3c13d1bcb121c82c4d29820e134a421c8431a512f06338902c87cb0f945e04ddf8562334a420c841115d2e268fb851696bf2e245af4313862625b25fec1bd17f9377604d81c69aaf2b3c6ad4c9d80ea2e941f345e186c217843fb4c739c8a254c6ad4b91a00e393a58cce4b12a6357a581cb0316322e425a8cd5712a638da030c1b700c11e1e3c385ae817b121c05e486190c23922165cb51055907164c782cb038923ee6398e4491830b6464e81f88157230405580a9112d230647d80a7118133866f48ce09bb306440604393a3560e4a6ebc41d018134ae6958e0a9bab0aac32e46f783be1bdc1a3435f83ea010404a910d1e860d7a6e7c34514320aca6dac1af1f15368e10e825e838b07144c74d87831e03021c9c13907262cf42cf82c89ac71d345f94d458c1a3512692cd911e2608b46fa4b279a4a2c9c11b822d1bc934966928da2989331241d48d869a8b038c12f4d33a0ae15ba66cd1e9084505e665b81791a892c6611882371a652c0e58c8d6295ff2bfc66c8b031ac50f1e1a2834314320f1c8968f3d05660b044274db3994e08bc699428d82160a32672c16b001d2bfe66c8aff21d1031680180c5101521b64368ce485470a8c71c41578b0e055c32f4d8b98aa2bba69fc251228d34ae732829b1ab5349669f82311ad5348e3388b92821f043c17f4ced82160a2a66cccd91aae08e471f49b9954e10ea486cc3312190c1618289b886270c4c4ea4cdf846a34aa578cd2315e23cba62ccced1d5d31562b28cde86270c4c47c4b7d9a4a0e62510c3ab1b291dbe8b3896c8ed713cc51045b58ed62df43b7447f88fe16d21fdcc5918aa0fea27ec4fd1209) (ReplayFast.packedGroup 6 0xefc07981dd008204f424381030422089e0f9805f005505ae19c83371d11035e06a80d316ea131c26780f303ba099c10881f303f601ac09e8881107e121c1b384190c7a045c556820b01ae0c0c11387a90ea605ac3568658844f0c0c1568463147e1d4c41182271b51035e10880d304c604f40fd806b03ba03cc31e81f3090e2ab4105828f1102106406a836704ce035c1d98b75098e09ac07382cb088e13ec3d4847a89f70ab4231847b8ea60702223ce8b1d522d446b642cb842207ec03580d301e6098c440841901aa0d9c0ee813d090e07cc13380d700862dd4263832b022e00ac10582cb149a2b12165c26b0ea6286c0e0c2f5177630cc49c8a5f148a29744f385fb10ad052e7768c911b2e45d478e40f99bfa08b46cc40d796ea327206ac0d303ba035c06a8337025a3f9c3398135090e01040fb40d584ce035c26481c101aa0a3c0738211173e03e4093c8251ad23a6463591751d0d03e606980f304ce035c26480d5042207ec035883f02962e7c052826b135220f45ba91e91992109451f8557206e27dc84d80f881ab035c0e084c904c6099c06980f3014a128c1358303055608448568a91173e20fc8f5814b149a146c50d8a110a36286c17a8c331776035469c8a5e81ab035429b8c4081ab049c06a8af68383034c07981dd042207ec035813d0c79035e0ee813d01a601048b184d104ce03cc10881fb00d618f424387891102040c1478aad111a0fc402f80d703820b2c21288251a7d10962c591e885970ab438490230d8e1b5c2868169104a284428d8e968383035c10881dd027a034c0fd806b090e09ac8b180f30c7a2ab402f878902960104268888d04ce0294590883d23d233242ab858b059628fc0b4899d01f303e417a8da881f3206c28084f714c5035e10881dd027a034c0fd806b090e458c079863d155a017c023888107e20a3c13380e701ae03e42bf8a4d1422146c5b48c4b12a631ea07cccc9149a284450d40d78606128c5908cc9149a286c17a80d598663102069c4a303ba09ac75d80f9170e3eb406980d501ae07045ce84cb099a23f421281f5042643642e9874d155a15742aa856512a247a466c8b21105e23b44ff8a0712c224ac4fd8a2d1402192c38a84fb088e11ea212c1dd0382132c75d8b9d11fa13345178abf1642077407c80d501a6099c8b18aad0cba0cac18b90d71809092632d88908383077407c80d701aa034c7d68b87094628d40fa90d90ba61d342ae85550aca0704263914512a20cbc28d84248383084c0ee80f901ae031c7d68f9f170e09ac8f481c119b220bc5908a03125623b44fe8a050bf609242808ffd0a6528d613381dd01f203540699163155a0cac6534a2f83ba03e406a80d304ce08440f98aad0656328a516c9fd145a28d45178377146d31064f3916114cd1c9e09e81f5020620fc393852889cb08ec62043ed89ca0fb25bbc2a70d612da66408f251af9027604e82f116ee33b218bc31716d102d605880b51e8526a61088b9f16411e8e3d18974929b0b3416989a88ee71dcc4a64c9b9c7e23e25c2cb8519520e8c2a84c45973e097c6a2913c91fb2e1c7cf88fc950f1b3c3628a86874f0e9c6224c8795da2e141d4855098bf157c7494c5b973e0842326c5750c9931262bc85750ae636c23d1c8e10a06262a1d3cc5b0f460e9c6434c45993631146248da0988b311414d8c5f07523872650cdff1d4208a46cf47a38f463282643cd891dee0a6c70f4c5b874a0ec46228c5b0536321a624c29b1c5d1a562d58694971b08ec65a4aed997e2e345764c4598920ec41d28c44971b2e3465f4c5383f2314c6ba4ccd9b2a3c741168df88c9b1a2c3264161838e042c0b0406189de018414149db845a3332182c30513b537861168de09a0f40247eb4b699a0e2da2196c32d14e537ae4a79033130916e672785b89bbb03040208e4087d30fa42744bcf979e35da6d1c0a7122533c615082951682352a5fecfc31b6a028a565cacb1c0d29065fe8a40867b0cf41064c9d876610f263ec59515bf1a4456f4bfd9226140c53e4bd993322f06151898e9597209c56544ff931625d427f897e84af095c4254bb5841e0f12279c97f09e6262a008c3f90021110e2218e6e921b184c64e42278a6224320b0c09d044d00a60148160974f0c6c831499d8a6231f23c8c6f11781173606d8da284b7173412d41f783ee1e42429c1f510a52546355899c910305145da401188de0042413c1f7104d18f6020863c90ff13144a84847866621fa117c22f0bda105420d841d098e132c25183f1073a211c13081df213a0d1c62a86c521362ff415187db18e62e9c17a8d9b11021a345dd8c3314ce29a45ec893897fb132c251811d00ea0454145829917f9211e044822f0bda105420d84c7108d08be117858912133f5465342f592122434487422f8bda08bc13082f50842174c65342f5845e077c62a83470d921b1436382610bda006c20882f501123a2217ac4c70996407c8188fd3020e3a948f88d430236146a117c5ed0112131c26583f1073a462462a8cf10df609b419c82111bba093412982550cfe0acc11782ad05ea20fa117c22f131d33c662a828f1bba3002602cc0519e1378e33a8fd69b6708446b9d135078535be3068d43888227c2602cdeb045635ca143c2871225300664f829888830e1c2204ba79d92254c6cc47db9d86)) (q (ReplayFast.packedGroup 6 0x1ac0fd86a70eca2fd2353c06b03f6084425184250d4e0cdc212884d07e2443419990f301ea030408e818f128e2b92426d10d1a660a3c1908337066643cc4268ae48d4f128c5d545e7876215342a485e68d2b1a9c139909e8b43263c4a782d112bd14b61048e06885f0eb44a9430b8616410a1e4c0990d29086e08d81150792057419a81d50046006c1f7801d0b4214b410d867319061a8a10dc33502ba07541e4811502360fbc10d811d085d168610d81d5066a05741e4811502360fbc08e8e13085f1a847e68fc902c9086e0ea833502ba0f2408a811b07de047404c821b0e1a10c43508211240e11621f7c02300360fcc77243c982ba0cd4011801b099a13241f78115023620fc4ee83c903262e244868463085d0f261f784cd0046133c00d811502ba0cd441f811b1106460c08e813d028a132425181d51bba35245d383030b4248347f386730502259c33283c908c6406c04d83fb13ae267449c8e4d04da0494763846d1e1526765778cc08b4309b437782110b4211624bdc2630421153e21d825b087910be357851687fb093410843ef899e057419a80230036045408d883f110627742a7851303220ff42a78191099e132408d815d066a20fc08a88830046006c4ee83ef023a075403a9253050a4834332901b013640dc2128a6108450ff609e81d5085e0ff4316874d0aaa33622a7c4cf0992046c0ae8335107e04544418023003627741f7811d027a07547e7854f1cd6015c9068285193e15941fe43ef831e064c8cc809b0ba6304c1f7919d0aaa47a22d0d2070b411b6e36d924321ed25860da81b9109d254678b8c8d1b26198c76149459c723a643468e9c927338041198876925715bc75a85cc91fb1b445f58fcc91f71fec651489183221c7a40fc41d103e2ac42e18891155123b60118dd89123161c56d856c911b06f46ee4881886630846714263973e42dc131486b881a4072433d1ef01592176012801704361a6a05ec023028604f405e48578b163d92417cdef173d20661d68ace8ea7160c01889448e871624877471f82861c7a393c023022a30da38fc0231bcd1c56011826c8e1f32e420e90868dbb1d3c7b745cf8076061c54d8091086114be2e780250a5d186e4ee861a8d9b080c13646ada32209b2355c0d5038d1a56855825b056518f62c182a1223a07e22cdd12318b515fe15a8ed28a873584348868f1b5d14de7e8863e8a67284458c452d82760d42286c69510f913ee34e86210cda19bc07744a787ae10848508e7b06ce1aaa250cd630b69126685589b0891f3af4433447b8e721f7c32890eb0c4e388a223c2a51e99110e03b8fc2847b1bfc056c23d141e02b425343ed83ea3d0c1f64159823604540fa802b02b238da1fec13d023604540ea81f507da007404c83510e4d0fb61128223110614b21e4c02300360f2433289a7107d0f2e45e80a711ed0d5e86c874484c744d463b820c83ff39dc78741dda3123f5412441d7872e12fc1cd40e79b323c8411c8d1a81af3c6468a82391b25035624783fc810b16540ff4023810a2b8401140b58472372a011c08500ce07748b1811b022a1d0c38f802302562a940eb407388ce11d47864067810a019c8fe808500ce07740a48ebb06ae01cc81f8f650ab602d2039c06706ae07740a48ebb1b6a2e64147826304ce01cc020812d1f2e3f0c1358ce301ae196c57180b5012e233c59e821108b20f2c13580e707d6209406a8d7081af019c671835703ba052413182671d7636d45cc8041025a3e5c7e1807304d60aac1088c5b0d4207cc22c86dd18be2b8c05a83cb23d63f4c04b80d707d63b3a1abc1dd00ce0524131812d1b650bc633086a0839b2e8c3878b368383166c1cc414ba0e235da04fc09f07da3e1a093c5fb024d019e0428066824f07347a840d389423d02033c0d301e6019c886883f1102098c880909d1506174c0b48555024e13342678f6522b1049e0698067221a03cc41f826322022a0c2b2855505e2077409e884f1732196415640d598e23abc8ba8e8e8187279c4d182d114d5019e06980410186133426584c301e6077413580e722c603546168127210e31543fd80b1083a3f4c2a186cd02062e64015828f008e285c4b7897b00ce25ca093cc2d13510356061814b024e1334265916304ce04f40698041098603cc0ee80e70afe08440fd8b9f00d62204081848707e200ac023849901aa05ae51589d505a2267a0a5c1270186132c06984c301e607740738f651992109410885570a862e7c7e986cd1732285c147816b0295049e06184cb098626a406184cd0996034c2618f65199210941088557173e3f4c0e08126859711bc78441c1a02a05ae07c8a1b08de363c1168df2824f217480a8b7f10d629aa06bca2d1392266c50a82d111f503561ab88191721030e06980d5185a03cc0ee8263042207cc0fd806b01860efc744805f025a305c5cc40c3842207ec035826701a6035461680f303ba039c06180d7051e010409e8103090e089c590812681af08440fd806b03ba2e62061c21103f601ac131826701a6035461680f304d60c0c92c832b051e030c26490ad13522e7c8f5888107e2107406b40c381a603cc1338263042207ec035832b051e0c0c06a8c2d03ba09ac268812f0082220408182a5200a121c06183f1044e3d042218b2101af29340e087da81ab034c06a80d702d6) (ReplayFast.packedGroup 6 0x228c4ab896b21c6258a170c14d05c108163058204951f284c0188be880d70364891923a80cf01ac033478980d61e222ffc06b0bfd0a36035828c87df01ac1f7472580d61c9205ec06b0179173e03585ce8c5b01ac316488d80d6223240fc06b103d0f1e03583c68a5f01ac297449980d612620e0c06b038105660358158813b01ac04e40d580d60352543c06b17c90586035816089fb01ac27e497180d625c226fc06b09bd0636035818c81cb01ac0724a7780d634a2531c06b16f91fc603587f094bf01ac71a410b80d6042a50ec06b14ed286e0358a868b9701ac2e5484f80d6213a4dac06b177120fe035883e8feb01ac3fa498380d6260a332c06b0cc917ae03585ea801f01ac007412580d604922b6c06b0ad9150603585408a5701ac295452980d614a226bc06b09ad134e03584d2890f01ac243448380d6120a240c06b090111660358458933b01ac55c444580d611123d8c06b0f6110c60358430880b01ac20243f380d60fca081c06b02050ace03582b2838f01ac0e3414f829e2a3a0ccc3b1033122e645c80a711e11aae03586aa930f0f0c7b247c380d6083422c80f717dd1c7e1548f4c86a7146c20982828447008c04a901104450bd617a8bbb1866298a111c023012a197490487c30446086c85783fc85cf23dc4da8a27117a410449942819136029c46b425d84ba3f9c617828104bb09749058a5e85033f9c14083530cc201ac4c382e704ba482c10d920d1fce19cc0118cdb0dde2e4c22b82f30e3e328a4c3c25d1b02086c906855505ce04b412a814313ee10e64868ca285cf3f9c140920d0046006c173859d215a170c2c3856e85cf0d4c7f3828108720974905920d00460b9c22b443995de40da173c6ef19b509761a98673154a097403583530bd6264212ecfe704ba30bc553425d80d62af40ef86f3143a286c1a9812d241a3f9c339802305ce259c0e3825d08ae4384134899d1322109490489870872108a50ec353241a3f9c1728f3d143a0c8c7f386f303be2bd43864a1b86a63f9c5538639156613342648ac70436147c609817b14352b1e5a08fe6957b0d4c191867304362f22559c3530ce648145524aa786a619cc4c88aa597922a4610d832286a73f9c1a982a524150d4e3398a911fce0d4c617924295234834545c02319b5297e339920d0046490c66d46078c0e33f216dc6cf05b52936035862d15c51e8603581d50f410f661ec8aa6948b01ac36386cf0dae0bfc6944a3b96ee0c9a2a7d0b70ba6153a51bc40f239119063209134921b01ac48645438a8648ac6ae4a3580ee01fc36541138226089a19cd1e90aae43d20dfc089078500662058018836301dc03f802a80d701ac0df81b1067228dc51a856315162bea51ac023156508ee2bb900080d701ac2eb8a37014a28d457d406b80d6029411d8a35161908ee11d823915d101ae57d806b157a08dc5694a3780d62b1a51ac235165e2e82517c63721e917fe2c387dd0bfe15b2516c25f1a8a2ca2507c2a502fd28263468b3e846308c4741443d93ba10f2501c48d1405281e26e8b4c940b0d8c3be87e70f021f7c328854d1da9280e230802523cd28061d79220846308c411b8de0846334dc1188d6693ff2c746cb49fda25a0cca272cc3109ca313a3c4c0af03023d143c449fba1de154c892492b8832065200cccb30e22005c00c8d0880cf04bc24380668ea3008c0604027804e1d421e4c0271255070e0e183c892c306dc4b049f780d61c7a448c06b1121275e2bb8e6c839b130c0e649c980d63772220c11d1d610086010844086bf008c1af437f80d60dfa26cc06b09b1095e02b8256936317247f645cd8c0e17324d4c041017618ee0c4806b0c7517862b985e0934f440c51d49a3949a0caa1e9c65b07a50cce1998dce8ea300743a8406780ce40aa220c015088113e62ba84f8933f01ac6f2499d80d62b52182c30512e924e61c98b60921b18b411141978cb607540cb48db808a3d1a307c6e3145518268d3917e8ac717248858de88a8b3e6438a44a18b86183a24dc49d0936167c1cb438f978a345207cc0f91e410e361c686e50dce273a1c6ca230dda274a1abc3571b2a15dc6bb43578af2161476240d98c1210ec1c780d90e8a03742b1855f0aa62ab40a282f081b310fc1ab86090e8a037421d838f01b239ec2b1855d0aa6236c1c684a10a89219e87392448a8b154c1b88422871b15742a985e90aa639ec1b885630c1210ec06c838f0e8a037430f838d0943406c857438d8c1210ec21f8e7b071e0e343a280dd0a8a0d5c13485530aba167c46d8421121a219c250490d8c1210ec73d838d0a8a1342250c4a103263182250c51b1efe0c9c25048db9eba17bc66048279146029c46d474f8dea354a2a2c60901b21d1421f81af028a151436fcfaf04d90d5e304855d0ba60d5a36dcfcd1b02175236ac3b124321d3c56e46a7852638b2320cf41104e04e22b3c58700be168c1cc8491072e44dc0f986990a8215bc31a863920d618346f7437d973e35142b38c44866f179464c80ee866b0ebc6444321864219047384321864239a42388e4a8643351c2378e4683730c345088ea080d701ac01190f680d7029436f806b185a0df2035c06b03f6084413586a70db60cd419b81b90642051485a8b8a8373443435386d503720ccc50482ac909b06446eb46a78d4e01ac0fd88688d4f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c31d4019812e02542cb40038b8206746088c09159213f40018019176611dc5fb80410322051401180bd154631e41f88b7915fa2f741e687ef0ea500662e08ac909fa06442e08ac9000613f43a0855b008610641b68c1102e22fc400c856b0a4e14840848fd3017a019c30d81e10d422664528417188e211ac5d98bf7008610640c880bc800713f42e08ac91822000c5d9817117e2471c3d588030f5a3d7c3da873d0c4e1064021836d073a2bf46019129102a2f2c5cb8191076a111c551914f16b905c627e85c11592000c5d984190086149c29185250a420064388836d0ab605c45238a5d14ae117430d417180062ecc27e85c1159210640218c0306da3044293852503ca290c25f817114922fda0f2c56b0832010c1b68cc707ce3f441f684e1021a07944ce400389fa30440ce8c090af61704564852315fa00e40018bf107ea0d943bd872909362f7420984dc87eb000c5f883f107ea2f74503822d1675000e01c8523238e1f5c00183f122562f7227ec19d18122fec39984fd17660ffc28386758f921e0433a44fd8b822b245fd873318221bfc5fb8c0309fa1e4c3dd8bcb15462fc41da909307e21f1a3ddc4fd17961e4c551912f00aa156c26c880c8f271a2c2928521076212e43de87bb0fd2201440e46ff833a30242e086ff15911cce0ce8c0918221704564847517ee1bfe57e82370dbf2e5c360c18f13ed0ce61d983388b8306742becc090a2308e457e44dd89ba28c227ec5250a420e94345873322510fde28884fc833b30440ce83f70b822ecc564839d0b0234f42be8bdc8b830fdc1ce819d0b820ecc5648c03179644a43c58797181e1aee1f8840d23822f722e0c3f7073a067460885250a422b245fb8c0f07e2103420b8bdd17f6470423a91c30f31165e59985c117590fde55f8bb30b2e30442c086c107ee11e45fd85970d8230442c083f708e234f435d8bf10dfe1b7c62a90f48edf0e8460146ff8c3e187426f86df98060e845e546c1833a2b2235dc597157e06746088ac917662fdc2c0847707ed165e5ee819d18222b242be886b176515f660186bb17f610445588afd0afa11c45858bf08afb00dc2cb8bcb0d821ce42be46c18a4a148438387bd238e2fc45018bf70d160eac25c46bb806e29bc3c2873d0afa2bf21fbc3f723821e4c5e846498b022812200cac917f610045d94597874220cc288cf61225106760ce85111822165c32485ed07e2107459d8bfb17ba11e42e087290ef619d63548afc8c9317b420d8bb28b2f067484041a7874244a20cecc2d15fa2ecc60185111676304401c819d034e2f742e0879d0e7a15f669a8b78834f09ac540841516b203020cecbb30a222cec1358c110a4206741148b9719722fec23c88c8833b029413281a7033a03b438e8fa11766187c3088b790072304460185750d821484150868d016e2a342ca8bcb163e165c02f8a591279144684e82650bae029401185110afa02542e48fed239a090a2bec6c10a4e06740d386bb0a42231c7aa8a4e8a23427401180a50bae1b042938523033a069c35d857d0bda105421f8511118a3d54525457d84ca4272288d1a70d66008c80490171bad13f62be8b3489370fd41e643ed88be3f44288890682c308844fe85290aba159409688e480b7016c103816087cf260422f4305a306022460781d51982045408d832f0aa615541f6815b01321c3410883fd08b1063626786a0830b0cf410840b78d1a192469a400f831a132c26680b703aa047409e91830cba003c0c2818102ba060c0af8fb909ae19ac1828e9c801f02dc0c684cb2306046c08a8145023a130c26681d50046006c41f89dd0936064c0c88fb9001e0f9c33a901b02b2026c03a84fd1642197486b876f14b519d6332821087cf063424d8191022a046c011801b107e277405b84cb23061334261811d028a064c7dc851107ce19d432e8b2121ae462c52d46758cba19ac63288b489fb0c1440b88b489af203c27e83fa8937008c0c68115023620fc44190cf213209b2188c87d222e202a0c6d1af0236045424d818d1106008c188908d0dbd126e24d8193235d126e7dc8ad3062204ec350812d037a046c08e908d016e008c136849b0e22155c2208c0107fa263c929830b106d126e188813b07890c4624d8add0046006c027901b0e4a2d3c0c98fb90a22135c5628191023a19d405b83110dfe462c81c865d156a22d237fc49b15ba2d3c0c98fb909ae04744928bbd0cea1bfc18588448dff126c56e804f037a2d3c0c9802300360d44492884b00ea1b1437f4311969e2b740de81931f72126c0278191023a008c00d8351124a212c26b8bbd0cea285c81c8845062227845f94add89362d3c56a812b03192b56011801b023604ec3d049258046006c02780dd203519d624d80b72125126e5a78511124a04bc24d8674924b02dc8c18ce312492b4e08e8d0f0dfd249681c8a17124a28ac2548a1e924b249405b811d2306135c7098c5b1dc2319c567c9471cb9003e0078394924b064c7dc4675893e378c59b449b825e008c00d81d5031a045408d818500b2277452f849b0abe3f5a26bc5110046006c0ea812f1f2e047408a811b09ae24944ee849b1fae157c33a8fb0958f00ec5b74abd825e07543d0803d1f2d2ae64c383c095671c944064311862225fa553c25504d92a961a08c52840b0814136496b904e) (ReplayFast.packedGroup 6 0x334215cc14d042a0ae2209c4e30a5d100604488691f863f344c140a381ba059c31680a2830f00f407a8a9b030e024421843f788de12121fac6390552484a0c2c45703090fb63728866874730ec618823718690e861499254873f05045264271a1ae266c4b289b304e238b21c0c3ff1b250dee2e98cc086f341142684075862e01d418542c18582071a19bc20306a1087e09e8143090e006c4fb89a900ae406a02dc05700b5042e0e684d3004a087c085429b812a42ba148c639054e197a128c9e9227627aa10fc24f043d082e1da83fc83cb09141848eb4839b0944896400380061d520d3c11b0f41067609687a082e739c46af829b1c1d05c604491b9077e084402f82692372171c1e283bf0ac2451421b883f1c221c8c55d89a281f730f40d08cac80cf2894016cce9142d0016002826b003600b43ee85e301820474904404d82be2562016c0050b0e1bbc135801b0d2e207c2a085ef082a00b407785ff0992013403387a91c91019e10d8fc0809b010400285870dde1a5c2a085ef082a00b40778c2d04d6006c033820b103e17fc132804d0b46083c7448b21099230dc5428c0707e2198414784cd14221f6a033c26b00361bbc00286970a8217fc077841504220cdc47e80d909922ef2026c0ef04d6006c104813904220cdc47e806b177900b60028697003318d409240058c3a001413286ef04d6296427d816e800b40dc092866d0cde03bc350821100a23d72001c0051796013400c802d17ee2bf46018b7900ce2ecc07d800317e211b4331829d0dbd000e00c8bf7145e000a07dc01917ee019c5d98afd16f2000c07d8a2f17e103ee1d18293160e1ecc0b84067805a000c02183b3209d01365518019028a2fda00cc067003201345d9802d012a000c60e8c09167608b457e404d805a06bc0d68023135100660338023003600b402084a300323d0c07d8bb30946000c5b28148803300b40018091012e024c38687b11c2e1ea40b9911f00322edc0268b5282e7148c292852109d214fc53640fb800a2f2a033c4a3005a000c03386371fa603ec0f08173005a010400181e10c6e3f4c011801b021200ac7cb83ef00aa07320b9c09101261ec207dc02d0006008c084817301f606b40c48f390282077c14782ab139214841f88a3f152a10bc5754173805a008c00d810900820014048802b00b22f2a07dc02d004603ec0da8093135103ee00186370f623f4a033cc0315fa0eac292852117e211a465e87810f7a12e43488b7880a3024404987f4800b0144002802d00062ecc5f880670aaa161c6048c0315fa0e840d3878b0e0a1e5c3bd849b164a2f741ff8acd17f5019e0288bb30ede019c38287e5000a2fc40288bb31806164c76a86812232000a033c05102e62eca028c0510006162c7b2802c80a300b402180030b160e746019129185a189479b878b18120fc40338bdc800b03ec5fb802d000a010c00190f1209e0794551839d0f2a3d7c0284005800a2eca07dc0fb08ce06740b883a281f700145d980fb0f5e1e5c0f2c003005a447c5fd858b0a4e30b479b81e5181106763d787970f5a3d7c002802d0006149c0ce8c1d223e162c6048bfb1e6e07966118bdc833b07948948bbe81f7001400185270a46149422a8453001a15341c0878d0f7a03ec1ce842503c903ee29285210975001629385230a4a0674234839f05221154229800501f50a4629385250f5a1c1c7af878106f20dec2a38b1a833b0a4423683a3033a05c21d1c02d00062d745fd82a9221d0a46148877b0e0a05ca148c5230a4a067422a8453000a15241b183a107462fdc0a28aaa833b1eb47af8173834e300a07dc00d0a9249241bd404d9eb605c2016c02d18121444564402d805a01345f8402d805a0fb4601404d81f62e5c0018a6116ba0134291852501fe18bc22d87b50e7a300c5bc8291160a2bf207dc0030a4a14840ce8dd5243a40e4539402d809a0d6400185230a4a10040168c0901f605cc5cb82ab033a2bf45f886a90ef61eac229862315dd05ce07d8bfb009a0d642008ac90a4614840b986750a11067631b819c81f700b46048bfb009a000c2368bf10c6e03ec0cec2ab15dd03ee5cb8afd046a2b22016cbfb009a000c016847308da2fdc5f8863721ea2f2c1fa8c02805b01341ac85d708522fec2008ac9000614843f987810f9206745cb82ab005a2fc431b8fd31466197426191e2805b013456487f30ef61eac00185230a4a115457980fb16ba00b41198b3a87eb2b24026803707420fda1f6c04d0aee000c2c38ac922320fb45ee8d3d073a0eac1d083af17ee2f2c551869900aa123467f81c087db10442e38b73004a4842026c003009a0e742128bb2879b44242b687fa86cb15b455441e5874a2efa026cac9000601345d98ff1084a2d941f883b31546300c5fb802f079a2fec57e83ed06ca05b40f287c50e521aec11c8c0887db1494290828f06822de439d86910f7e12f21b2c5250a42236c1b28bf10f5a119c8e743cd982a15f2026cbcb000614945d98ff107e2300c894878d0f161c1c3e487970d7647046048bdd0ae6102c5fd819d172e0aac1b2816d03ca2fdc32e90f10d0201345514365808a000c291852511b61c7c0918bf116ba03ec8db41e58006148c290850908ce1de45f8419d8a4614840b9850a82e318bc07f925080cf1e5c1e640518a4e14948dd404f80a2)) (q (ReplayFast.packedGroup 6 0x1dc146901b15aa045408d89dd02760d440ea862d018e0e4c5b080ad059e071479542cf828a02240078023023a01dc00d828d20362b5409d835103aa18b408a811b13ba031c1c98b61015a197486b8d2710f6380a063c0c700c6197416790d7128e3592167c2cf1cba0cdc25885f10bb212dc73388ca8be329944648f031ccd12c625a84b114f90cde61589e2859f227c4a48777059e12c42f889e4838b2afc21941918046006c19b40b9823a197408d800f0046006c67a8191031e02e485a81c509fe3282315c1150236008c00d89dd10de1e82312c0230036330c1a8461b910a395a2ffce7510f239722ecc6ed18dd172e55f863e8b831a346cc459d89ba3832006c2950019087e011821e8b2f24946da42db8d8a0b6a2bec033140114962ba8a08878f008c446419f849a0f1a04fc5cb013d009e00b8026821b04340cf4519802e15f2271c3b509c503560d58960813b06dc04e4021837a035200fc01f004113f61478cf089d31a845ec44979fea13a20d6c39d110102760d5809c81ab06b406a4489a19a35ba13cc279058511be2dc82bd01790f9e21482f4803318cc00c436b98aa286c1b2419f892e23748cf415382a613742928cb6810302047e1404388de05d40cf8488807f00fc0218596807f00fc607836d06d6005c2aa9239198100fe132803f035606d41978555121a13f201fc5970772084401f81d50cca303c0ac8cc0807f00fc1f38cf309fb303c66043e78b2e131c27e8c0f07ce223c28c817b01ad0f9e83f903507cd165e01f81bf230513f6846918289cb2664471403f84d60994134803f226a083c27e84e51b6a3f0c3868e131fe2078447f89991186276451e8937014e1bb418a8b08807f084401f91d089cb3fc40c69182844b089464343a38746139411c823518e115f601280950d3515ee4ff8f6d046e420a0c4c0b303aa060439383ee809f00ec14d8835009e06222b5c88b19f115267f086771681151e2a38548859f0b3c45588a1131d0b3e48d8917059e249a2a4c99712ba0b3c4fa4547929a1dca29fce4d12a114be5ed890e8a5b1bc43154527973e319a292c2951949148e3678967058e0a9453b45219a1a039228bc4dd1a5514462888039006a33da288cbb11aed142e01a8c38885f10bc5958c43005e32aa284c50919f600d46be450980723e8a178c51b084103862a9855f05e10366070843701b20e6227dc72515590ae637784fa8477164c11d42859f421d8c15c4173850a05ca276c6ef0cb90dfe011883486bb1a5c34c8a1c861b0e5c262839a822704e408981328313196c7ec8095030206240fb802b105a093c08142c588ce0b12095c08902550bf64a2898e825700fc8cb90fd02560bf40a288370d420c34091813b0282196c03b8aad0c5a328a186c117020e468217ec12b01ea06e60a0813b133d04ae87e8145023a20dc3508bc0801b1d5c7a582b106ba0034042412998b204a466f8dac825308dc5c6409983be196c04c812b037204a404c81df0046196c09d899f051b008c1bf80b3203504a60ef865b013204ac772809502523ee47cc830c8257005c5634099813204ac01e804519c504ae37b828d0132077c32d81b9025502662848098851b17b45bd41b9803a01dc772412b82562dc437b90cb16f504ae0ef865b194e10cc36c8fed04c229342e9812f119e2cf2094ce951b2208a46fa4099813204a40ef83470d8a1bdc7dc802304c20bf46da8fc302923e0c0958e5d18be35ac28582ff051a38541498bf3008202ec060809707e2254c73e842508320ab427681b88a173f64108850b08b10bf6130809903be0d1c362807f00ee0bf2285d1890b690bf6011865b0276267c5f985290c5a1b2c17e8aad1e99026609481df068e1b1c37b920b0046196c2858fcb025e3e5c24f899f041e01dc406922f021218b404c911511f60a641568e908a173ee4186d20b015904a6186920b025228aa186c26103be0d1c3628c9b022e02640da82ff0ba604bc7dc920b00463f6403380ad23ea146c6cf82351a4102660ef83470d8a196c0a48a3508620fcc04c82fe8253077c1a386c50cb60c34094814900fe01dc51a843105fa0bfc04c81f68253077c1a386c5036a04b409482fd22a22662284c11d241619745ec45078e721cdc3ef87e7103913d62c182a10d1e43b43a944d385421a3483040038b7e000a250cd1d091a44d42ec843e881b1674250408180f2020436543e9804608ba1afd0251cb90a1626e8d4e822307cc20640f79fc631ca079c1830316071a057c11121b9010e3a880430c4a047405740bd85660ba426940af817a02bc81f8043222230b42aa855b0ea2063c07980f70532063c0c08285148a1e2410f901e81ef063c70284cb09e903ce7f6835e817b40fc05784cb0a2d02be4768043017a0cbc2ad855709fa062405780430fe208140b781bd01aa301a057c15f01e603dc05786ab16ae332c1f444fd8766460a271c36f0aa6448a270c2a5193d137615086a6897b17b48c48c5519ad12ee04483c523de17b420b91ae80e701cc783846b1e3508160218a36816302c404a8091040912e661b87030d3510a61948ff50d66412c7be440d8b12171c214840d0cf644d224dc28f0bd5121e011801b0aa61574296445d8ff6116e30e861f150d1156548832a885f00dc019803918611036206858919a22b6c092442984ca) (ReplayFast.packedGroup 6 0x1c8c17c4287988e08d461c427198d63a641d88e9484431a44143421b83be3a3208ac6f30229085607a829a840f1b1c339837883d301347ec41d58dd6073c0538baf062a30f43ba81a102eb1cb40ba4147a0ee1f8409b86910fa6468a09fc01b027e051c03f80770a521b2c42587f483a72c840a28432838b174417b41799e4205e411c89da834f1bcc8d6418390fe060a0cec2552269065e1838b2d062d060e26286a08303041c026812282df0f64667415f9a56145c3c74159868609b20aad0650b123344884843a826b307c297895a823719fc50e4115a0e61a8a05fc023017d034e2ae83e481732d9c80a8237107901ce0398d7e813742b415c405988ea11ac783404d80b20984026805902360754011801b0136034c0c08189078e05bc05f8095012e27240ce87b110ca02e2069c09b00b2034c04c80891c2636ca069c09b022a046c0ea819303060fbc06981351c26084406391350aa61dfa09ac0890e4a302c84940d3822a046c0ea809b03060fbc0c98059023a013432e826901a60224392919907f617b433580e681a7016418d819301360474026865d022a07547098f970422429c0639135038a157c1e0853704e1026e0a282110136034c02c81d5068e1b1c09e811d009a1974134800f0046087c89a8135193e38242948ca3231208bc22c80af204504d604d8059043e04f413481d50aca315421c40d383aa01641a386c7023a09a480f81352062087c0ac886516823154651409b827a016408e831b01a6026c070c5490591026e0ea8059027a0c6c294818f1982046c08e81d50a56008c00d81830cca406c04d80d3022a016409e831b0a52063c0c9804d04d2003c62a828b134e42a432e80e11aca0e3c6cc84dd09e50386677838f09fa13ca069c183028a016413481d501a608448c4845881a7016418d81d5027a14a40c78cc0809b016408e81d52416098412e86f3030601340a280d3206e260c10840d3a40e057a026c21b023a016412e920b0306063c0c986f304c209a408a811b001e07543508fcd01c2100435183ef2412362c0af84250ce21c94110804d084e201c0f4838e80b301640aa91a50436047419190a71aaa034a0aac19700b205540118d8123ae09b20cbc059023a055435080232412006c0c8c7dd1b15057e0c184590421055609e814500b2034c10d811d03aa09741918529216a08442f5821f1945034e02c821b01a6055426784c9022a046c08e800f0046006c4bf898b12be255448c896d130a1bb40e987a50a6a25dc4c489dd02be20fa0aac0d300b2086c08e81d50d4203846178fe7129e4824063891912aa0c2c1918221042a36dc4188dd081a7016410d811d001e008c0aa8fcd01a6262c4af88a706162e6a0aac145027a064410840d3822a046c08e800f03aa13c427984ff02be412c1f740c788b2110c1064059818e003c0aa8f0300b2069c09e862509460b3c0fd811502360474011801b1316257c19b89dd10521e84103815a818f003c0aa8f0300b2069c09e8625059e128c0fd80d3018e047408a811b03aa008c00d828d22da0a7c0cb89e7116624a44f6864b060a2474103819d13ba0b344ef430583a226ba0cbc023001e047406381a7094605540ea80d3051a45b40cb829f93e6299c46883510f6e29ca146c9d5144a065e169882882ab034c515811d131e01640d3813d0c4a0b3c10f80c70cba045400781d5004645b40aa826d0c3a187c4b883bf182a46e4724819708de05cc4a58a6a832f046c08e81d50532065c7e791b282ab031c08e8059034e0554167865d043e3c8478e8d1919223bb4112c5751581069e02c80c703aa3e5c1e1822482ab069c06980c7023a003c0ea8023051a05544ea89e712be22cc4f9916d0c9607444d789ec82ab0a3406980c7023a003c0ea802302aa262c5128a6711a245b41964155851a031c00781d5053e128c2598f9702a90a7e0d38828851b069c06980c7001e075451589f914d629f48b68a75094a20a20d3c2cf03f6031c08e865d022a046c00780230036069c7098201040e128c10f819d13ba0c141a885d9051a0cdc1d388d513f2250c68d829f16110e9e3258d1a86a3262c4f982d314f90a36011801b022a046c0d382cf040e06744ee80c71c26128c10081fb001e17641468a5311aa0b344a1428d8046047416781fb034e08040638e130946006c08a811b040e06744ee800f0bb20cdc1828159043e1974325828c866f25dc45382cd12310c164bf8a6b05a6279a166ce4321910a362eb823902f1069e08e815b8b42279416682d31355016606381d500b245b40ad4059844a031c146813d060a121c0d3862b1fc2407c1cd867700b211020d3c1150236008c00d805f034e3faa182c28d027a0b3c0c89134859f031c108428d844a031c08d81d50046006c7098ee5051a084408a811b1fd644d421f8489012e0c12146c0c7078a089606980c7023a003c26880ad1c262b3a069c0c7073a034c0adc211173e04bc14640d3873a031c08e865d001e0b3c8f4855701a613440568e131cba327c1d385a081a70e7416791e90aaa154c8c1811b232e031c10881d5025e3e5c0c8821f01a611640ad815d0449034e0978115023a008c00d820701a6406c39f851320950b3e0638b20851b045408d80230036017c8d581a793ba069a0e2c39d1f2e149a063c00f023a051404480230036))) (q (q (ReplayFast.packedGroup 6 0x34c20e6c647052a1a3411f898e838b008414781c51ab636546978d4b0d1a11920e2c28f038a000401a8cdd1976334c68b82b1000e3d5c04241c58b060a3c0fc87370fce07147148db91c16334c751839d157e08e471541c5851e160c0fc8735038a491c1478abf039a07d666e81dd8472398a0e6cabf0b0607e439a87571e9607346e482b105be166478483391dd507362c181f90e6a003405a8cba838b3c446e2800d1cb9062e3238211076a0ee42008e5c816f160c23d81f8815f36ec72e8e5b1cbe382c1628e52804302bc7638d77016e00846f6837f0315013e07a804e831702bc6bb8ec7046e39e205bc23919ed02be7628e45015e1a447608a93016e00846f685c917c2187430f848106c902be6bb80af1cf2062c11a8cf68317062c0108ded1362008c0fa8095213a0ff401d87ff053502be722818b039a35dc0108ded00460d5c05781f9106a1442057c0211bda062c1728e19015e39140e6898f06323b141ab87350e6e1f9c0ee8611038a163c2d641dd9c8a00846f680231d8a0d2c1368ec9049a00346df41cd804237b46bb829d052639e41728e1883173b146bb8e45004237b44d885c9234e414477881cd178e1fe428882650e8a36fc0c582a106963b220c5c01d22be0e740e99189072d02de0578e45004237b46bb818b1d922a4c150898f03ba469c0578ec51aee39140c58a93004237b476482a1131e0774828826106ae02dc2ab85530b9214441a087370fce07142f686b50c12144c47183271cf1077617982ed055907162e48611247209942d9801d1f120e741cb81d2816f0714288917903ea184413280b720a2163c16d41c5838a172404a91a70c0a48e40ee418b8da21b1454380af9d8a35dc0108ded06ae1a040c580af206e286c31a85870c22001442985110b1e16b43f6873d093607e20c5c61d215a161c88440af9d8a35dc72280211bda26c42e4802303ea02bc641909d0e9a174c1598511003a1d1483992270b0e3acc0e984d31d9102be0108ded03ea02bc76485870ada0f92057c0211bda09341228e45136217247628d770c8e1a8405791a7155e144469a87351e961fd417b40af8c8e1a847228d7705423b140108ded049a36fc2ca82450d020d5c42e80af1d86062c2888d3522be02dc39a873903a618447a587df23120bdc1fb91251d7d062e7228d77054200846f6824d1b7e09143408ec5136200148c485ed082a090c0c58d3522be1cd41ce81d31e96308417b418b804237b41268dbf048a0d5c7628d770062066c63a839d1842074a057c023015e213428840af9c8a35dc1508ec5004237b41268dbf0b2a09144d883571a6a457c05b8735073a074c3088f4b231217b417b841104863082010c45908a63b1c24e9037045239e410980af055e062c08484ab0dde0d1462a802117bd062e7628d7708a63b1c722849d1d921164350818b1a6a1ce43ef82a10d020d5c1148e7904263afc1fb8ec30e1e2f3a0c5c2291cf21b0428840af88b2114c763849d1d921a046bb82291cf2084c16a82a51c32008475f84a501fe36fc5808031041e31d2010c6a1021212ac377834518aa17b42b48fd70042268c86280f30316048405783f320421ab2255d0ad235a25c216ac459093a40dc85686811c8a35dc1148e79042612ac70c8b8305aa0d140d389711d7d12ae22c84531d8e1274856810704ba0a242dc86ef18a912762298ec7045239e415585ea85ab09bc1498b8304ea0cec3ac875d05a911661148e791baa39146bb8ec915260a844c784591d8a36fc7648e4515261272252cec51c8a12766bb82a1045239e41528e1908cb0034158875a88b339147648a93041e31d47628d770542284c39b87e70a4a3acc39c87df00620d5c31e89150a9a179c75f85b11d820e7474f4229845235da229c22d1aed110e0118dd6885b1a84272405180a242ba213caff0d2204a21e7c4651eb10f3650d858707990d6e577925904d23152198c331005e16248f4868d073a06ec2a6863c8663160c2c491e90766398401781f90e761c5c54e8e5280d3110c017858303f21ce43ef858900d21a34544842680d3110c017858303f21cec38b806901fb16248f48339073a00bc7b78eea80d3110c017858303f21ce43ef87350f561ca40468c0f082e0fc42c491e9073a0ecc5ff8f171e123bac26a833106b60fdc313804b079e114c07e85bf0d1201a421644438b1243bc2144439a3560842214cc4718c610a42c491e907660e7464980350b060a840fc87390fbe10e4642868d20be11062a6864e887300d42698c8e8853303c20d8c38884f15e40dd854d0ca10ea61d48a8e88033b9c7128f051e2a371414a925483ab008c47b88bd13a6075451343ef8d4226641f3c15f131d0f962e487dd1fa90646904819087b3008c64143c78f52118c15643a79a9a0a546d24379a2321964319849c86a3013419543378a6e042431f416da07201340b6920b03be1bcc1308897120a074453486e904ba24ec2fd80cd10e641b442f84a30a7228e420084f111e212ac4818fe907cd05b6534903904c224ec12e816d24160c0c53388cd1ffe41042788c1f05ea26f44d08428865b3e340f243238d6e1af430c4305809a111a17cc04d11b507c60f581f11a950bde7628dbf168e31d2167c4cb09750b3679982c99086339a15cc5c912190a7e17a838e851b01540e0428b974a) (ReplayFast.packedGroup 6 0x95c427406f99263bbc6cc83a91e3d00961d980450302008c02684cb0286048c2958025047e01bc63486d704a603941bd843a80df01340a18023008a048c012852b104207cc129820d01ca154c2ae855f13720cbc5a4837307ae0a7a004c001041e00040108053000e3974788839d03e6011464583c30b4601bc2c48c1509763c3c6c8811110b6002478a89990d421d4c4a5850680130aac004406f804200040038f1300de0aac0038d91047e021611c8d1280df008400080071e223c4c2b98c8b1cba0e7478a89991b2200c4150875320be1ce43ef844080a7014c02f83c2800f001c03782ab1d3501be0038681094619744cc4007800e01bc042839d041e47a401184a303e601142a985890142031c106913503c2056400e80ad16da04ca050c589004601147c18cdb16da0c14818408589460e741078fc3009a07cc022820304022a242ab84e107fa0db4050826104aa268c193811713e20f3c18091ab0d8a2cdc11e406f800e0e74212806e800f083c003808509460c0c0228023009a111c05b80e71f322e740868def04ca0ff40ea83671b0e3302086c04d0786285451189d31a82411a073c20f000e021405b84a31f8636d407383c31455039e2a98045009a111c011805f07320d9c6c380e7226a40c43868b6d02b1039e1058cc0816f028408b8045009a111c6ea91e9065e02dc0868fd304fa039c7f584892269043602691e909463f0c7f28f99078601142238f4123d207cc89a820b0d620c9a05bc32f23d2045c25181f3008a02dc59b870b07120e2c7e58679044e08340ce86cf043a0f842ea40b7865e47a408b804501ce168c05b40e789460f0a05bc1f300be3fac32288708143011402684471baa0f9a042c4a3008a01bc155804d1b6a211c92c406f89461a82003c4a303e60114003800900b30c141f7400983221972003c2a505560a3c60a85d7041e0c0c02c80071b2a39847148f17191e18a423a84f4800f0a94155828f182a175c10783030aea001c6ad8b131a96364c623847521d606cc2d3806f101220142c887610fce002416c40078aea0a941478c15041e021400385b103761fa462e8c8d0fbe18a423a8aa0810b318c72f8a1308ea141a003c28f041e001c30885b3185a02143f64007851e30b40038809010b1cf4509850b1a69001e2c9854d182a16242eb81f3008a2a8423a8007181e3ba40848c5522f2017c2ac802a80b3324c78f8d991cca00c40dd8a130af223042c8873b0e6e1c5c3f3806f001343e42d9400788d6016460a8f0a800300840c584a3010a00046e48dcd1a5e15d434580091b761a84150898f04220a946dc8629000e372c60a8dc708ea141c0d981f9172a00d41da8ff71975001e0008d2f042208e40034009800237241d88c51074a370402a839d010a37343458d2f094601146dd86a10542263c1528009021247a41e7810d0aa6156c0b1814114bd002615083b118a21a2c6e1846b016e00d4003c18719750006042800700020284108800901ce2adc07c400989462664152828f189201140e680090c46189c3148e2b1c4604247eb819b073a0e941b88e1b0aa6156c02a8c2102c62774218419b851e457c11682390336374c669824501ea0c72004c4a3133213e42ca81ed100620244028f4b0e7a1f9c55285ad001200d43438731048a085c2db85db1bf62a0c68c41cd9ab611946a540a1800e0be40ee868b03ea363c23586270142195c3f487df0c9902860ee81f50002365c00380850b2a07b425183a507623614623805505f2363c0228187195e0fbc0e681f71b2600441198d8d014234ea0fac00703ba1a2c000808509461a844c782110542061c0fa41dd808a021400080e701f2063c047c0230e0500060038085094630543508999042246e400082f9131e01cc24b808f1e363bfc5ea8f0c811f023c1508d8f1b262f546c6408f9cb6397c5ea8e588003305414782a500023c6c71384651cbd0006152828f0b1216540478e2d1a96382c0ee8f4b157e0e7482f8c2d000107763f28a891d45023e1478589011e366473285790562077439a81f9006a30b468d41dd9e9616648978eee811f165423a8629151206ca003c0850946365478f858303ba30547308999011e3c5c15082a508ea38a487582b1100620243ab873d000e45020eecccd1af602540c78be3042107361528045052d0416011892a811f3c7c73086a113321bf2042c4250556162c04782f9010a356c1ce8d2f1a96363c158847f039a3612057c5731b2d021615582f9084a0e742c5808f020a02bc1088b65045215e434892190fca1c147a5823f0002457c14981dc8003000401a8ddf010908a61148eea83bb388c15b8e1a815f10940e682ab05f210941ce858b011e128c0578c15223e07d20e6c3b5042104166dd858b008a023c6dc8dc905560be425186910526263c7e690390046013400d8123104204140e683730506146a0e6cdc31b8e13ac2338246831700840c581cd03ba1b042128abf01cd08fe3938f7084533c241d08e2883bb491c0e6cf111b8a39746c88f150b16109415582f9011e3c1471282930562495413a8ee70eb20ed47a98b431915071602281808317008402283050316061c108418b8042071417c818b1c52382c6a58cd31c461a3401a86270c79062e17c81cd1ab633740c58abf03b9073617c81cd1b2a372468b8f090562)) (q (ReplayFast.packedGroup 6 0x84202dc06b0032158430e84bb00b6187c0558c95078a09a45ad8adb237247b40db83d3206a0c1c28e817b1d2d02ae0358019156209ac06080c30976016c27180d91f9a2b6c2c381210155036603580190186138c55884bb00b609ac00d80d90aaa161c3ee81130243147c19b82691045044e00c826b018212ec055c8371482147c05540d980d6006406184e30c3e158413580c10c3a12ec1ce805b0c222d6c2f785c701a647b40db81af037a083c1e98347060e021c52a922302f6135c6de85091cfe488475440c380d60e0c69184bb0032016c1358ab115520134060851f026a2ac41358c0f04d202ac4118307018618fc30982fa815714140558cea8187208c1838d070c7d01ae02d826b0036187430f80c3173e036408985e30fba084402a8bbd00d60f6c4da8aad09d1044e06185610b3503662a9859a8187016c061821104ca09ac09d8141009a0ae44cf8ca68187099430f861d00b609a4107812b235644d40d4882f0bca16242c38f890cfa049406180dd082647b2061cce30cfa09ac00d8113239623a48618121085a0b2202dc0c30112030c10780c322fa0364061805504d6006c0b189ef00b603f62cb8abc80b7187c061816301b203f409c8d23244a09a413580c106560a3c54391ef0a3e18fc055805a82c7036407e826b003617942f1867881b3187c061805503822ef4891806b01b215841eb8fc105de10c2061c26502c608445cf80c30351058e1e28019181d03f610880fd0aa60dc430f80fd0c0215841c8826b0036203426c8ab309be10820a4c35f0a6503f624a826b003608449128c210c3e09a409284830a8215bc5e688890861030e24a826b0036017c8d5826911122af45e482652269016e061835f12f9014e55482ac80330064132861f0c3a178c2f2826b0036022410883bf1d12168c565401984d6006c2f185e5003241cc852401980a60ee4846801880a7178c135801b09761f74044801980a609a400c4053882e46e4804805304d20134193830701f90066026841705ea002400c83171d2d006600482f50032099402983690836105c135801b04220ab402d838e80130d640044053a3720da42f2826b0036106c2f18053042104ae2d1861d0c3e099432040eb83ae414c0d791ec818f087c10840538c3e187402983c30b4609942b7820d080a3d045e18c6c81030ecc06340799bde3faa02ec8df1149011609984cf008a01743508ff10112008c00d8f971dca0f0c1ed8b4a80bb0604081804502660134267802300361a846c0858b1fe211146a182ab241601e4075805d086204ac040830680bb008c00d81491dca017455c8bfd043a09b203cc133099e1a8402680450302111415586550b163f340b68fe702c63cb42ae8fe50bd2426c17a8079018e0f0a03cc0450046006c09d8079025629346d441818266133c0448db482db04cc022804d0e3e06320b1c133099e1a846c0858b008a0fd460a8373011206fc6da87450112133c011801b04223fac6f7824d025e1b6c0c1413386b201ba091c0ad09a2397207fc02108da11e478690f5116103be5108d9081cb2c3c1d78d7a813700cc1b1408b897e1d3a02dc13d028618b402d9026805f022402280e7182a00bc2c491b90cb6022c1e189990d42084427480530b4629ac42d90b300e5022e616802f0046022c117813d0286099415c8ca6811730b42c4832f01362422017c589073a3fc41fa8c1d01ca0ee41d980190bd61a0434b86990b7619541e38a1d01de1694308858f1aaa07c46538b550116347c1a78287024632bc6ca8d851a9600bc2d9804b01fe1c02091c2350376345a073c1230266039c0724133824604cc07386a08267048c4a28c151d2e01347e38d9a824701342bd8b7b02230254086c02320b101a60348b7a81cf3a641d98e870b260ee4635839d01ce03f61dc8c6b185a339c0178e3907663a1c74c839d1ad2134c00c8e9c81cf3a6402286811ad206ec14781811aa900662c4865900321fea072c589183a039431a8633024a3152072c65b15520f9465340c7876a084402985a31fd610fc10640b984ce05b2042c0ff04ed01be0108001008a465c5bd800700d301344fb4007957e001c02bc2110af6013c5bd40258af630945bd4007841e109427482ad020e266435080451eb215c42a982a306da00946358d691c723a5474e8e9904e200c42698a151d0e230423a8007233e05240f08ad8804b10944cc86a109d20ab4083804506da3d642aa8553004a0f1c8598057084a0ab4083865b008a017c1cb89f107ae1b440ce90d5247e3e64471405789d20ab41e38b610e12093460c402586da3d642a99197000e0094039841916f5009605c8a14800f017c6c1839707b6089a000c021000200240038025008a465c7ac8f131b22155404281a51a49009636091e90aa601148cb91830046013409e8447004a015c129882f041a3d0416386d7040e102c21d82571981009602291e90aaa465c41f8abb19810026010804500120ee41d98f69004a10a4616804d088e057c03780691ab636146ca8caf0d1a0892034d1b9185a30542c1803103f21cec38b80c71cc2345c78b8efb00d203f416540c78b0600c40fc87370fce0cc441d8b3f1a0502866bd859311d63bb2012c009009a27dc010800100120ecc0128117027a050c0118045014202de3418cc0814307cc21e8cc1049a) (ReplayFast.packedGroup 6 0x1f401783590a22337468b804b19822dec2e98a1901aa083c7c78cbb0b2a008c56f826d1a2604fc1a287f50a9e096c035404b8092337468b802f06b214445f085c30bda083c1f8836b197631f4689404980920f3403e8049005e0d64025802304da33045bd82111d12067c0a88f62810b174c7c9404b809601f402480850b0e08442d1882f0ace18e41488853194d021603e802f06b2313468c8cc10ba6108c1f540499a26345c076802f1872344c1d68359078a345c025807d010a011c0248cbb03e646ac89a8b9f04ba03f47cc81d4810b00bc1d68caf0b0a0d64288806d0f4e1c6438987850fda1cdc04d85b303f211a42ef828f1a222b5c68c404b805e30e4657858506b214440258d0280fb00bc03e8d03195e16141ac8511010a30e4025cd17162a012a03ec07d1a2600bc657858506b2144466e80851872027c23b847308d2346c68a8d11162210fc68b83c50daa46ac65d409f99ba00bc6898caf18720eb440c82bb168a0a4c65d8d1b19a6080470b408599ba01f46898d17007a02141078cba810b00bc657869107560d64288915f053a0a4c673830519a501f603e8681048a00bc657858506b214440428d031a2e43ec3f187e518723d2c10781fd1975021603e814519ba00bc1ac8c4d04220ff402f85a304020c3421f8cc1195e00bc1ac85c70bd2155c2c38d1b168a11e443b84a11a2901f603e8cdd028a0984657802f06b2313410883fd040233140b58085051e0a846608ca71a3601341ad4085805e0d646268d1719ba30e465785850a2207e433187350eae021468d883b10ee0484084848d1a2a11844434085945e385c6888cd3010a0b746ea8ce680fb0914017835904c2044c0e98cdd01a201f404f404b805e0d640e98d171a0632bc2c28511187202ac3f18f6f00960ea438c87a7051e1e141f885df197a346432581571a35044e017835920c900360178d1b0b0200e41508d35151a1cd439c8d030fbe0edc0898e9f091a32ec006846319a5048615084790c91044e68d802f06b2344443b8484805f000467b806f005e2dea076c69119b903a600285ec81a7034400c871481a305ac1008211048a0c24068409f9c76003c189816b1d5a07840078821013e08047f080230032034c07489d505a6282c16988bd144e0f2c87140e981c6351404e870c81a7003c0118019216e25aa03ec309003205ac298838d00fa080475680d300463f84137804d062607540768d450426044c8b082d301d1044e457913b13a2239c4208fff0ed23e6c2788503135a273480589c481db25ac16988af13a221040a389c681a705ac1008c270dae03441fe8df081a305ac100812d04f204c461386d700fe06c44418a790b9a2abc218407d924624cc03e9161096624ea03ec04d12460c5446b401981a601f400c826501da034449140ed925e24ca00cc07d00320994498407d80fa00641c680cd04d6034c0768c3d009a23dc47988f5095a0346068916081db0e344e989cb139e12b40e8853b0fa604dc076804d10810346026882480fb09ac45f401982d604b4002826b001e46f41328113003222bc45e8895116e1b9c16981cb062a03442fe88a300fa1db47d08285049622b40fd82788033003c00c80a711f100660078005237a006406680ed0e3a3e8409081fb1c790486066824b17021ae44e38c3d11dd044e44d89231266235c49682810dce0c5443140d382d604e4104867d0226034c4ea4113800a46f47d840d3809a209403390471449027e5cf83990b3e407a029c587000a0d2c8c48a3a803307240e788e6800b014c135801b022600642c381210fba178c8f28121000a044c135801b0032161c1f2805301a61a043ee85e30b8e027c1b7851100422e4c3368611024a36546c28ba9100104960108bd30b661fb439e8b05051e2bba090c45b0033044c350899901a6014c00c83bb1455006608986a11332034c60780191455044e0a2809e81d70a3c19582a281a7027c02980d30e86074a069c053086616241ce8371013f034c04f40d990ea3bd41d7923c81a7014c1ce8af900dd030e0cc8c7f074a323a04fc09f0186006409940c3981e027e010821100a6184430f861d01860fc404f828f0bd6031e147815f0546041c237409f92a6311c6ca8033013d030e13580c3009a0302061c053077e00841358611085e02ac02688428157340c61c8d170dba275a04fc9531002361202dc02119ca355a029c09f0032016c0298561076e0ecc108805f2289027e02991ab0422051402d405380b60514029406b876e0acc248828c80a7084402d8053173e1244132861f04d204ac0928f89226a17942c485a30926180c1358523139201ac8f681b7009a065c166406b8b462e7c248860323a6027c41f40538c3e0844134801904d609947c4913500a61b3c02680c1211a2f2409a851f17f1014e1088265226a180c7c4826900322ac484282b3030a0af40358587015605c4145805305320c2c17e40ab84d6006c8f681b701ba0c040618b8314e20c2c05540c3855a046419340ab97060bf2035c21104ca44d430182b3057a3e2400c85ef0b8e47b40db8301210a061413489b500d64234026851e80d7016c00c85ef0b8e47b40db838301a62ac41c29085076609ac00d83e301d625e4063804d155a0fec195830702f629c430d405b809a030c03580190ac2016c7f5839b00aa)))) (q (q (q (ReplayFast.packedGroup 6 0x1462a4055800e084201ecfeb078500a60148055007901660028fd5231206d415f8249068a287202ac0891f0500f60148005151602247e1901f025a01342438c9501c219dc1958853049100a600380050422002e7c18a8a800f013401e8007001600140a2918918aa0cac194802908920162014c0050d423f3490285870696059427080290331002e002814500161a043fd89988017001c155828f000a4624003814501d20fc4350813b054a01bc1ac827b041e0b0c005826100aa06b40b58c7280ab04ec85b80e31a8a015400c400b830e002c037803706b20a3c002871506760c6418f817b01de23041af4007809a00148c481bd0132051401f80e9000e108439286a109d200344cc8157028e01540e94099807e051407480050822070421f80990e2907060a280e9082e1a840d6800d1332051a0dec00518aa46240a285870bd2482408b80990e2a083c1e48198837703a420888a88373001454540ff9eee41d46328c1b054203fc15a41b390da34b44ca41b1887e1c520d7cc21087106a600283cc834b206c0d090b0833700142f4910915a1006e305801a808f36542e08d5a8037006c30340238046011a02ec02300b9014e00d80528033006c00c4115803604520ccc01b0361065e00d821a832b006c25e41918046209a0c5c0231171056601181588313008c2904185803613ea0c1c023097100fe011803e8303008c553417b80460b9a0b7c01b02dd05c600d83528233006c08c416d80361b2a0b1c0231099055e00d8aac82a3008c366414b8036129a0a3c0230795018600d8060827f006c42c413980360a0a09ac02304ad04c600d89f08257006c4ee4125804630da090c023133d044e00d86b08217006c4c9410980462fba07ec023153503e6011882a81eb006c44440ed80360d52073c01b20e50396011919481af006c77240bb804602ea061c023114d030601188a28057006c01540b5803615ba057c023113902ae01188be8143008c45d409f8046225a04dc0231199022e0118892810b008c46a407d8046234a036c02311a1006e011801a80d70044514405180a22892034c3ab0041015e1478953188d01463b58a16809f03d4028404b80462262024c02303d1011e00d813b003100e66a88cd5047238ca017c2e50215006601e839e80230044002802f0022001400c8d7a805f3c746ca82371d310066008800504d620d46664011800a00bc6608039005e004400c800504d615ec1168049186e011c6fb82ab220d011e1358005005e011c02480c10af613c420f8097153501260c7857a808f00bc0234039805e00e4023c0050af600ee1ac8000807300ec0178011003200141358611004200e42bd822d01f2011c0ca83f1152e376a023cdf707fe178201dc39d005e04cc01d826b007f01340dc403b802200641168c56805f00bc13581e8805f004400c823900190096061914c802300940008011005e311c0068019000a012c308835908060ebc3e5857d04661dec3be8d2f1a761ca43f38a990b5e1a0c6ad8d850a96163c6c6806d00be02340244025802200145bd4011800a0044027857b002209ac2e740118022356c002826b0c22311c01d8a9b0002361c04b8359004a00cc400841f0422361444883c500d900ee002826b03d215ea01ac2a717cd00461ce8011188e0ebc0374011802205140774011873a00d41078d2f0b2a07b400292250c421bd48eb8cc904d608146c68d5b00aa00ec00c800520fe006c6c9885907f200fc0088d9103120882008d0f113f636640088d8e806b0e7458b806e804b0d6400c800504d6052c63c8380803300146cb8005004a00640008068803300147898025004215e45b68611006a32441d882691cc62e4c8da80190fda1cf4509829d0002039a01ac005004a083c0008056804b15e40028b6d04d618441ac8039006a011c0358b931e260eac34885b300821fac134878300320d841e283f1030e0092035c765000a365c10f8034808f00147314035808e0d640178265000a003483f821100d608e47908e63006a017c134806d078a28bc04580051e160d641328cc116f6174c06a82ab08463bf42778b6301ae064c1924035800a003411c8f1d006a099430880a1198202143fb406d800a09a48d591d9003101ae002839d18ca074c8d5882f1e7e0aa42764047800a00bc00680e5006a001430882391e3a204c731402f805e0e74023806e809715e40574047805e00146bd83ab008e05146c84047800a003411c81451e2500be0178265000a33045bd85d31f260002017c0050c2200345bd8d7b041e00bc2ca8849000100be05a8d2e801b00340028b7b0017002c61c802f1a2e011c1d581451a25011e00680051a2e002c61c8cc1041e32ec2ca8d190c2200bc657858503d60d641a48b8f17da0fc47c9880f0bba1f947788a070e620b94688862f19a5002e0068611005e32bc2c283590a22018c0058cbb1a2e31343c3400b80160034002802f06b233043418d171f1e1b4a005c063001a0014308802f195e16141ac85110ef61e143be87290e321f9c6608d17189a1e1c2d985af00da32ec34082690a96163c00580470d0633746858f8f003201261e8842b2289003666e802f195e16141ac85110092346c15081f90e6e1f9c39c875f00fa345c41d86a521f60b5c6898d03055e3a1466e8caf1a2e20ec00640498092) (ReplayFast.packedGroup 6 0x46ac00480050a8a00142f49109000e0024074919104c248cc37d8a1d092a172c02691e1008d00c635080090ce2001c02c86550d461bcc108805f2356168c0dc820d004f03b421f400980120162012c319068a0d0c531401f933200943508a2a8013001462a8031007a06a400f8005099e0fa418f89f7023e007c018803d0352001426783e9063e051408b8009004e03a417883bf16960e1c64b8130807b00f4350802708be03a402b8417133201cc5354057804e047428d863f008f1a8417a81ff14d500f6018801f0b0e1964902803d041e21a201ec21104c235ca018c02708be007c07480070062161c32c86f32122146c0d481151f9a48142e3821104c20cf400a8109233100c6003801f051e009c07483f1000a00f426886810de6424405c89a103be146c17a8a63008a0364030896f006225ca01ecabf008e02b4147802701d20fc4026851b05ea00f2023c01f004e001484880b90a36172a00fc005003e1c5201ec63f00b9007e01e8007003e1a041fe8007051e03a41f8837d157e00840e989531b0a36549278c46807b007c023820f00ae133c01e406180c2254c6d389730c9236aa030cd7d1db6418475b4057800a011c0a8825318aa009c1ce828f01d20fc40b7843f0b120f6c208811905ea1f6a023c01f031a001462a801f065a46242c38a1b17c215b47ea83c91f0a35140db80df000a161c7ea80e9000a462488d841b0232014c653401f803e001437d828f01d20fc40038055173e31548c48a8b0cfe28742c481d302d603da00fc01f000a462462a86fb10d23a9454585890235007e07480e30c1a1d141ed801f02ad00ce50a818b0365009e01380e90066015c023805900ea01841eb83df1d4a084472a82ac80c300148c48c5521361b14368903707d225c4044806080eb009c002918918aa01d202bc033004e03a4002805700f60edc5a5900d0e2a020c0748027008e0f5c4fb842081070c7c02c407b804e00cc02383bf011200ca02bc047077a011c5da8029000a462402b86d122f21acc64a8b3101ca0cfc0a5831f01ba2f8a02bc047000a462402b8c951662020c03d83d7027d015e0029189221217a42e383dd08424284084839a808f001462a8cd10b1245e484d4033804e001462a80330b8a171c84d4033806e001400385e917c216241088b9f051e001c07483f10042074c02b8953006636146ca8047047501d650d80ed0f52139a02ec57f1b3d009e03a80e9000a31547e88411004e01740438089000d021e7e18fcd09dd017601380e900b2047c289800518aa01747e89189083a105c20887fb010e001c0918e7319c613bc64d8a2b01a61b3c41b819704c227f2043c061010e04ec0a080a3223501867e18c950215009e0748059023e144c0028c5500ba3f4420e8417035205140a1806109a20fa419383bf01160e1c806812b02ae0584013408b81d2105c5b54061827a051407481a900b2047c00291890a26107420b8411099e42b48c29037164213bc030800d0042059c5aa818b1c0208ac6ac4075822e016202ec6b302d23f440dd84ea80b300dc01484cf005200dc002844907d2017402c85ed02aa315487a83b3076e08fc026842107ae10dc17a883f141e05cc29f405d80b2001401b85ed02aa315401490f5076610740c9841105e21abc194405192da2634061850d12bd00de0148003800a01d40148003099a001c108805901d2001400190ad231200dc071923300a216240cd4051800a000c014805901d2462401b824d01c6001c85683f118aa1d1419f8021082a03fc028838e806f001c85680050e2a26440d3897a800701340018029006e01740af81c5028a319202ec02902be07140a281b5054241d201bc00301d20014014918900b2263c0b180371f72433c0f38417083a10440e9800d087e124c02e85630b5637e41158046806f00144c6800514f600a425185d70b5618543fe87d5131643246ce808a800725b4026800304c203aa001c003000a28a430780290946175c38a90cf126a17ec30b87fd0faa28946ce88f880070014514860f01d20fc402c842b082e10742088021001a051c86b80370bae39946068f1f1dfe16a4342808d06c21dec39483d10b7a000a03ac58706ba197202cc05901de155c64f8029028a03bc03a8107000a084454582bd04020d1420680bc80b3001403a80ef18aa03041a2834302fe17a42e380e9221229dc64f80a500b2071c1308188818303bc03a800501d217a42e3832b014b07140c78ac280eb0594014800500ea133c1f44075800a31540778c9f00ea16240b282a30726074c0968fb90a5a462c17e4075800a31540b280ef005244242f491791faa043c05280751fee329a052c00507d234143398c2907b101d60028c5501de45e47ea810f02ca0a8c1c981d30182258c0968a29194e033c7dc852d0c1e029403a902912ad059638d80ef82ca05ec0c38199131e003c07790cf02c70c5c195894481df0594014800f098603bc55f817b02c62084006839503a606420dac1451eed06660b284cd0051061e0b28029099a0014224417b82ca057c81c865c82cb17ac0b280ef00a9059607791ab02be2afc0e9812d8052128c00285d7145203044b48c3f12c503be01484cf01d20fc42f5839d005200141f4815f131e011c4a9800081c339742ce83a6805317ac1f780050052041c62a82888133)) (q (ReplayFast.packedGroup 6 0x4e009815d03b21b1402482fe80270434088809305fe1b148f940118026003c009801112be3ebc26588e112da031406181c9002600444af9039131e098448c80a703c63d3c82a4011802600c406280150d0200440618013130a00a42658cc712ee009c1884015818a030c00a887d0ee21ee423e8011002625fc26584a9164637ac013c375037d005634080110052004a008c0130062004434080c3018a0cec009801d12ee20e41bb815b002a2612008c33b0026003c18b8013018a030c00e800f11c207842d58681039e0cec2478bd7123217cc071897f096a00440ad870d040242e404e8fe0802b0784261870b173a24e44dd801501ea01fc0b6870c8027031406180130086449a009c013009a030c01387a28027030c009804312e9004e4c580c30dd207447f98fbb1f6e02a439087d10f9a1f3c3ec906d0d7e1af42fc85f70bea42c43b187c10e961e7c0d081a30192032c032840708120d341d7857700c2016c26d83d519621e743cd80530e5e09cc34a80130c61016e1a6805b07aa32c4394879b0ef61cbc227836280c307ac0f7824080b711443bd8363089a112c7b340138aee0d3402d873d00a6284c12081ef05ba004c03083d50f321f7c039810080c3136c228880300e5016e3ce880907aa01cc26d40538e8e1cf410c8a130481010e026802791c2262c05380431312053c27b895f153e009a021c0531316029c37483d70086255480484f10349010e4c5830f00863ffa029c98b014e1ba44bb80cf2162010e280897e806340e44c7402986762c8c0ad402784c22462012c42f170a1544576823b195100860038411219d000e0388003000e00848c680e8804300a42c3802708860094010402980060022013c043000700940018c2d0b1200860338ca68007001c0128fb900060a3c01080e903a60fc46398d3f01a614544124021806e01740108025000e3ee42c3806700ea0264030802701150086012828f0042001c7dc82ad1af201bc0a2835900b608445cf84c101a5008600380251f7200842c491b900ce01d402e8061087e022a010c05d006e06bc14780e907e2017404c8007004a3ee403a8021087e10dc21a833f01da0ab4321814520ea00c415a4025800e00a402c90cf182a03a480c850f00a600dc03584c3004901ae0e9805080a700a400384cb00b100a600382cf006e0a3c07483f1005201ac03a8007157e008402989531ab640e40694053800e021c0e940298012117400380e9231a00a43508f310356014a035c9b110a201ac218807a80d701d44d883fd10a21fd2021d1af000d00ce03a8095016602c4193832b02260ba413f81e5014500260048032802300444c7401d805a289481c8042802b005400e807701ad010e02889d5008628ac16980d312d9010e0168a25008640e4515404380a22754055806b10fa1dd439687710f721bac0168a25001e23e40e480ef00c6285c5ce8825143e029c07d86670952010c34940ef80a22754055806b0dd600b4512800f01e223e2028c02d144a003c47c80ab00d6098449a80510d8641044db4051815600b45128fb9001e23e405386f903c200dc4b6805121ae197411f8179005e054a028c02d20722892016c051009a00b2028c0ab03a201ac7d987d3026e1f3c395804d02ee23e2008c01100a10116008804481d700440ac40e58022151a058c0110161037e008818081bb004454540d980220542068c01104b101f6008807c818b00444c640c1802226fa05ec011122102e60088940816b004453f40a59b460212051c5d50169028617581c6813f0e8c1d885b4813704d433282c1067902362638ea4801700dc00580d319dd001655f8033000e00140e98715010f130c1be4033826603a40038087006610448d7408ba356122c12f403380b200dc074809900ba001c0028421231a143c01981b1035900ce35080d300663f5c430408781d2001c20e91ae8107001c074841d035246ba03dc00500b20ff438a40578042000602b8d5b000208dc71c405798c6015c731407580221c52039c5810ca501c6167800680cf00147ea4061800a442202ec005231101667d7800680af1624003874309760dc2021c17d008501560b8851e808f00140ca403d861e0a1200fc4b707d90066306860b0359002e81c8006801312ec003c0070016131c0044007957e002c0d480070946013400480e9000a175c00c8b2106ea12340188a691a72007c482809f10e6031449d8901201a146c17a8c1a803f001c00581a900320024590848d0062007c04d40318042319448584710669007e005804d014e27dc0064019809a019c0028a290016128c07485d70032104420e800d003e3e542fd85f9126a10fc506401f91ea029c0504019809a019c02c828f01d20fc43ed400b801204bc02c800901d20014005801f0716055c00c8031083633441da8bfc806301640058009003e0e2c0ab800518aa3f7c02680310242077c0a08715192a2ed41e440318016002400f838b00b203a40188421030a0f12018c00b0012007c1c5801900b2055c074841101122ff200cc0050b923fb47ea80191929007e00580890786002e004800b00e2127c36386d7150e001c00f400b801200c4005858706f1002e0188007009a016414780e907e201548d5803d0b12338c0059135033a4644130900d01a248cc0a4400b800a001c005403d800e) (ReplayFast.packedGroup 5 0x1a46bd4017802a01d41278005000e084400682ab02761a84079814301420c9a00ac015002e00860018cc0802f008400a800d0686001c379801d000a008c1558011005e005c7e686a304220094338828c804b000c68088550ad60a4c11c80391c620e94710401785561a5c24c81c3002e14aa011c021000e1bcc00e80030d3a42b40d3858d0cda19bc7ed918503a500860068343008a001a006c00d007e0022003c00504220134010800700ea0074001800500fe008c10a804f0306351436b86c91652428c00c8105208a00a2011c0031982001c03b8075049e008a010c03f001b000c5bd400784c202140268007016a250c53e86e903a241b46cd8538800f003c05a80a5000e002e009800c8013001410840079286244c4e190410109001600180050042093400380751f720024417800a8013001412680750df2079c7dc8a1901aa2c8c4c14007800a09340038fb900e9001e00382e5033e2f9a003c24d00ea0c640cf40058056001c012824d00ea44d40cf82e5000a1b5c81840058056001c012824d00ea067c1728079226a0c640088345143200143a284571fda422406340078012001c5bd402b800e00245bd800b004b001c010c0091981002e126854f1432035403a80eb01a20d1404d83328013005400483510015002600582ab0011002e00a800900ea0934041857a8013002c00a8075049a0024616857a8013002c00a8075049a083c06e804d13ee1a84004823116062d7c59383ad078a05aa005c18f00761b04004804101f203f43a88015000a16340194005800a001c3418052800b00c400583db000a005402080bb00ea036401581db041e464408140058062002c1ed8683000a0084012805f2116328c026815706550086002804900610016018800b07ae1a0c02180210132017420891b9008e037c06e800504c6285c7eb879102d60c82021c025173e083c5ce40258d062b9c651800b00620fc485b80752072433c1078dd508162bb40bc868d0049002e0188683008646ac0058053998215ec04b80fc8017105401091b903a6002a024c4111f8d010e0188683008646e42078cc0808702345da40318062025c02080be806303a405b4027a076270200ac04d0e4e3ce4020804d01f202ec04881df0e1a10c400a8553042209843e14015809a27dc020808f0176025c00a82ab012203e4218802703be1ec4386803100823d6404089868063098404881df0f621c3402c8faf042244d41e08029815a3492013c0590e9248c434f915d0baa039a00ac041009a02ec04b809113ee01647d7808f01f204240ef87b1068e0f1c362805502720bd4702401380260c6418d81251ee1))) (q (q (ReplayFast.packedGroup 4 0x1d400786c30022192c49d4017804224fc00c8942801f001400d800f003224fa007c005001e005c7dc8fe1054a0ca200bc00512423ebc2518003000e005c05780b9123e236449a80a7029a0c3c2d580230ece1ff44088615064619a417082e3056208b46974023839205d2010c681000a006e4348006803324ec00c804d11b1006605780b90966468c3e981370f9e1cac2808176802f1b8c05c4015800201d2004c0750002000e04480088003005c0068261000e1a0400e8003000a000400a8f2b15e216ac72e868d003200d400d8fe101c9006e003800315e2397434682ab0033000c2a18f21047206ca00ac001003a000c002821100c6005402b83ab19c1005600080050422007401180070d221a3c87e80148003005c006801d000a000407e80190a31000600d8009003a001c25784b7002e04141ac800d04c21a04002806301fa000406d80950a3228b436b86c92146407c29e825105a2269200dc017001a000c07e80951a49005e00b8007001a00fc00184270b69005e00e800d19c60074006801710ae000c0948003013d005e0068007106e000c2ff82370a8500560018b38801b05140044007800e005400684550036005c002821100060084692804d009d006e00a8075000a001c251801b0dc2097c00e82110d4243f411180238006) (ReplayFast.packedGroup 2 0x1400088730017013448740018002003a002c00504220224000800f019a005405381c920aa004c38e803d00160042009c0a70002003c0668007003e00b2008c0270181003e00b80752116003c003893b096a0072007c01700ea003c36180370022004c81c80191f7219740bc82e5001a038200cc007002e)) (q (ReplayFast.packedGroup 1 0x6004800d1f5e01340038001000a01b400e8127009500160018009000a00347d740058016001402680bc80170014003800f0012014425b800a801f) (ReplayFast.packedGroup 0 0xc000800500f9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26189 : (runProg 6 (evenMask 217) (s26189,get4 s26189 0) p26189).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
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
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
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
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h62 h74 h76 h82 h84 h86 h88 h92 h104 h106 h116 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26189 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3837,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z948 84),Z5756,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1942,(R (R (R Z6642 u40 40) u104 104) u116 116),Z1942,Z1942⟩,⟨(R u127 Z2837 127),Z7481,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4706 u62 62) u126 126),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1274,Z5954,Z1274,Z1274⟩,⟨Z2197,Z6851,Z2197,Z2197⟩,⟨Z3071,(R Z7694 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R Z429 u10 10),(R Z5165 u106 106),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1499,(R Z6210 u82 82),Z1499,Z1499⟩,⟨Z2361,Z7000,Z2361,Z2361⟩,⟨Z3319,Z7807,Z3319,Z3319⟩⟩,⟨⟨(R u74 Z702 74),Z5572,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1791,(R Z6476 u92 92),Z1791,Z1791⟩,⟨(R u49 Z2549 49),(R Z7255 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1071 u86 86),(R (R Z5782 u62 62) u126 126),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z1972 u104 104),(R Z6678 u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7603,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z239 65),Z4815,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1303,(R (R Z6002 u40 40) u104 104),Z1303,Z1303⟩,⟨Z2241,(R Z6882 u116 116),Z2241,Z2241⟩,⟨(R (R Z3121 u92 92) u116 116),Z7723,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u74 Z502 74),(R (R Z5453 u62 62) u126 126),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R Z1547 u86 86),(R (R Z6268 u40 40) u104 104),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7027,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3395,(R (R Z7832 u40 40) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z732 15),(R Z5636 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1821,Z6526,Z1821,Z1821⟩,⟨(R u113 Z2635 113),(R (R Z7284 u82 82) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4442 u106 106),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R u22 Z1099 22) u24 24),(R (R Z5816 u62 62) u126 126),(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨(R Z2028 u104 104),(R Z6753 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2956 113),(R Z7642 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4869 u106 106),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1387,Z6068,Z1387,Z1387⟩,⟨Z2274,Z6936,Z2274,Z2274⟩,⟨(R u63 Z3244 63),(R (R Z7749 u40 40) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),(R (R Z5507 u62 62) u126 126),(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨(R Z1631 u24 24),Z6336,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2503,(R Z7198 u82 82),Z2503,Z2503⟩,Z3500⟩,⟨⟨(R u79 Z753 79),(R (R Z5704 u62 62) u126 126),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1868 u116 116),Z6564,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u49 Z2719 49),(R (R Z7363 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3733⟩⟩,⟨⟨⟨Z139,(R Z4564 u106 106),Z139,Z139⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5845 u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2131 u106 106),(R Z6815 u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3016 u106 106) u126 126),(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5114 u62 62) u126 126),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1470,(R Z6182 u82 82),Z1470,Z1470⟩,⟨Z2328,(R (R Z6979 u92 92) u116 116),Z2328,Z2328⟩,⟨(R u127 Z3263 127),(R Z7766 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z656 79),Z5542,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1735,Z6436,Z1735,Z1735⟩,⟨(R u113 Z2532 113),(R (R (R Z7235 u82 82) u92 92) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3587⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5732 u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1907,Z6608,Z1907,Z1907⟩,⟨(R Z2774 u62 62),Z7434,(R Z2774 u62 62),(R Z2774 u62 62)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3849,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z952 84),(R (R Z5760 u62 62) u126 126),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1950 u40 40),(R (R Z6647 u40 40) u104 104),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z2849 127),(R Z7567 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z4720 u62 62) u126 126),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1285,Z5968,Z1285,Z1285⟩,⟨Z2212,(R (R Z6863 u40 40) u104 104),Z2212,Z2212⟩,⟨Z3084,Z7700,Z3084,Z3084⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R (R Z5177 u62 62) u106 106) u126 126),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1503,(R Z6220 u82 82),Z1503,Z1503⟩,⟨Z2370,Z7007,Z2370,Z2370⟩,⟨Z3325,(R (R (R Z7820 u40 40) u104 104) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u74 Z708 74),(R (R Z5580 u62 62) u126 126),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1799,(R Z6488 u92 92),Z1799,Z1799⟩,⟨(R u113 Z2573 113),(R (R Z7262 u82 82) u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4048 u62 62) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1081 22),(R (R Z5787 u62 62) u126 126),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z1976 u104 104),Z6698,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u49 Z2921 49),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u22 Z263 22),Z4827,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u74 Z1324 74),(R Z6018 u116 116),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2245,(R Z6906 u82 82),Z2245,Z2245⟩,⟨(R u63 Z3140 63),(R Z7727 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5463 u62 62) u126 126),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1551 u86 86) u126 126),Z6292,(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7032,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3451,Z7839,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z741 15),Z5650,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1828,Z6534,Z1828,Z1828⟩,⟨Z2658,(R Z7288 u82 82),Z2658,Z2658⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4466 u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1153 u24 24),(R Z5821 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2086,(R Z6759 u82 82),Z2086,Z2086⟩,⟨Z2968,(R Z7647 u92 92),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z302 15),(R Z4885 u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1392 u92 92),(R (R Z6075 u40 40) u104 104),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u76 Z2278 76),Z6942,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3250 127),(R (R Z7753 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R Z5514 u106 106),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6402 u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2511 49),(R Z7216 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3527⟩,⟨⟨(R u15 Z760 15),(R Z5710 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1873,(R (R Z6574 u40 40) u104 104),Z1873,Z1873⟩,⟨(R u113 Z2733 113),(R (R (R Z7380 u40 40) u104 104) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3746⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4588 u62 62) u126 126),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R (R Z5851 u62 62) u106 106) u126 126),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2138,Z6830,Z2138,Z2138⟩,⟨(R u63 Z3025 63),(R Z7674 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z364,Z5146,Z364,Z364⟩,⟨Z1480,(R Z6190 u82 82),Z1480,Z1480⟩,⟨Z2343,Z6987,Z2343,Z2343⟩,⟨(R u63 Z3272 63),(R (R Z7778 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z660 79),Z5547,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1751,(R Z6450 u92 92),Z1751,Z1751⟩,⟨(R u113 Z2536 113),(R (R (R Z7241 u40 40) u82 82) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3596⟩,⟨⟨Z811,Z5739,Z811,Z811⟩,⟨Z1919,Z6622,Z1919,Z1919⟩,⟨(R (R Z2801 u86 86) u126 126),Z7442,(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3863,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R Z5769 u106 106),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116)⟩,⟨Z1958,(R (R Z6651 u40 40) u104 104),Z1958,Z1958⟩,⟨Z2859,(R Z7577 u92 92),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4730 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1289,(R Z5982 u92 92),Z1289,Z1289⟩,⟨Z2223,(R (R Z6867 u40 40) u104 104),Z2223,Z2223⟩,⟨Z3091,Z7707,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5191 u62 62) u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u22 Z1511 22),(R Z6230 u82 82),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2378,(R (R Z7016 u40 40) u104 104),Z2378,Z2378⟩,⟨Z3341,(R (R (R Z7824 u40 40) u104 104) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u74 Z715 74),Z5598,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1811,Z6496,Z1811,Z1811⟩,⟨(R u49 Z2595 49),(R (R (R Z7273 u40 40) u82 82) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4366 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1085 22),(R Z5797 u106 106),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z2001 u40 40),(R Z6714 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2935,Z7625,Z2935,Z2935⟩⟩,⟨⟨Z277,Z4857,Z277,Z277⟩,⟨Z1343,Z6026,Z1343,Z1343⟩,⟨Z2253,(R Z6912 u82 82),Z2253,Z2253⟩,⟨(R u127 Z3165 127),(R Z7731 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z550 79),Z5469,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6310,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2454,(R Z7189 u82 82),Z2454,Z2454⟩,⟨Z3464,(R Z7847 u116 116),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5662 u62 62) u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1838,(R (R Z6542 u40 40) u104 104),Z1838,Z1838⟩,⟨(R Z2671 u20 20),(R Z7292 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4506,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1159 88),Z5833,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2102,(R (R Z6772 u40 40) u104 104),Z2102,Z2102⟩,⟨Z2989,(R Z7651 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4900 u62 62) u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1401,(R Z6092 u116 116),Z1401,Z1401⟩,⟨(R Z2289 u106 106),Z6960,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3254 127),Z7758,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z630 15),Z5521,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6410,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z7224 u82 82) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3538⟩,⟨⟨(R u15 Z767 15),Z5714,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1894,Z6580,Z1894,Z1894⟩,⟨(R u113 Z2744 113),Z7412,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R (R Z4646 u62 62) u126 126),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1236,Z5858,Z1236,Z1236⟩,⟨Z2144,Z6837,Z2144,Z2144⟩,⟨(R u127 Z3050 127),(R Z7684 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5150 u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1490,(R Z6196 u82 82),Z1490,Z1490⟩,⟨Z2348,Z6991,Z2348,Z2348⟩,⟨(R u127 Z3296 127),(R Z7788 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z686,Z5554,Z686,Z686⟩,⟨(R Z1762 u106 106),(R Z6458 u92 92),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2541,(R Z7246 u82 82),Z2541,Z2541⟩,Z3616⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5748,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1924,(R (R Z6631 u40 40) u104 104),Z1924,Z1924⟩,⟨(R (R Z2805 u86 86) u126 126),Z7459,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1049,Z5774,Z1049,Z1049⟩,⟨Z1968,Z6660,Z1968,Z1968⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7590 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4767 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1295,Z5994,Z1295,Z1295⟩,⟨Z2236,(R Z6875 u116 116),Z2236,Z2236⟩,⟨Z3109,(R (R (R Z7715 u40 40) u104 104) u116 116),Z3109,Z3109⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z5430 u62 62) u126 126),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1527,Z6256,Z1527,Z1527⟩,⟨(R Z2396 u106 106),(R (R Z7020 u40 40) u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3359,(R (R Z7828 u40 40) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5607 u62 62) u126 126),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1815,(R (R Z6508 u40 40) u104 104),Z1815,Z1815⟩,⟨(R u49 Z2610 49),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4420 u62 62) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1095 22),(R (R (R Z5801 u62 62) u106 106) u126 126),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2019,(R (R Z6724 u40 40) u104 104),Z2019,Z2019⟩,⟨(R u113 Z2947 113),(R (R (R Z7636 u40 40) u92 92) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z291,(R Z4861 u106 106),Z291,Z291⟩,⟨Z1356,Z6042,Z1356,Z1356⟩,⟨Z2263,Z6921,Z2263,Z2263⟩,⟨(R u63 Z3234 63),(R (R Z7741 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z5489 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6322 u40 40) u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2478 u40 40),(R Z7193 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3493⟩,⟨⟨(R u79 Z749 79),(R (R Z5679 u62 62) u126 126),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1859,Z6548,Z1859,Z1859⟩,⟨(R u49 Z2706 49),(R (R Z7325 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4546,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1168,(R Z5841 u106 106),Z1168,Z1168⟩,⟨Z2108,Z6791,Z2108,Z2108⟩,⟨(R (R Z3012 u106 106) u126 126),(R (R (R Z7660 u40 40) u92 92) u104 104),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z5101 u62 62) u126 126),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1420 u12 12) u20 20),Z6100,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2304,(R Z6971 u92 92),Z2304,Z2304⟩,⟨(R u127 Z3258 127),Z7762,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z5535 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1712,Z6420,Z1712,Z1712⟩,⟨(R u113 Z2528 113),(R (R Z7228 u82 82) u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3555⟩,⟨⟨(R u79 Z787 79),Z5723,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1900,Z6598,Z1900,Z1900⟩,⟨Z2756,(R Z7424 u92 92),Z2756,Z2756⟩,Z3764⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R (R Z4670 u62 62) u106 106) u126 126),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1262,(R (R Z5868 u62 62) u126 126),Z1262,Z1262⟩,⟨Z2153,Z6843,Z2153,Z2153⟩,⟨(R u127 Z3061 127),(R (R Z7690 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z5156 u62 62) u126 126),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1494,(R Z6204 u82 82),Z1494,Z1494⟩,⟨Z2353,Z6996,Z2353,Z2353⟩,⟨(R u127 Z3300 127),(R (R Z7799 u40 40) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z694 u10 10),(R Z5566 u106 106),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1786,(R (R (R Z6467 u40 40) u92 92) u104 104),Z1786,Z1786⟩,⟨(R u49 Z2545 49),(R Z7251 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3620⟩,⟨⟨(R Z888 u20 20),(R (R Z5752 u62 62) u126 126),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1932,(R (R Z6636 u40 40) u104 104),Z1932,Z1932⟩,⟨(R u63 Z2814 63),(R (R (R Z7471 u40 40) u104 104) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3842,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z949 84),Z5757,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1943,(R (R (R Z6643 u40 40) u104 104) u116 116),Z1943,Z1943⟩,⟨(R u127 Z2840 127),Z7482,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u84 Z183 84),Z4710,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1280,Z5956,Z1280,Z1280⟩,⟨Z2198,Z6852,Z2198,Z2198⟩,⟨Z3073,Z7695,Z3073,Z3073⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z5172 u106 106),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1500,(R Z6212 u82 82),Z1500,Z1500⟩,⟨Z2363,(R (R Z7002 u40 40) u104 104),Z2363,Z2363⟩,⟨Z3320,Z7813,Z3320,Z3320⟩⟩,⟨⟨(R u74 Z703 74),Z5573,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1796,(R Z6480 u92 92),Z1796,Z1796⟩,⟨(R u49 Z2550 49),(R Z7256 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3971 u62 62) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1072 u86 86),Z5784,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1973 u104 104),Z6686,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2912,(R (R Z7612 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨Z244,Z4816,Z244,Z244⟩,⟨Z1306,(R (R Z6003 u40 40) u104 104),Z1306,Z1306⟩,⟨Z2242,(R Z6902 u82 82),Z2242,Z2242⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z7724 u116 116),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R (R u74 Z510 74) u106 106),Z5454,(R (R u74 Z510 74) u106 106),(R (R u74 Z510 74) u106 106)⟩,⟨(R (R Z1548 u86 86) u126 126),Z6272,(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7028 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3397,Z7833,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5637 u62 62) u106 106) u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1822,Z6528,Z1822,Z1822⟩,⟨(R u113 Z2636 113),(R Z7285 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4446,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z5817 u106 106),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2029,(R Z6754 u82 82),Z2029,Z2029⟩,⟨(R u113 Z2958 113),(R Z7643 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z298 u86 86),Z4874,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R Z1388 u92 92),Z6070,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u76 Z2275 76),Z6937,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3247 63),(R (R Z7750 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u76 (R u74 Z604 74) 76),(R (R Z5508 u62 62) u126 126),(R u76 (R u74 Z604 74) 76),(R u76 (R u74 Z604 74) 76)⟩,⟨(R u88 Z1646 88),(R Z6338 u116 116),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R Z2504 u104 104),(R (R Z7199 u82 82) u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3505⟩,⟨⟨(R u79 Z754 79),(R (R Z5707 u62 62) u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6566,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2727 113),(R (R Z7377 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3735⟩⟩,⟨⟨⟨Z141,Z4568,Z141,Z141⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R (R Z5846 u62 62) u106 106) u126 126),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2133 u106 106),(R (R (R Z6822 u40 40) u92 92) u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3017 u106 106) u126 126),(R (R (R Z7671 u40 40) u92 92) u104 104),(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z346 79),Z5136,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1471,(R Z6184 u82 82),Z1471,Z1471⟩,⟨Z2338,(R Z6980 u92 92),Z2338,Z2338⟩,⟨(R u63 Z3269 63),(R Z7767 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z657 79),Z5543,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1736,Z6442,Z1736,Z1736⟩,⟨(R u113 Z2533 113),(R (R Z7236 u82 82) u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3589⟩,⟨⟨(R u79 Z792 79),(R Z5734 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1911,Z6612,Z1911,Z1911⟩,⟨Z2782,(R (R Z7437 u40 40) u104 104),Z2782,Z2782⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3854,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z953 84),Z5766,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1955,(R (R Z6648 u40 40) u104 104),Z1955,Z1955⟩,⟨(R u127 Z2850 127),(R (R (R Z7571 u40 40) u92 92) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z194,Z4722,Z194,Z194⟩,⟨Z1286,Z5970,Z1286,Z1286⟩,⟨Z2214,(R (R Z6864 u40 40) u104 104),Z2214,Z2214⟩,⟨Z3085,Z7701,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z446 65),Z5183,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u22 Z1505 22),(R (R Z6222 u82 82) u116 116),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R Z2372 u62 62),(R (R Z7009 u40 40) u104 104),(R Z2372 u62 62),(R Z2372 u62 62)⟩,⟨Z3326,(R (R Z7821 u40 40) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u74 Z709 74),(R (R Z5583 u62 62) u126 126),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1800,(R Z6490 u92 92),Z1800,Z1800⟩,⟨(R u113 Z2575 113),(R Z7263 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4138,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1082 22),(R (R Z5788 u62 62) u126 126),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1977,(R Z6702 u116 116),Z1977,Z1977⟩,⟨(R u49 Z2927 49),(R (R Z7616 u40 40) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u22 Z267 22),Z4836,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u74 Z1333 74),(R Z6019 u116 116),(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨Z2247,(R Z6907 u82 82),Z2247,Z2247⟩,⟨(R u127 Z3162 127),Z7728,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5464,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1552 u86 86) u126 126),Z6298,(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7034 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3452,Z7842,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5652 u62 62) u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1832,Z6536,Z1832,Z1832⟩,⟨Z2664,(R Z7289 u82 82),Z2664,Z2664⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4482,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1154 u24 24),Z5829,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2089,(R Z6760 u82 82),Z2089,Z2089⟩,⟨Z2981,(R Z7648 u92 92),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z305 15),(R Z4887 u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1393,(R (R Z6076 u40 40) u104 104),Z1393,Z1393⟩,⟨(R u76 Z2286 76),(R Z6943 u116 116),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u127 Z3251 127),Z7754,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z618,Z5517,Z618,Z618⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6404 u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2514 49),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3528⟩,⟨⟨(R u15 Z761 15),Z5711,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1874,(R (R Z6575 u40 40) u104 104),Z1874,Z1874⟩,⟨(R u113 Z2738 113),(R (R Z7381 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3756⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4618 u62 62) u126 126),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R (R Z5852 u62 62) u106 106) u126 126),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2139,(R (R Z6832 u40 40) u104 104),Z2139,Z2139⟩,⟨(R u63 Z3037 63),(R Z7677 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z5147 u62 62) u126 126),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1481,(R Z6191 u82 82),Z1481,Z1481⟩,⟨Z2344,Z6988,Z2344,Z2344⟩,⟨(R u63 Z3273 63),(R (R (R Z7779 u40 40) u104 104) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z669,Z5548,Z669,Z669⟩,⟨(R Z1759 u106 106),(R Z6452 u92 92),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2537 113),(R Z7243 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5741,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1920,Z6626,Z1920,Z1920⟩,⟨(R Z2802 u86 86),Z7443,(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R Z5770 u106 106),Z1023,Z1023⟩,⟨Z1959,(R (R Z6652 u40 40) u104 104),Z1959,Z1959⟩,⟨Z2860,(R (R Z7581 u40 40) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z225 65),Z4754,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1290,(R Z5984 u92 92),Z1290,Z1290⟩,⟨Z2224,(R (R Z6868 u40 40) u104 104),Z2224,Z2224⟩,⟨Z3094,Z7711,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5192 u62 62) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1512,(R Z6232 u82 82),Z1512,Z1512⟩,⟨Z2383,(R (R Z7017 u40 40) u104 104),Z2383,Z2383⟩,⟨Z3352,(R (R Z7825 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u74 Z716 74),(R Z5601 u106 106),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1812,Z6498,Z1812,Z1812⟩,⟨(R u49 Z2597 49),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4368 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1086 22),(R Z5798 u106 106),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2002 u40 40),Z6716,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2940 113),(R Z7630 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z282,(R (R Z4858 u62 62) u126 126),Z282,Z282⟩,⟨Z1344,(R Z6034 u82 82),Z1344,Z1344⟩,⟨Z2254,(R Z6913 u82 82),Z2254,Z2254⟩,⟨(R u127 Z3166 127),(R (R Z7734 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),Z5471,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6311,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2475 u40 40),(R (R Z7190 u82 82) u92 92),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3465,Z7848,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z746 79),(R Z5665 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1846,(R (R Z6543 u40 40) u104 104),Z1846,Z1846⟩,⟨(R Z2672 u20 20),Z7294,(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4510 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1161 88),(R (R Z5837 u62 62) u126 126),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2104,(R Z6781 u92 92),Z2104,Z2104⟩,⟨(R Z2990 u62 62),(R (R (R Z7653 u40 40) u92 92) u104 104),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4902 u62 62) u126 126),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1407,Z6094,Z1407,Z1407⟩,⟨Z2295,(R (R Z6964 u40 40) u104 104),Z2295,Z2295⟩,⟨(R u127 Z3255 127),Z7759,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z631 15),Z5522,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6411,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2525 113),(R Z7225 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3542⟩,⟨⟨(R u15 Z768 15),Z5715,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1896,Z6584,Z1896,Z1896⟩,⟨(R u113 Z2745 113),(R (R Z7416 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4652 u106 106),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1254,(R (R Z5859 u62 62) u126 126),Z1254,Z1254⟩,⟨Z2147,Z6839,Z2147,Z2147⟩,⟨(R u127 Z3051 127),(R (R Z7685 u92 92) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 Z382 88),Z5151,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1491,(R Z6198 u82 82),Z1491,Z1491⟩,⟨Z2349,Z6992,Z2349,Z2349⟩,⟨(R u127 Z3297 127),Z7790,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z691,Z5555,Z691,Z691⟩,⟨(R Z1763 u106 106),(R Z6460 u92 92),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2542 49),(R Z7247 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3617⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5749 u62 62) u126 126),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1929,(R (R Z6632 u40 40) u104 104),Z1929,Z1929⟩,⟨Z2806,(R (R Z7468 u40 40) u104 104),Z2806,Z2806⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1063,Z5775,Z1063,Z1063⟩,⟨Z1969,Z6666,Z1969,Z1969⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7598 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z233 65),Z4803,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1297,Z5996,Z1297,Z1297⟩,⟨Z2237,Z6877,Z2237,Z2237⟩,⟨(R Z3118 u116 116),(R (R Z7716 u40 40) u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u76 (R u74 Z496 74) 76),Z5432,(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,⟨Z1529,Z6264,Z1529,Z1529⟩,⟨(R (R Z2397 u106 106) u126 126),(R (R Z7021 u40 40) u104 104),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨Z3375,(R (R Z7829 u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z728 15),(R Z5610 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1817,Z6512,Z1817,Z1817⟩,⟨(R u113 Z2632 113),(R Z7279 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4422,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1096 22),(R (R Z5810 u62 62) u126 126),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2024 u104 104),Z6729,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2952 113),(R Z7638 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z294 u86 86),Z4864,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1361,(R Z6056 u92 92),Z1361,Z1361⟩,⟨(R Z2264 u12 12),(R (R Z6925 u40 40) u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u63 Z3235 63),Z7744,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R (R (R Z5493 u62 62) u106 106) u126 126),(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨Z1606,(R (R Z6323 u40 40) u104 104),Z1606,Z1606⟩,⟨(R Z2479 u40 40),(R (R (R Z7195 u40 40) u82 82) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3495⟩,⟨⟨(R u79 Z750 79),(R Z5691 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6552,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2707 49),(R (R (R Z7336 u40 40) u92 92) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4550 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1171,(R (R (R Z5842 u62 62) u106 106) u126 126),Z1171,Z1171⟩,⟨Z2109,Z6809,Z2109,Z2109⟩,⟨(R Z3013 u126 126),(R (R (R Z7667 u40 40) u92 92) u104 104),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u79 Z340 79),Z5105,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1447,(R Z6172 u82 82),Z1447,Z1447⟩,⟨Z2318,(R Z6972 u92 92),Z2318,Z2318⟩,⟨(R u127 Z3259 127),(R Z7763 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z646 79),Z5538,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1730,(R (R Z6422 u40 40) u104 104),Z1730,Z1730⟩,⟨(R u113 Z2529 113),(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3581⟩,⟨⟨(R u79 Z788 79),(R (R Z5724 u62 62) u126 126),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1901,Z6600,Z1901,Z1901⟩,⟨(R u22 Z2757 22),(R (R (R Z7427 u40 40) u92 92) u104 104),(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3765⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4680,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1264,(R (R Z5870 u62 62) u126 126),Z1264,Z1264⟩,⟨(R Z2159 u10 10),Z6844,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u127 Z3062 127),Z7691,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z406,(R Z5158 u106 106),Z406,Z406⟩,⟨Z1495,(R (R (R Z6206 u40 40) u82 82) u104 104),Z1495,Z1495⟩,⟨Z2355,Z6997,Z2355,Z2355⟩,⟨(R Z3316 u126 126),(R (R (R Z7800 u40 40) u104 104) u116 116),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨Z695,(R Z5567 u106 106),Z695,Z695⟩,⟨Z1787,(R (R (R Z6468 u40 40) u92 92) u104 104),Z1787,Z1787⟩,⟨(R u49 Z2546 49),(R Z7252 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3632⟩,⟨⟨Z917,Z5753,Z917,Z917⟩,⟨Z1933,(R (R Z6639 u40 40) u104 104),Z1933,Z1933⟩,⟨(R u63 Z2815 63),(R (R Z7472 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3843,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z950 84),Z5758,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1944,(R (R (R Z6644 u40 40) u104 104) u116 116),Z1944,Z1944⟩,⟨(R u127 Z2846 127),Z7484,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4716,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1282,(R Z5962 u82 82),Z1282,Z1282⟩,⟨Z2203,(R Z6853 u116 116),Z2203,Z2203⟩,⟨Z3080,Z7696,Z3080,Z3080⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z5174 u106 106),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1501,(R Z6214 u82 82),Z1501,Z1501⟩,⟨Z2366,Z7004,Z2366,Z2366⟩,⟨Z3322,(R (R Z7818 u40 40) u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u74 Z704 74),(R (R Z5576 u62 62) u126 126),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1797,(R (R Z6482 u92 92) u116 116),Z1797,Z1797⟩,⟨(R u49 Z2551 49),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4034,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1074 u86 86),(R (R Z5785 u62 62) u126 126),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z1974 u104 104),Z6688,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u49 Z2917 49),(R (R Z7613 u40 40) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z247,Z4823,Z247,Z247⟩,⟨(R u74 Z1320 74),(R (R Z6004 u40 40) u104 104),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2243,(R Z6904 u82 82),Z2243,Z2243⟩,⟨(R (R Z3123 u92 92) u116 116),Z7725,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z512,Z5460,Z512,Z512⟩,⟨(R Z1549 u126 126),Z6276,(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7029,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3399,Z7835,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z738 15),Z5639,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1826,Z6530,Z1826,Z1826⟩,⟨(R Z2645 u116 116),(R Z7286 u82 82),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3684⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4458,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1129,(R Z5818 u106 106),Z1129,Z1129⟩,⟨Z2083,(R Z6755 u82 82),Z2083,Z2083⟩,⟨Z2961,(R (R (R Z7645 u40 40) u92 92) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R Z299 u86 86),Z4878,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R Z1389 u92 92),Z6072,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2276,(R (R Z6939 u40 40) u104 104),Z2276,Z2276⟩,⟨(R u127 Z3248 127),(R (R (R Z7751 u40 40) u104 104) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 (R u74 Z606 74) 76),Z5509,(R u76 (R u74 Z606 74) 76),(R u76 (R u74 Z606 74) 76)⟩,⟨(R u88 Z1647 88),Z6342,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2505 u104 104),(R Z7201 u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3506⟩,⟨⟨(R u79 Z755 79),Z5708,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6568,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u113 Z2731 113),(R (R Z7378 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3742⟩⟩,⟨⟨⟨Z154,Z4576,Z154,Z154⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5848 u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2134 u106 106),(R Z6827 u92 92),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3018,(R (R (R Z7672 u40 40) u92 92) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z349,(R (R Z5137 u62 62) u126 126),Z349,Z349⟩,⟨Z1478,(R (R Z6186 u82 82) u92 92),Z1478,Z1478⟩,⟨Z2341,(R Z6981 u92 92),Z2341,Z2341⟩,⟨(R u63 Z3270 63),Z7768,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5544 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1737,Z6444,Z1737,Z1737⟩,⟨(R u113 Z2534 113),(R (R Z7237 u82 82) u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3591⟩,⟨⟨(R u79 Z793 79),(R Z5736 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1913,Z6616,Z1913,Z1913⟩,⟨Z2791,Z7439,Z2791,Z2791⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3860,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z969,(R (R Z5767 u62 62) u126 126),Z969,Z969⟩,⟨Z1956,(R (R Z6649 u40 40) u104 104),Z1956,Z1956⟩,⟨(R u127 Z2852 127),(R Z7573 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4726 u62 62) u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1287,Z5978,Z1287,Z1287⟩,⟨Z2217,(R (R Z6865 u40 40) u104 104),Z2217,Z2217⟩,⟨Z3086,(R Z7702 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5186 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1506,(R Z6226 u82 82),Z1506,Z1506⟩,⟨(R Z2373 u62 62),Z7012,(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨Z3327,(R (R Z7822 u40 40) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u74 Z710 74),(R (R Z5585 u62 62) u126 126),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1808,(R Z6492 u92 92),Z1808,Z1808⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R (R Z7265 u40 40) u82 82) u104 104),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3647⟩⟩,⟨⟨⟨Z35,(R (R Z4186 u62 62) u126 126),Z35,Z35⟩,⟨(R u22 Z1083 22),(R Z5789 u106 106),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1989,(R Z6706 u116 116),Z1989,Z1989⟩,⟨(R u49 Z2930 49),(R (R Z7617 u40 40) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z269,Z4839,Z269,Z269⟩,⟨(R (R Z1336 u82 82) u92 92),Z6022,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2248,(R Z6908 u82 82),Z2248,Z2248⟩,⟨(R u127 Z3163 127),Z7729,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5465,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6302 u92 92),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7035 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3456,Z7845,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z743 79),Z5653,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1833,Z6539,Z1833,Z1833⟩,⟨(R Z2669 u20 20),(R (R Z7290 u82 82) u116 116),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4498,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1156 88),(R (R Z5831 u62 62) u126 126),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2090,(R (R Z6761 u82 82) u116 116),Z2090,Z2090⟩,⟨(R Z2986 u62 62),(R (R Z7649 u92 92) u116 116),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4888 u62 62) u106 106) u126 126),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1395,Z6078,Z1395,Z1395⟩,⟨(R u76 Z2287 76),Z6945,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3252 127),Z7755,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z621 15),Z5518,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6406,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2515 49),(R Z7222 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3531⟩,⟨⟨(R u15 Z762 15),Z5712,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1892,(R (R Z6576 u40 40) u104 104),Z1892,Z1892⟩,⟨(R u113 Z2739 113),(R (R Z7382 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3758⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4634,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5853,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2141,Z6835,Z2141,Z2141⟩,⟨(R u127 Z3045 127),(R (R Z7679 u92 92) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5148,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1482,(R Z6192 u82 82),Z1482,Z1482⟩,⟨Z2345,(R Z6989 u116 116),Z2345,Z2345⟩,⟨(R u63 Z3274 63),(R (R Z7780 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z671,(R (R Z5550 u62 62) u126 126),Z671,Z671⟩,⟨(R Z1760 u106 106),(R Z6454 u92 92),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2538 113),(R Z7244 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5742 u62 62) u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1922,Z6628,Z1922,Z1922⟩,⟨(R (R Z2803 u86 86) u126 126),(R (R Z7446 u40 40) u104 104),(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1025 22),(R Z5772 u106 106),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1960,Z6654,Z1960,Z1960⟩,⟨(R (R Z2882 u24 24) u40 40),Z7583,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z226 65),Z4758,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1292,Z5987,Z1292,Z1292⟩,⟨Z2229,Z6870,Z2229,Z2229⟩,⟨Z3096,(R (R Z7713 u40 40) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z5418,(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨(R u22 Z1514 22),Z6244,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2389,(R (R Z7018 u40 40) u104 104),Z2389,Z2389⟩,⟨Z3353,(R (R Z7826 u40 40) u104 104),Z3353,Z3353⟩⟩,⟨⟨Z717,Z5604,Z717,Z717⟩,⟨Z1813,Z6500,Z1813,Z1813⟩,⟨(R u49 Z2598 49),(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4401,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z1093 22),(R Z5799 u106 106),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2015,Z6720,Z2015,Z2015⟩,⟨(R u113 Z2943 113),(R Z7631 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z286,Z4859,Z286,Z286⟩,⟨Z1349,(R Z6036 u82 82),Z1349,Z1349⟩,⟨Z2256,(R (R Z6914 u82 82) u116 116),Z2256,Z2256⟩,⟨(R Z3175 u126 126),Z7736,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5472 u62 62) u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6314,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2476 u40 40),(R Z7191 u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3488,(R Z7852 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z747 79),Z5670,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1848,(R (R Z6544 u40 40) u104 104),Z1848,Z1848⟩,⟨(R Z2673 u20 20),(R Z7295 u92 92),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4538,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1162 88),(R Z5838 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2105,Z6782,Z2105,Z2105⟩,⟨Z2995,(R Z7655 u92 92),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4903 u62 62) u126 126),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1416 u20 20),Z6096,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2300,(R Z6968 u116 116),Z2300,Z2300⟩,⟨(R u127 Z3256 127),(R Z7760 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z5531 u62 62) u126 126),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6414,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2526 113),(R Z7226 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3543⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5716 u62 62) u126 126),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1897,Z6588,Z1897,Z1897⟩,⟨Z2750,Z7422,Z2750,Z2750⟩,Z3762⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z4660 u106 106),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1259,(R (R Z5862 u62 62) u126 126),Z1259,Z1259⟩,⟨Z2148,(R (R Z6841 u40 40) u104 104),Z2148,Z2148⟩,⟨(R u127 Z3056 127),(R Z7687 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 Z391 88),Z5153,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1492,(R Z6200 u82 82),Z1492,Z1492⟩,⟨Z2350,Z6993,Z2350,Z2350⟩,⟨(R u127 Z3298 127),(R Z7791 u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z692 u10 10),(R (R Z5558 u62 62) u126 126),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1765,(R Z6464 u92 92),Z1765,Z1765⟩,⟨(R u49 Z2543 49),(R Z7248 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5750,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1930,(R (R Z6634 u40 40) u104 104),Z1930,Z1930⟩,⟨(R u63 Z2808 63),(R (R Z7469 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1065,Z5777,Z1065,Z1065⟩,⟨Z1970,Z6670,Z1970,Z1970⟩,⟨(R u88 Z2889 88),Z7600,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4812 u62 62) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1299,Z5998,Z1299,Z1299⟩,⟨Z2238,(R Z6878 u116 116),Z2238,Z2238⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z7717 u40 40) u104 104),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u76 (R u74 Z497 74) 76),Z5441,(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,⟨Z1532,(R (R Z6266 u40 40) u104 104),Z1532,Z1532⟩,⟨(R Z2398 u126 126),Z7022,(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨Z3392,(R (R (R Z7830 u40 40) u104 104) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z730 15),Z5615,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1818,Z6520,Z1818,Z1818⟩,⟨(R u113 Z2633 113),(R Z7282 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4426,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R u22 Z1097 22) u24 24),Z5812,(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R Z2025 u104 104),(R Z6749 u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2953 113),(R (R Z7640 u92 92) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z295,Z4866,Z295,Z295⟩,⟨Z1382,Z6058,Z1382,Z1382⟩,⟨(R Z2267 u12 12),(R Z6934 u92 92),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u63 Z3238 63),Z7746,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 (R u74 Z595 74) 76),Z5504,(R u76 (R u74 Z595 74) 76),(R u76 (R u74 Z595 74) 76)⟩,⟨(R Z1627 u24 24),(R (R Z6324 u40 40) u104 104),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2501 u104 104),(R Z7196 u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3496⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5692 u62 62) u106 106) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1866 u104 104),(R Z6558 u116 116),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2712 49),Z7349,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4552 u62 62) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1174,(R Z5843 u106 106),Z1174,Z1174⟩,⟨Z2122,(R (R Z6811 u40 40) u104 104),Z2122,Z2122⟩,⟨(R (R Z3014 u106 106) u126 126),(R (R (R Z7668 u40 40) u92 92) u104 104),(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z341 79),(R Z5108 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1452,(R Z6174 u82 82),Z1452,Z1452⟩,⟨Z2326,(R (R (R Z6975 u40 40) u92 92) u104 104),Z2326,Z2326⟩,⟨(R u127 Z3260 127),Z7764,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z647 79),Z5539,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1733,(R (R Z6423 u40 40) u104 104),Z1733,Z1733⟩,⟨(R u113 Z2530 113),(R (R Z7233 u82 82) u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3582⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5728,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1905,(R (R Z6603 u40 40) u104 104),Z1905,Z1905⟩,⟨(R u22 Z2763 22),(R Z7432 u92 92),(R u22 Z2763 22),(R u22 Z2763 22)⟩,Z3769⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4688,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1265,(R (R Z5871 u62 62) u126 126),Z1265,Z1265⟩,⟨Z2189,Z6847,Z2189,Z2189⟩,⟨(R u127 Z3063 127),Z7692,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z424 1),Z5160,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1496,(R (R (R Z6207 u40 40) u82 82) u104 104),Z1496,Z1496⟩,⟨Z2357,(R Z6998 u116 116),Z2357,Z2357⟩,⟨Z3317,(R (R Z7801 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z696 u10 10),(R Z5568 u106 106),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1788,(R Z6472 u92 92),Z1788,Z1788⟩,⟨(R u49 Z2547 49),(R Z7253 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3633⟩,⟨⟨(R Z940 u20 20),(R Z5754 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1934,(R (R Z6640 u40 40) u104 104),Z1934,Z1934⟩,⟨(R u63 Z2826 63),(R (R Z7473 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3847,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z951 84),Z5759,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z1948 u40 40),(R (R Z6646 u40 40) u104 104),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2847 127),(R Z7486 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4718 u62 62) u126 126),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1283,(R Z5964 u82 82),Z1283,Z1283⟩,⟨Z2204,Z6855,Z2204,Z2204⟩,⟨Z3082,(R (R Z7698 u40 40) u104 104),Z3082,Z3082⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z5176 u106 106),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u22 Z1502 22),(R Z6218 u82 82),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R Z2369 u62 62),(R Z7006 u116 116),(R Z2369 u62 62),(R Z2369 u62 62)⟩,⟨Z3324,(R (R Z7819 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨Z705,Z5577,Z705,Z705⟩,⟨Z1798,(R Z6486 u92 92),Z1798,Z1798⟩,⟨(R u113 Z2572 113),(R Z7260 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4046 u62 62) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1075,Z5786,Z1075,Z1075⟩,⟨Z1975,Z6696,Z1975,Z1975⟩,⟨(R u49 Z2920 49),(R (R Z7614 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u22 Z261 22),(R (R Z4825 u62 62) u126 126),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1321,Z6008,Z1321,Z1321⟩,⟨Z2244,(R (R Z6905 u82 82) u92 92),Z2244,Z2244⟩,⟨(R u63 Z3137 63),Z7726,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z531 15),Z5462,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1550 u86 86) u126 126),Z6280,(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7030,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3410,Z7836,Z3410,Z3410⟩⟩,⟨⟨(R u15 Z739 15),Z5648,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1827,Z6532,Z1827,Z1827⟩,⟨Z2652,(R (R Z7287 u82 82) u116 116),Z2652,Z2652⟩,Z3686⟩⟩,⟨⟨⟨Z88,Z4462,Z88,Z88⟩,⟨(R Z1150 u24 24),(R Z5819 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2084,(R (R (R Z6757 u40 40) u82 82) u104 104),Z2084,Z2084⟩,⟨Z2965,(R Z7646 u92 92),Z2965,Z2965⟩⟩,⟨⟨Z300,Z4879,Z300,Z300⟩,⟨(R Z1390 u92 92),(R (R Z6074 u40 40) u104 104),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u76 Z2277 76),Z6941,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u127 Z3249 127),(R (R Z7752 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u76 Z609 76),Z5511,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R Z1655 u92 92),Z6346,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2509 49),(R (R Z7215 u82 82) u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3525⟩,⟨⟨(R u79 Z757 79),Z5709,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,Z6572,Z1871,Z1871⟩,⟨(R u113 Z2732 113),(R (R Z7379 u40 40) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3745⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4584,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R (R Z5849 u62 62) u106 106) u126 126),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2137,Z6829,Z2137,Z2137⟩,⟨(R u63 Z3024 63),(R Z7673 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z353,Z5138,Z353,Z353⟩,⟨Z1479,(R (R Z6188 u82 82) u92 92),Z1479,Z1479⟩,⟨Z2342,(R (R Z6985 u40 40) u104 104),Z2342,Z2342⟩,⟨(R u63 Z3271 63),(R (R Z7777 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z659 79),Z5545,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1750,Z6448,Z1750,Z1750⟩,⟨(R u113 Z2535 113),(R Z7238 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3595⟩,⟨⟨(R u79 Z794 79),(R (R (R Z5737 u62 62) u106 106) u126 126),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1918,(R Z6618 u116 116),Z1918,Z1918⟩,⟨(R Z2800 u126 126),Z7440,(R Z2800 u126 126),(R Z2800 u126 126)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3861,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5768 u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1957,(R (R Z6650 u40 40) u104 104),Z1957,Z1957⟩,⟨Z2855,(R Z7574 u92 92),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4728 u62 62) u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1288,Z5980,Z1288,Z1288⟩,⟨Z2219,(R (R (R Z6866 u40 40) u104 104) u116 116),Z2219,Z2219⟩,⟨Z3087,Z7703,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5189 u62 62) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u22 Z1508 22),(R Z6228 u82 82),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2376,Z7014,Z2376,Z2376⟩,⟨Z3328,(R (R Z7823 u40 40) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u74 Z714 74),(R (R Z5586 u62 62) u126 126),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1810,Z6494,Z1810,Z1810⟩,⟨Z2594,(R (R (R Z7272 u40 40) u82 82) u104 104),Z2594,Z2594⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4188 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1084 22),(R Z5796 u106 106),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1990,Z6710,Z1990,Z1990⟩,⟨(R u49 Z2932 49),(R Z7624 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z275,Z4849,Z275,Z275⟩,⟨Z1341,Z6024,Z1341,Z1341⟩,⟨Z2250,(R (R (R Z6910 u40 40) u82 82) u104 104),Z2250,Z2250⟩,⟨(R u127 Z3164 127),(R Z7730 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5467,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6306,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3460,(R Z7846 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z744 79),Z5661,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1834,Z6540,Z1834,Z1834⟩,⟨(R Z2670 u20 20),(R (R Z7291 u82 82) u116 116),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4502,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1158 88),Z5832,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2093,(R Z6762 u82 82),Z2093,Z2093⟩,⟨(R Z2987 u62 62),(R Z7650 u92 92),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4897 u62 62) u126 126),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1398,Z6088,Z1398,Z1398⟩,⟨(R u76 Z2288 76),(R Z6959 u92 92),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u127 Z3253 127),Z7757,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5520 u62 62) u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6408,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2518 49),(R Z7223 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3536⟩,⟨⟨(R u15 Z766 15),Z5713,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1893,Z6578,Z1893,Z1893⟩,⟨(R u113 Z2743 113),(R Z7411 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4638,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1235,(R (R Z5856 u62 62) u126 126),Z1235,Z1235⟩,⟨Z2142,(R Z6836 u116 116),Z2142,Z2142⟩,⟨(R u127 Z3049 127),(R Z7681 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5149,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1483,(R Z6194 u82 82),Z1483,Z1483⟩,⟨Z2347,Z6990,Z2347,Z2347⟩,⟨(R u127 Z3295 127),(R (R Z7781 u40 40) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z680,(R Z5552 u106 106),Z680,Z680⟩,⟨Z1761,(R Z6456 u92 92),Z1761,Z1761⟩,⟨(R u113 Z2540 113),(R (R Z7245 u82 82) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5746 u62 62) u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1923,(R (R Z6630 u40 40) u104 104),Z1923,Z1923⟩,⟨(R (R Z2804 u86 86) u126 126),Z7451,(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1027 22),(R (R (R Z5773 u62 62) u106 106) u126 126),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1967,Z6656,Z1967,Z1967⟩,⟨(R (R Z2883 u24 24) u40 40),Z7587,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4761 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1293,Z5990,Z1293,Z1293⟩,⟨Z2230,Z6873,Z2230,Z2230⟩,⟨Z3100,(R (R Z7714 u40 40) u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u76 (R u74 Z488 74) 76),Z5420,(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,⟨(R u22 Z1517 22),(R Z6248 u92 92),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R (R Z7019 u40 40) u104 104) u116 116),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3357,(R (R (R Z7827 u40 40) u104 104) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z721,Z5605,Z721,Z721⟩,⟨Z1814,(R (R Z6507 u40 40) u104 104),Z1814,Z1814⟩,⟨(R u49 Z2609 49),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4418 u62 62) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1094 22),(R Z5800 u106 106),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2016,Z6721,Z2016,Z2016⟩,⟨(R u113 Z2946 113),(R Z7633 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z288,Z4860,Z288,Z288⟩,⟨Z1355,Z6040,Z1355,Z1355⟩,⟨Z2259,(R Z6916 u82 82),Z2259,Z2259⟩,⟨(R u63 Z3232 63),Z7737,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z556 79),Z5479,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6318,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2477,(R Z7192 u82 82),Z2477,Z2477⟩,Z3489⟩,⟨⟨(R u79 Z748 79),(R (R Z5671 u62 62) u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1853,Z6547,Z1853,Z1853⟩,⟨Z2700,Z7296,Z2700,Z2700⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4542,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,(R Z5839 u106 106),Z1167,Z1167⟩,⟨Z2107,(R (R Z6786 u40 40) u104 104),Z2107,Z2107⟩,⟨Z3006,(R (R Z7657 u92 92) u116 116),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z334 79),Z5092,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1418 u12 12) u20 20),Z6098,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2303,Z6970,Z2303,Z2303⟩,⟨(R u127 Z3257 127),Z7761,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z634 15),Z5532,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6416,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2527 113),(R (R Z7227 u82 82) u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3553⟩,⟨⟨(R u79 Z786 79),(R Z5718 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1899,(R Z6590 u116 116),Z1899,Z1899⟩,⟨Z2753,(R Z7423 u92 92),Z2753,Z2753⟩,Z3763⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),(R Z4668 u106 106),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1260,(R (R Z5865 u62 62) u126 126),Z1260,Z1260⟩,⟨Z2150,Z6842,Z2150,Z2150⟩,⟨(R u127 Z3057 127),Z7688,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z393 88),Z5155,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1493,(R Z6202 u82 82),Z1493,Z1493⟩,⟨Z2352,(R (R Z6994 u40 40) u104 104),Z2352,Z2352⟩,⟨(R u127 Z3299 127),(R Z7795 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z693 u10 10),(R (R Z5565 u62 62) u126 126),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1770,(R (R (R Z6466 u40 40) u92 92) u104 104),Z1770,Z1770⟩,⟨(R u49 Z2544 49),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5751 u62 62) u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1931,(R (R Z6635 u40 40) u104 104),Z1931,Z1931⟩,⟨(R u63 Z2811 63),(R (R Z7470 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1070 u86 86),(R (R Z5778 u62 62) u126 126),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1971 u104 104),Z6672,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u88 Z2900 88),(R Z7602 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z238 65),Z4813,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1301,Z6000,Z1301,Z1301⟩,⟨Z2240,Z6880,Z2240,Z2240⟩,⟨(R Z3120 u92 92),Z7719,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u76 (R u74 Z499 74) 76),(R (R Z5442 u62 62) u126 126),(R u76 (R u74 Z499 74) 76),(R u76 (R u74 Z499 74) 76)⟩,⟨Z1538,(R (R Z6267 u40 40) u104 104),Z1538,Z1538⟩,⟨(R (R Z2400 u106 106) u126 126),Z7026,(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,⟨Z3393,(R (R (R Z7831 u40 40) u104 104) u116 116),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5616 u62 62) u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1820,(R Z6522 u116 116),Z1820,Z1820⟩,⟨(R u113 Z2634 113),(R Z7283 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4430,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u22 Z1098 22) u24 24),(R (R Z5813 u62 62) u126 126),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨(R Z2027 u104 104),(R (R Z6752 u82 82) u92 92),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2955 113),(R Z7641 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4867 u62 62) u126 126),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1383,Z6064,Z1383,Z1383⟩,⟨Z2273,Z6935,Z2273,Z2273⟩,⟨(R u63 Z3241 63),(R (R Z7748 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u76 Z600 76),(R (R Z5505 u62 62) u126 126),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R Z1630 u24 24),Z6330,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2502 u104 104),(R Z7197 u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3498⟩,⟨⟨(R u79 Z752 79),Z5702,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6559 u116 116),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u49 Z2717 49),(R (R Z7355 u40 40) u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4554,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1181,(R Z5844 u106 106),Z1181,Z1181⟩,⟨(R Z2130 u106 106),Z6813,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3015 u106 106),(R (R (R Z7669 u40 40) u92 92) u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z343 79),Z5112,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1468,(R Z6176 u82 82),Z1468,Z1468⟩,⟨Z2327,(R Z6977 u92 92),Z2327,Z2327⟩,⟨(R u127 Z3261 127),Z7765,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5541 u62 62) u126 126),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1734,Z6428,Z1734,Z1734⟩,⟨(R u113 Z2531 113),(R (R Z7234 u82 82) u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3585⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5731 u62 62) u126 126),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1906,(R (R Z6604 u40 40) u104 104),Z1906,Z1906⟩,⟨(R u22 Z2769 22),(R Z7433 u92 92),(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3771⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4702,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1268,(R (R Z5872 u62 62) u126 126),Z1268,Z1268⟩,⟨Z2191,(R (R Z6849 u40 40) u104 104),Z2191,Z2191⟩,⟨Z3068,Z7693,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5164 u62 62) u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1497,(R (R (R Z6208 u40 40) u82 82) u104 104),Z1497,Z1497⟩,⟨Z2359,Z6999,Z2359,Z2359⟩,⟨Z3318,(R (R Z7802 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R Z697 u10 10),(R (R (R Z5571 u62 62) u106 106) u126 126),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1789,(R Z6474 u92 92),Z1789,Z1789⟩,⟨(R u49 Z2548 49),(R (R Z7254 u82 82) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3635⟩,⟨⟨(R Z941 u20 20),Z5755,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1941,(R (R (R Z6641 u40 40) u104 104) u116 116),Z1941,Z1941⟩,⟨(R u127 Z2834 127),Z7479,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3832⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26189 ok26189)
