import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s18001 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 860285396771553322) (lf 155655) (lf 155655)) (node (lf 26941055131685) (lf 101162049536036) (lf 26941055131685) (lf 26941055131685)) (lf 8389402717) (lf 9297915697060171284496)) (node (node (lf 86321394720901) (lf 115456506323026) (lf 86321394720901) (lf 86321394720901)) (node (lf 7852236837) (lf 101160438923312) (lf 7852236837) (lf 7852236837)) (lf 13577380161132323012656) (lf 116558702215196)) (node (node (lf 14429905047) (lf 6936723446222775697420) (lf 14429905047) (lf 14429905047)) (node (lf 139100906021021) (lf 103361072988220) (lf 139100906021021) (lf 139100906021021)) (lf 1056889) (lf 1117015860944044076)) (node (node (lf 270365) (lf 7305712375291212873748) (lf 270365) (lf 270365)) (lf 1728595) (lf 3260747) (lf 122604942295052))) (node (node (node (lf 4630618117) (lf 105015306387506) (lf 4630618117) (lf 4630618117)) (node (lf 96218744414351) (lf 108857020432420) (lf 96218744414351) (lf 96218744414351)) (lf 139103053717661) (lf 123154966773776)) (node (node (lf 11745222791) (lf 6936642379230459625480) (lf 11745222791) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 7785185328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 136356019486902) (lf 8264925063722461151272)) (node (node (lf 14698373275) (lf 76973598965772) (lf 14698373275) (lf 14698373275)) (node (lf 581699) (lf 111057654382666) (lf 581699) (lf 581699)) (lf 3178761) (lf 8855401025763917086774)) (node (node (lf 30239724216359) (lf 846758100785922068) (lf 30239724216359) (lf 30239724216359)) (lf 51132995624981) (lf 3408225) (lf 860285395295158292))) (node (node (node (lf 13355835527) (lf 111057050353732) (lf 13355835527) (lf 13355835527)) (node (lf 3288702993) (lf 6936804525309719674918) (lf 3288702993) (lf 3288702993)) (lf 1843297) (lf 138546786959384)) (node (node (lf 87970662154376) (lf 828737101985349640) (lf 87970662154376) (lf 87970662154376)) (node (lf 136351858475176) (lf 846774591849726002) (lf 136351858475176) (lf 136351858475176)) (lf 14020102025499227619388) (lf 9150666016837537234984)) (node (node (lf 121506840682637) (lf 76971183210508) (lf 121506840682637) (lf 121506840682637)) (lf 119860593516682) (lf 3309861) (lf 136354475212896)) (node (node (lf 57727112241189) (lf 846767993437601828) (lf 57727112241189) (lf 57727112241189)) (lf 14430134471) (lf 3277173) (lf 122605479559188))) (node (node (node (lf 2885787659) (lf 111057050402890) (lf 2885787659) (lf 2885787659)) (node (lf 3825623077) (lf 828755795293700138) (lf 3825623077) (lf 3825623077)) (lf 1621361844068098088) (lf 1080987063388209176)) (node (node (lf 5704491029) (lf 666609713080860684) (lf 5704491029) (lf 5704491029)) (node (lf 9224227824150620029082) (lf 101162854940728) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 2105535) (lf 1008908577555300396)) (node (node (lf 778267) (lf 990873288056274964) (lf 778267) (lf 778267)) (lf 113813078204559) (lf 3350935) (lf 122604673597448)) (node (node (lf 57728185999369) (lf 4563796004) (lf 57728185999369) (lf 57728185999369)) (lf 16644833494) (lf 702640708586242064) (lf 6375997476)))) (node (node (node (node (lf 1204357) (lf 105015306240048) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 909830483788398628) (lf 24741897609229) (lf 24741897609229)) (lf 6241820701) (lf 954842291477250064)) (node (node (lf 85771571798154) (lf 120954064461916) (lf 85771571798154) (lf 85771571798154)) (node (lf 11437512781245968695318) (lf 103358656905264) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 68727597867123) (lf 138548935098396)) (node (node (lf 10330428900450345598984) (lf 765688905688498188) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138551150198940) (lf 103361878491196) (lf 138551150198940) (lf 138551150198940)) (lf 17249050873) (lf 123156980039726)) (node (node (lf 6509830169) (lf 6936804515414115024916) (lf 6509830169) (lf 6509830169)) (lf 102158438020455122562727954) (lf 3244369) (lf 76972189941772))) (node (node (node (lf 9463472261) (lf 105015306780722) (lf 9463472261) (lf 9463472261)) (node (lf 855780147877691534) (lf 120952453726244) (lf 855780147877691534) (lf 855780147877691534)) (lf 1135030266232520860) (lf 1008892084880637976)) (node (node (lf 26939175837705) (lf 74770012209160) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825655833) (lf 990902974870536240) (lf 3825655833) (lf 3825655833)) (lf 13872528070710259417144) (lf 9150404808059149271080)) (node (node (lf 85837127663780156267462668) (lf 7453313345080875483148) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 12027736550504854511682) (lf 3457297) (lf 116562057658446)) (node (node (lf 96218610196615) (lf 81370840334356) (lf 96218610196615) (lf 96218610196615)) (lf 64327672045637) (lf 3514795) (lf 81370236354580))) (node (node (node (lf 1122313) (lf 115455096930372) (lf 1122313) (lf 1122313)) (node (lf 7583703081) (lf 91264834371622) (lf 7583703081) (lf 7583703081)) (lf 106390194929471084095471648) (lf 1116988373152940056)) (node (node (lf 10403094675) (lf 74772159791112) (lf 10403094675) (lf 10403094675)) (node (lf 11585104750433446281242) (lf 97864320155698) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 16980599005) (lf 1080959575597105196)) (node (node (lf 121508719730829) (lf 8117477196528920117260) (lf 121508719730829) (lf 121508719730829)) (lf 6241787979) (lf 3326247) (lf 9150666037728258162766)) (node (node (lf 31338833174537) (lf 91266444738596) (lf 31338833174537) (lf 31338833174537)) (lf 14430036119) (lf 3449251) (lf 12818186276))) (node (node (node (lf 11476770955) (lf 1004423676739420234) (lf 11476770955) (lf 11476770955)) (node (lf 4094058517) (lf 846770193803214890) (lf 4094058517) (lf 4094058517)) (lf 7584211023) (lf 8855193845887406506012)) (node (node (lf 116558702747794) (lf 666609715228344332) (lf 116558702747794) (lf 116558702747794)) (node (lf 499771) (lf 101162049732664) (lf 499771) (lf 499771)) (lf 2056383) (lf 14362001452)) (node (node (lf 1319055) (lf 765693303735009300) (lf 1319055) (lf 1319055)) (lf 1071978770998018190) (lf 3473729) (lf 122604674252808)) (node (node (lf 101166412513416) (lf 6979715108) (lf 101166412513416) (lf 101166412513416)) (lf 121510733439179) (lf 6198808649475800924176) (lf 120959097602084)))) (node (node (node (node (lf 80273610948740) (lf 12818448432) (lf 80273610948740) (lf 80273610948740)) (node (lf 33538393350157) (lf 103361072824356) (lf 33538393350157) (lf 33538393350157)) (lf 139103322218715) (lf 1116971880478507024)) (node (node (lf 5301739535) (lf 6124949611188743929864) (lf 5301739535) (lf 5301739535)) (node (lf 135802102669491) (lf 990895278289027120) (lf 135802102669491) (lf 135802102669491)) (lf 8389566549) (lf 783718697226567720)) (node (node (lf 10537361555) (lf 801717702841729036) (lf 10537361555) (lf 10537361555)) (node (lf 1564847) (lf 120952453726276) (lf 1564847) (lf 1564847)) (lf 17248952545) (lf 7896161322331974303790)) (node (node (lf 10805813393) (lf 8117396136133673811988) (lf 10805813393) (lf 10805813393)) (lf 119861130461395) (lf 3162451) (lf 76972794044428))) (node (node (node (lf 2617319431) (lf 105015709139000) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 115456506216484) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 794719) (lf 1080956277062172696)) (node (node (lf 82209907429036952849072140) (lf 74772159692808) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 466969) (lf 120952453726256) (lf 466969) (lf 466969)) (lf 8389615731) (lf 119858042454056)) (node (node (lf 121506572230805) (lf 828739305035202572) (lf 121506572230805) (lf 121506572230805)) (lf 117661570228358) (lf 3408153) (lf 123159530176596)) (node (node (lf 100067236446375) (lf 8117513229723985657876) (lf 100067236446375) (lf 100067236446375)) (lf 14832804051) (lf 3342691) (lf 1004413777510744084))) (node (node (node (lf 9740061028098951421956) (lf 14966128708) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1466419) (lf 91266445082662) (lf 1466419) (lf 1466419)) (lf 13060808272824844697634) (lf 13825064984)) (node (node (lf 14161207443) (lf 801715508247674888) (lf 14161207443) (lf 14161207443)) (node (lf 103916399583387) (lf 846777890384609336) (lf 103916399583387) (lf 103916399583387)) (lf 16980353213) (lf 954863182198259756)) (node (node (lf 8117414157133615939724) (lf 81367081975828) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 6241738765) (lf 3359023) (lf 8855446081551400173658)) (node (node (lf 26940786647049) (lf 93463052107812) (lf 26940786647049) (lf 26940786647049)) (lf 15101255893) (lf 3219847) (lf 105015977410596))) (node (node (node (lf 11476885643) (lf 115455096930384) (lf 11476885643) (lf 11476885643)) (node (lf 7852154901) (lf 97861098684464) (lf 7852154901) (lf 7852154901)) (lf 16175194319) (lf 1008892084880769052)) (node (node (lf 1237015) (lf 76969035464716) (lf 1237015) (lf 1237015)) (node (lf 499741) (lf 103359462277180) (lf 499741) (lf 499741)) (lf 1958079) (lf 16912449580)) (node (node (lf 1564827) (lf 81368424251412) (lf 1564827) (lf 1564827)) (lf 62128917192783) (lf 3178821) (lf 76972189581324)) (node (node (lf 32438747504683) (lf 97861098684452) (lf 32438747504683) (lf 32438747504683)) (lf 9224371956933029675162) (lf 6420223621556246741008) (lf 14966226980)))) (node (node (node (node (lf 2483101701) (lf 14966226992) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 115454224400420) (lf 1433647) (lf 1433647)) (lf 139103053766813) (lf 100065222246416)) (node (node (lf 11745239183) (lf 630578721601978376) (lf 11745239183) (lf 11745239183)) (node (lf 135801968320663) (lf 5369266224) (lf 135801968320663) (lf 135801968320663)) (lf 7986667575) (lf 1116985074618040360)) (node (node (lf 12550627475) (lf 909804095509233676) (lf 12550627475) (lf 12550627475)) (node (lf 1441222253529727008) (lf 115456506216516) (lf 1441222253529727008) (lf 1441222253529727008)) (lf 3195139) (lf 116560447045686)) (node (node (lf 303139) (lf 7305757411287486660628) (lf 303139) (lf 303139)) (lf 119861130453138) (lf 3490135) (lf 105013292859412))) (node (node (node (lf 10134560903) (lf 103360469008444) (lf 10134560903) (lf 10134560903)) (node (lf 3288719377) (lf 91264028901414) (lf 3288719377) (lf 3288719377)) (lf 1843423) (lf 360472)) (node (node (lf 720655664502898824) (lf 6789149491433807593480) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8120639529) (lf 115456506216496) (lf 8120639529) (lf 8120639529)) (lf 16980599003) (lf 138549740404776)) (node (node (lf 88521223348365) (lf 846753701128798220) (lf 88521223348365) (lf 88521223348365)) (lf 6107553867) (lf 3490077) (lf 131955757547606)) (node (node (lf 1384489) (lf 81371645935636) (lf 1384489) (lf 1384489)) (lf 120960574963860) (lf 3285391) (lf 1004418175557320724))) (node (node (node (lf 92368171745412) (lf 108858027147334) (lf 92368171745412) (lf 92368171745412)) (node (lf 12215279762) (lf 93465468076074) (lf 12215279762) (lf 12215279762)) (lf 66528037642281) (lf 16643981336)) (node (node (lf 1220629) (lf 846751501300236296) (lf 1220629) (lf 1220629)) (node (lf 138001260109979) (lf 101160439021624) (lf 138001260109979) (lf 138001260109979)) (lf 14093889000144529899614) (lf 12482723884)) (node (node (lf 270359) (lf 81368424153108) (lf 270359) (lf 270359)) (lf 6241689613) (lf 3506487) (lf 12818571332)) (node (node (lf 57727112224777) (lf 93465468026916) (lf 57727112224777) (lf 57727112224777)) (lf 136354475983060) (lf 3408255) (lf 14965833764))) (node (node (node (lf 1946296333) (lf 14966128720) (lf 1946296333) (lf 1946296333)) (node (lf 3825508373) (lf 846777889042399280) (lf 3825508373) (lf 3825508373)) (lf 1974385) (lf 102265050841116)) (node (node (lf 12282159251) (lf 909804095509135372) (lf 12282159251) (lf 12282159251)) (node (lf 8389107741) (lf 891816088097570876) (lf 8389107741) (lf 8389107741)) (lf 8658067569) (lf 981901273039798316)) (node (node (lf 1826959) (lf 81371645476884) (lf 1826959) (lf 1826959)) (lf 6510223377) (lf 3342661) (lf 860288693293219852)) (node (node (lf 12483674283) (lf 97864319909924) (lf 12483674283) (lf 12483674283)) (lf 6510321755) (lf 7895963147455695224848) (lf 1004406082137194534))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 860290894329774122) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538393350187) (lf 101162854842404) (lf 33538393350187) (lf 33538393350187)) (lf 6510321693) (lf 783705503087034384)) (node (node (lf 702640716170477700) (lf 122609640308818) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7852236821) (lf 990893079265738800) (lf 7852236821) (lf 7852236821)) (lf 17181843694) (lf 123155772080156)) (node (node (lf 963870385950048390) (lf 747674508521160716) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12685099164) (lf 103361878294588) (lf 12685099164) (lf 12685099164)) (lf 8657969249) (lf 1135030259721961516)) (node (node (lf 6509830173) (lf 801722102901522452) (lf 6509830173) (lf 6509830173)) (lf 102158438020456222141603906) (lf 3408207) (lf 891789698409218060))) (node (node (node (lf 2483200005) (lf 891817741525762098) (lf 2483200005) (lf 2483200005)) (node (lf 131403384971431) (lf 108859436351524) (lf 131403384971431) (lf 131403384971431)) (lf 1135030266232520916) (lf 131951059927056)) (node (node (lf 13892706439) (lf 666607519426314248) (lf 13892706439) (lf 13892706439)) (node (lf 1515577) (lf 108857020432432) (lf 1515577) (lf 1515577)) (lf 2039929) (lf 8855220874082240544808)) (node (node (lf 85835946946058649289785356) (lf 6936777489418304241676) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 614467) (lf 990907374527807570) (lf 614467) (lf 614467)) (lf 3211529) (lf 9150666024534118629430)) (node (node (lf 88859811084653856798556166) (lf 846758101591228436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 64327135158341) (lf 3440993) (lf 1004400583371014164))) (node (node (node (lf 11208417415) (lf 122609103093828) (lf 11208417415) (lf 11208417415)) (node (lf 7583703085) (lf 828753597881057318) (lf 7583703085) (lf 7583703085)) (lf 12987084341976450695248) (lf 11677319192)) (node (node (lf 1204243) (lf 846751500763267080) (lf 1204243) (lf 1204243)) (node (lf 16644513974) (lf 846774594265645106) (lf 16644513974) (lf 16644513974)) (lf 114852675792889672658288700) (lf 11677319212)) (node (node (lf 103914386137229) (lf 990868890010025996) (lf 103914386137229) (lf 103914386137229)) (lf 13826089098) (lf 3326245) (lf 136355548954736)) (node (node (lf 31339370061863) (lf 91264028819492) (lf 31339370061863) (lf 31339370061863)) (lf 16577650899) (lf 3252619) (lf 105014500835364))) (node (node (node (lf 5033517067) (lf 122609103142986) (lf 5033517067) (lf 5033517067)) (node (lf 3825623061) (lf 846770192997908522) (lf 3825623061) (lf 3825623061)) (lf 7181262891) (lf 1117024657037197336)) (node (node (lf 117108525670547) (lf 666609713886167052) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227824150619963546) (lf 909828285167910968) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 2056439) (lf 1135009369000722476)) (node (node (lf 778263) (lf 81370840072212) (lf 778263) (lf 778263)) (lf 1071978770998051014) (lf 3375425) (lf 105012487651336)) (node (node (lf 101716168335497) (lf 5369102372) (lf 101716168335497) (lf 101716168335497)) (lf 16644833492) (lf 756683904919994384) (lf 14965932068)))) (node (node (node (node (lf 1138823) (lf 105015708942384) (lf 1138823) (lf 1138823)) (node (lf 33538124898317) (lf 103359462211620) (lf 33538124898317) (lf 33538124898317)) (lf 68725718556701) (lf 981863889644126224)) (node (node (lf 85771370446980) (lf 12818743400) (lf 85771370446980) (lf 85771370446980)) (node (lf 11437512781245968597014) (lf 891816085010481200) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 68727597867093) (lf 8855392004271011168284)) (node (node (lf 10330428900450345582600) (lf 6789167508031340363788) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16912982172) (lf 909835981346619460) (lf 16912982172) (lf 16912982172)) (lf 17249050865) (lf 131953073193006)) (node (node (lf 270353) (lf 828743699860488212) (lf 270353) (lf 270353)) (lf 102158438020456222074355730) (lf 3260753) (lf 945832893937762316))) (node (node (node (lf 10000343173) (lf 122607492825138) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176664260774) (lf 6979977252) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1135028616763703452) (lf 1080949679992307736)) (node (node (lf 44531361882121) (lf 801715503818375176) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120639543) (lf 111057654333488) (lf 8120639543) (lf 8120639543)) (lf 16712130745) (lf 102265856147496)) (node (node (lf 85837127663781805736230924) (lf 828739302619283468) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12027736546106338197510) (lf 3490065) (lf 123159127523406)) (node (node (lf 100616656707719) (lf 81371645640724) (lf 100616656707719) (lf 100616656707719)) (lf 51132995510293) (lf 3539297) (lf 122605479165972))) (node (node (node (lf 22541666230281) (lf 120952655151172) (lf 22541666230281) (lf 22541666230281)) (node (lf 62125695639569) (lf 91266444984358) (lf 62125695639569) (lf 62125695639569)) (lf 12987084341976450596896) (lf 12214255640)) (node (node (lf 12013707411) (lf 990866690986606600) (lf 12013707411) (lf 12013707411)) (node (lf 11585104750433446215706) (lf 97864320352306) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 16980598973) (lf 1116988373152940076)) (node (node (lf 6936696433977169445004) (lf 909804098328018956) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 5436432397) (lf 3375405) (lf 8855419056655101018196)) (node (node (lf 57728185999399) (lf 93461709930532) (lf 57728185999399) (lf 57728185999399)) (lf 16577650839) (lf 3506553) (lf 105015306240036))) (node (node (node (lf 13624254603) (lf 111057654505546) (lf 13624254603) (lf 13624254603)) (node (lf 7852236851) (lf 846770195413827626) (lf 7852236851) (lf 7852236851)) (lf 7584210991) (lf 783712100156801052)) (node (node (lf 116558232961156) (lf 666609718449569804) (lf 116558232961156) (lf 116558232961156)) (node (lf 4094124077) (lf 101162855039032) (lf 4094124077) (lf 4094124077)) (lf 2023663) (lf 15033172012)) (node (node (lf 1564833) (lf 801722100888240148) (lf 1564833) (lf 1564833)) (lf 6510223439) (lf 3506497) (lf 666609717040283660)) (node (node (lf 101166412513416) (lf 7785021476) (lf 101166412513416) (lf 101166412513416)) (lf 138003542139083) (lf 85771570872336) (lf 120952655151140)))) (node (node (node (node (lf 1089541) (lf 6375997488) (lf 1089541) (lf 1089541)) (node (lf 33538124849165) (lf 103361878130724) (lf 33538124849165) (lf 33538124849165)) (lf 123709890977949) (lf 1134986279256424464)) (node (node (lf 5301985295) (lf 630578717843881992) (lf 5301985295) (lf 5301985295)) (node (lf 101717107859607) (lf 103361072824368) (lf 101717107859607) (lf 101717107859607)) (lf 13724936103172250681428) (lf 11274649640)) (node (node (lf 10537361547) (lf 828739301008605196) (lf 10537361547) (lf 10537361547)) (node (lf 4094107697) (lf 6979977284) (lf 4094107697) (lf 4094107697)) (lf 1157563659344281824) (lf 8855446057362144362542)) (node (node (lf 15100813469) (lf 828743702276407316) (lf 15100813469) (lf 15100813469)) (lf 981902380739747986) (lf 3195219) (lf 105012756643852))) (node (node (node (lf 4764803079) (lf 105015709335608) (lf 4764803079) (lf 4764803079)) (node (lf 3288719405) (lf 7785480228) (lf 3288719405) (lf 3288719405)) (lf 778331) (lf 1116985074618007576)) (node (node (lf 79724190736521) (lf 74773770305544) (lf 79724190736521) (lf 79724190736521)) (node (lf 991289) (lf 6979977264) (lf 991289) (lf 991289)) (lf 8389615723) (lf 123156577386536)) (node (node (lf 103914386186381) (lf 846753700323491852) (lf 103914386186381) (lf 103914386186381)) (lf 13826056326) (lf 3424537) (lf 131955623329876)) (node (node (lf 95668787273862) (lf 945837293393559572) (lf 95668787273862) (lf 95668787273862)) (lf 14295916693) (lf 3178857) (lf 81370236452884))) (node (node (node (lf 92918464454791) (lf 12818743364) (lf 92918464454791) (lf 92918464454791)) (node (lf 102816619585683) (lf 828755793683021866) (lf 102816619585683) (lf 102816619585683)) (lf 7047274567) (lf 14227767320)) (node (node (lf 12013756563) (lf 6936804508817045258248) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393259) (lf 846777891995222072) (lf 138001394393259) (lf 138001394393259)) (lf 1153060609606779068) (lf 963870381587218476)) (node (node (lf 8117414155484147122316) (lf 801722100888141844) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 6241787973) (lf 3244337) (lf 9150666047623862812768)) (node (node (lf 57727649128485) (lf 891806189405683748) (lf 57727649128485) (lf 57727649128485)) (lf 16711868629) (lf 3391869) (lf 122608163455012))) (node (node (node (lf 13624369291) (lf 120952655151184) (lf 13624369291) (lf 13624369291)) (node (lf 4094107685) (lf 97861903990832) (lf 4094107685) (lf 4094107685)) (lf 16175194287) (lf 1116978477548273692)) (node (node (lf 3691192343) (lf 828739301008506892) (lf 3691192343) (lf 3691192343)) (node (lf 1024061) (lf 103361072889916) (lf 1024061) (lf 1024061)) (lf 9445859000902036996286) (lf 1008919572671741996)) (node (node (lf 1826971) (lf 81369229557780) (lf 1826971) (lf 1826971)) (lf 53331750412305) (lf 3195205) (lf 122604942032908)) (node (node (lf 58827026554891) (lf 891810587452260388) (lf 58827026554891) (lf 58827026554891)) (lf 9224371956933029609626) (lf 6715371526736136437776) (lf 860285396503117862)))) (node (node (node (node (lf 4630585349) (lf 860288695843356722) (lf 4630585349) (lf 4630585349)) (node (lf 26941189349415) (lf 120952453627940) (lf 26941189349415) (lf 26941189349415)) (lf 139103322218709) (lf 113259361976336)) (node (node (lf 13892722831) (lf 666607514057605128) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651925158) (lf 115454224400432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16712130775) (lf 1134999473395957800)) (node (node (lf 14698111123) (lf 76971183046668) (lf 14698111123) (lf 14698111123)) (node (lf 1441222253529661472) (lf 120954064437316) (lf 1441222253529661472) (lf 1441222253529661472)) (lf 3219847) (lf 117659958689846)) (node (node (lf 319523) (lf 7453331363877431509012) (lf 319523) (lf 319523)) (lf 1744981) (lf 3391835) (lf 81370236092436))) (node (node (node (lf 11208302727) (lf 105015977869372) (lf 11208302727) (lf 11208302727)) (node (lf 7583703087) (lf 91264834207782) (lf 7583703087) (lf 7583703087)) (lf 1827035) (lf 113254932512792)) (node (node (lf 79724123619464) (lf 747672311913824264) (lf 79724123619464) (lf 79724123619464)) (node (lf 8120639513) (lf 120954064437296) (lf 8120639513) (lf 8120639513)) (lf 16980598971) (lf 8265069178910537269288)) (node (node (lf 103914654638229) (lf 846753702739410956) (lf 103914654638229) (lf 103914654638229)) (lf 99740291233317385788735498) (lf 3195173) (lf 123159932829786)) (node (node (lf 26940786663461) (lf 765703198936973348) (lf 26940786663461) (lf 26940786663461)) (lf 1761367) (lf 3482023) (lf 990873288258060308))) (node (node (node (lf 92368641532038) (lf 990900776048754758) (lf 92368641532038) (lf 92368641532038)) (node (lf 12483715218) (lf 93466273382442) (lf 12483715218) (lf 12483715218)) (lf 1621361844068098150) (lf 1008919572671741976)) (node (node (lf 1946361877) (lf 846751502105542664) (lf 1946361877) (lf 1946361877)) (node (lf 138001260044443) (lf 945857082321043512) (lf 138001260044443) (lf 138001260044443)) (lf 2105595) (lf 927843783054671916)) (node (node (lf 270351) (lf 891794094777729044) (lf 270351) (lf 270351)) (lf 44535523139655) (lf 3522871) (lf 1004384089891045384)) (node (node (lf 31339370061833) (lf 97859890708516) (lf 31339370061833) (lf 31339370061833)) (lf 15034138836) (lf 3539327) (lf 108858027065380))) (node (node (node (lf 3020038157) (lf 7785406544) (lf 3020038157) (lf 3020038157)) (node (lf 7852204069) (lf 101159633616944) (lf 7852204069) (lf 7852204069)) (lf 62129856913489) (lf 7600896313666168111132)) (node (node (lf 14429642899) (lf 76971182948364) (lf 14429642899) (lf 14429642899)) (node (lf 4094009373) (lf 909830485801779260) (lf 4094009373) (lf 4094009373)) (lf 8658067553) (lf 1080980466318344236)) (node (node (lf 8191210140627507527822) (lf 6789203541226405904404) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 7583965201) (lf 3162439) (lf 846753702135431180)) (node (node (lf 11678343306) (lf 846777889042399268) (lf 11678343306) (lf 11678343306)) (lf 8389369947) (lf 8264898028930557345808) (lf 105014501474342))))) (node (node (node (node (node (lf 1106053) (lf 93464864358442) (lf 1106053) (lf 1106053)) (node (lf 26941055131661) (lf 103358656905252) (lf 26941055131661) (lf 26941055131661)) (lf 68725987057693) (lf 837748699420786704)) (node (node (lf 702640716170477700) (lf 120953259155548) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7852040213) (lf 101162049536048) (lf 7852040213) (lf 7852040213)) (lf 7852679251) (lf 131951865233436)) (node (node (lf 10330428900450345598996) (lf 747674509326467084) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16912982202) (lf 945859282820808764) (lf 16912982202) (lf 16912982202)) (lf 1056881) (lf 1135039055815114796)) (node (node (lf 2214797329) (lf 801722104512135188) (lf 2214797329) (lf 2214797329)) (lf 102157552558725185994768402) (lf 3178833) (lf 909804096918732812))) (node (node (node (lf 4630683653) (lf 1004411580500721714) (lf 4630683653) (lf 4630683653)) (node (lf 131403384971407) (lf 111056043720740) (lf 131403384971407) (lf 131403384971407)) (lf 1008927827197329564) (lf 136349106503696)) (node (node (lf 13892968591) (lf 747672307484622856) (lf 13892968591) (lf 13892968591)) (node (lf 466999) (lf 108859436351536) (lf 466999) (lf 466999)) (lf 66528306077753) (lf 9297942731852075089960)) (node (node (lf 85837127663781805736280084) (lf 6936804511016068513804) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 680003) (lf 115456506396754) (lf 680003) (lf 680003)) (lf 3293449) (lf 131953878499386)) (node (node (lf 88859811120682653817520134) (lf 945837291111743508) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 46734814781461) (lf 3473761) (lf 1004406080929234964))) (node (node (node (lf 13355901063) (lf 6375997508) (lf 13355901063) (lf 13355901063)) (node (lf 62125695672337) (lf 846767997195878438) (lf 62125695672337) (lf 62125695672337)) (lf 12986944728738600452128) (lf 927837185984806936)) (node (node (lf 5570207763) (lf 74771354484744) (lf 5570207763) (lf 5570207763)) (node (lf 136351858475176) (lf 97864320057394) (lf 136351858475176) (lf 136351858475176)) (lf 14020102025499227422780) (lf 954858784151683116)) (node (node (lf 121506572181645) (lf 909804095912099852) (lf 121506572181645) (lf 121506572181645)) (lf 14631395466) (lf 3162407) (lf 138554572243056)) (node (node (lf 26940786663433) (lf 909818389160312868) (lf 26940786663433) (lf 26940786663433)) (lf 14430134423) (lf 3375481) (lf 122606686879780))) (node (node (node (lf 9597722763) (lf 945866978798223434) (lf 9597722763) (lf 9597722763)) (node (lf 7852204083) (lf 7305757423382114566186) (lf 7852204083) (lf 7852204083)) (lf 2072817) (lf 756690502258327580)) (node (node (lf 117108525670533) (lf 6789068428839538032652) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227823600260169882) (lf 8117477220718175928376) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 2056431) (lf 13825065004)) (node (node (lf 1319067) (lf 81371645378580) (lf 1319067) (lf 1319067)) (lf 999912930287337614) (lf 3408193) (lf 74773166587912)) (node (node (lf 12349415590) (lf 115454224236580) (lf 12349415590) (lf 12349415590)) (lf 1794139) (lf 9663873040) (lf 115455096930340)))) (node (node (node (node (lf 1204359) (lf 6375899184) (lf 1204359) (lf 1204359)) (node (lf 33538393350181) (lf 945859281344233508) (lf 33538393350181) (lf 33538393350181)) (lf 105181121531399715726983196) (lf 1008885487811002384)) (node (node (lf 85771571798148) (lf 5460866824533992112136) (lf 85771571798148) (lf 85771571798148)) (node (lf 101717107957927) (lf 909830483788398640) (lf 101717107957927) (lf 101717107957927)) (lf 8389599349) (lf 8855419025868775440412)) (node (node (lf 6107144219) (lf 6936741460621285212172) (lf 6107144219) (lf 6107144219)) (node (lf 1564859) (lf 111056043720772) (lf 1564859) (lf 1564859)) (lf 17249050849) (lf 136351119769646)) (node (node (lf 6509830161) (lf 828743700665794580) (lf 6509830161) (lf 6509830161)) (lf 120410953392339) (lf 3293521) (lf 990868890211549196))) (node (node (node (lf 10000375941) (lf 105015709040696) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260750) (lf 7785283620) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1135030266232471708) (lf 92361929850904)) (node (node (lf 44533509398541) (lf 828737101985251336) (lf 44533509398541) (lf 44533509398541)) (node (lf 66524279136281) (lf 111058459639856) (lf 66524279136281) (lf 66524279136281)) (lf 17249018041) (lf 113260972589096)) (node (node (lf 86322065875085) (lf 8117396131735627300876) (lf 86322065875085) (lf 86322065875085)) (lf 12027736550504384708614) (lf 3522833) (lf 131955220676686)) (node (node (lf 100617059360903) (lf 891794097865015316) (lf 100617059360903) (lf 100617059360903)) (lf 64327672045589) (lf 3162467) (lf 1004411578487455764))) (node (node (node (lf 9740061023700435124228) (lf 122610311200836) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7583703057) (lf 909818389563260966) (lf 7583703057) (lf 7583703057)) (lf 15101304993) (lf 1080963973643681816)) (node (node (lf 14161191059) (lf 74773770403848) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648939) (lf 846777889579302968) (lf 103916399648939) (lf 103916399648939)) (lf 17249050845) (lf 1135002771930857516)) (node (node (lf 8117288054694580748428) (lf 990868890010124300) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 6241738821) (lf 3391789) (lf 8855446078252865290324)) (node (node (lf 57727112241161) (lf 828755793682972708) (lf 57727112241161) (lf 57727112241161)) (lf 118211661586583) (lf 3539321) (lf 122607492284452))) (node (node (node (lf 11476787339) (lf 122609103339594) (lf 11476787339) (lf 11476787339)) (node (lf 3422855189) (lf 846770196219133994) (lf 3422855189) (lf 3422855189)) (lf 7449960527) (lf 10469343260)) (node (node (lf 954848892909928580) (lf 747674506507878412) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094124061) (lf 945857084602859576) (lf 4094124061) (lf 4094124061)) (lf 2023615) (lf 16107044908)) (node (node (lf 1269911) (lf 828743699055116308) (lf 1269911) (lf 1269911)) (lf 7583965263) (lf 3522881) (lf 1004384090159480844)) (node (node (lf 12349415560) (lf 828760191729549348) (lf 12349415560) (lf 12349415560)) (lf 121510733373595) (lf 7822122127965194256400) (lf 6980100132)))) (node (node (node (node (lf 872488965) (lf 115455096930352) (lf 872488965) (lf 872488965)) (node (lf 11068316686594672508940) (lf 111055641018404) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 139103053766869) (lf 95667175669776)) (node (node (lf 9731956875) (lf 6789032397843495747592) (lf 9731956875) (lf 9731956875)) (node (lf 135802102669479) (lf 103361878130736) (lf 135802102669479) (lf 135802102669479)) (lf 8121147479) (lf 1008898681950535720)) (node (node (lf 12550643867) (lf 846753699786522636) (lf 12550643867) (lf 12550643867)) (node (lf 1441184869865881632) (lf 990907372917112900) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 3162371) (lf 9150593962542034059310)) (node (node (lf 15100813457) (lf 828743703081713684) (lf 15100813457) (lf 15100813457)) (lf 117661972979858) (lf 3277139) (lf 76973599350796))) (node (node (node (lf 4765048839) (lf 105015709433912) (lf 4765048839) (lf 4765048839)) (node (lf 26941189365777) (lf 828753594659766310) (lf 26941189365777) (lf 26941189365777)) (lf 778327) (lf 95660598984728)) (node (node (lf 88520417976457) (lf 74774575611912) (lf 88520417976457) (lf 88520417976457)) (node (lf 8120639513) (lf 7785283632) (lf 8120639513) (lf 8120639513)) (lf 8389615707) (lf 131952670539816)) (node (node (lf 121506572230797) (lf 7305757406889440149516) (lf 121506572230797) (lf 121506572230797)) (lf 14362927238) (lf 3490073) (lf 136353669906516)) (node (node (lf 100066833784966) (lf 990873288862040084) (lf 100066833784966) (lf 100066833784966)) (lf 121510330785941) (lf 3211625) (lf 122605479264276))) (node (node (node (lf 92918464454789) (lf 7785406532) (lf 92918464454789) (lf 92918464454789)) (node (lf 102266796662930) (lf 846770192460939306) (lf 102266796662930) (lf 102266796662930)) (lf 7047274535) (lf 15033171992)) (node (node (lf 14161240211) (lf 828737103596027912) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 846777892800528440) (lf 102816351084699) (lf 102816351084699)) (lf 1007735) (lf 1008906378532012076)) (node (node (lf 8117414157133615890572) (lf 828743699055018004) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 5436383245) (lf 3359031) (lf 9298240000213807661152)) (node (node (lf 31338833158153) (lf 909820588183601188) (lf 31338833158153) (lf 31338833158153)) (lf 16711950551) (lf 3416479) (lf 12818350116))) (node (node (node (lf 13624500363) (lf 122610311200848) (lf 13624500363) (lf 13624500363)) (node (lf 4094107669) (lf 990889780730806320) (lf 4094107669) (lf 4094107669)) (lf 16040714415) (lf 1134992876326191132)) (node (node (lf 5838675991) (lf 846753699786424332) (lf 5838675991) (lf 5838675991)) (node (lf 4094009373) (lf 103361878196284) (lf 4094009373) (lf 4094009373)) (lf 2105473) (lf 1080977167783411756)) (node (node (lf 1237135) (lf 945837291111579668) (lf 1237135) (lf 1237135)) (lf 62127843434513) (lf 3260741) (lf 1004393985764278284)) (node (node (lf 102816082649227) (lf 97861903990820) (lf 102816082649227) (lf 102816082649227)) (lf 9224371956382669815962) (lf 92368640737296) (lf 1004400584578973734)))) (node (node (node (node (lf 1409392645) (lf 860290894866645042) (lf 1409392645) (lf 1409392645)) (node (lf 11142328842871013457934) (lf 6979878948) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 123709890928797) (lf 116557896908816)) (node (node (lf 11745222795) (lf 6567707497755597504520) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 120952453627952) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16712130743) (lf 95668786282536)) (node (node (lf 12550627467) (lf 990868890009862156) (lf 12550627467) (lf 12550627467)) (node (lf 1441222253261226016) (lf 7785480260) (lf 1441222253261226016) (lf 1441222253261226016)) (lf 3285391) (lf 123157516910646)) (node (node (lf 10773096719422698307588) (lf 846758099175309332) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 51132995625029) (lf 3277149) (lf 122605478903828))) (node (node (node (lf 13355786375) (lf 122608163913788) (lf 13355786375) (lf 13355786375)) (node (lf 62125695688721) (lf 91266444820518) (lf 62125695688721) (lf 62125695688721)) (lf 1827031) (lf 123151745122328)) (node (node (lf 87970662170764) (lf 6936741458422261956616) (lf 87970662170764) (lf 87970662170764)) (node (lf 136901614297257) (lf 6936804531906789441586) (lf 136901614297257) (lf 136901614297257)) (lf 16846119099) (lf 8855364989270316662824)) (node (node (lf 121506840682645) (lf 846753703544717324) (lf 121506840682645) (lf 121506840682645)) (lf 120410416439435) (lf 3227941) (lf 131956025983066)) (node (node (lf 31338833174565) (lf 91262686642212) (lf 31338833174565) (lf 31338833174565)) (lf 65426781003847) (lf 3506545) (lf 105013293514772))) (node (node (node (lf 92368641532036) (lf 108864469893190) (lf 92368641532036) (lf 92368641532036)) (node (lf 102266796662930) (lf 6936777505910978658346) (lf 102266796662930) (lf 102266796662930)) (lf 1621357445551800360) (lf 1080977167783411736)) (node (node (lf 46731190542357) (lf 846751503716155400) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010609527555859234970) (lf 990893079265837112) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 2105591) (lf 954865381221548076)) (node (node (lf 221207) (lf 81369229459476) (lf 221207) (lf 221207)) (lf 100949364644900102929465358) (lf 3359035) (lf 105012487553032)) (node (node (lf 57728186064937) (lf 101158828245028) (lf 57728186064937) (lf 57728186064937)) (lf 136354475983060) (lf 16107044899) (lf 122608834625572))) (node (node (node (lf 3020136461) (lf 990907373118521426) (lf 3020136461) (lf 3020136461)) (node (lf 7852204053) (lf 891813885987192880) (lf 7852204053) (lf 7852204053)) (lf 62129454063665) (lf 8264979100320919928860)) (node (node (lf 12282159239) (lf 76972793561100) (lf 12282159239) (lf 12282159239)) (node (lf 8389107757) (lf 909830486607085628) (lf 8389107757) (lf 8389107757)) (lf 1056893) (lf 1008926169741606956)) (node (node (lf 1318945) (lf 6936777493816350752788) (lf 1318945) (lf 1318945)) (lf 62128917192721) (lf 3211591) (lf 1004406080392364044)) (node (node (lf 12483649674) (lf 101159633616932) (lf 12483649674) (lf 12483649674)) (lf 6241869853) (lf 8855193839290336739344) (lf 122606687518758))))) (node (node (node (node (node (lf 1138821) (lf 990885382885965866) (lf 1138821) (lf 1138821)) (node (lf 33538124898341) (lf 891816085010481188) (lf 33538124898341) (lf 33538124898341)) (lf 8389369941) (lf 9664036880)) (node (node (lf 79174300680324) (lf 120959097798748) (lf 79174300680324) (lf 79174300680324)) (node (lf 1499191) (lf 101162854842416) (lf 1499191) (lf 1499191)) (lf 7852679219) (lf 136349911810076)) (node (node (lf 10330428896601853558792) (lf 747674510937079820) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138551150198940) (lf 990895279094595644) (lf 138551150198940) (lf 138551150198940)) (lf 1056865) (lf 1135043453861691436)) (node (node (lf 270361) (lf 801722105317441556) (lf 270361) (lf 270361)) (lf 102158438002440724053245970) (lf 3211601) (lf 1004413776973873164))) (node (node (node (lf 4630814725) (lf 105015306682418) (lf 4630814725) (lf 4630814725)) (node (lf 131403384938639) (lf 111057654333476) (lf 131403384938639) (lf 131403384938639)) (lf 9298167940976811344028) (lf 138548129792016)) (node (node (lf 1187857) (lf 765686706262540296) (lf 1187857) (lf 1187857)) (node (lf 3825655849) (lf 111056043720752) (lf 3825655849) (lf 3825655849)) (lf 13872528070710259515448) (lf 100066832859176)) (node (node (lf 85837127663781805736280076) (lf 828739301813977100) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1459212463387459588) (lf 3326217) (lf 138550948364346)) (node (node (lf 100617059377319) (lf 990873288056537108) (lf 100617059377319) (lf 100617059377319)) (lf 64327135158293) (lf 3490145) (lf 105013293121556))) (node (node (node (lf 13356032135) (lf 14965932100) (lf 13356032135) (lf 13356032135)) (node (lf 3288670225) (lf 909818389160558630) (lf 3288670225) (lf 3288670225)) (lf 12987084341976450695200) (lf 1008901980485435416)) (node (node (lf 10134659219) (lf 909801896485978120) (lf 10134659219) (lf 10134659219)) (node (lf 16644513960) (lf 891810590539431986) (lf 16644513960) (lf 16644513960)) (lf 14020102025498824769596) (lf 1008901980485435436)) (node (node (lf 121508719730837) (lf 7748542315054057996300) (lf 121508719730837) (lf 121508719730837)) (lf 5436432453) (lf 3211559) (lf 138555109113976)) (node (node (lf 57727649128487) (lf 91264834125860) (lf 57727649128487) (lf 57727649128487)) (lf 16577650887) (lf 3424633) (lf 122606955348004))) (node (node (node (lf 10403029131) (lf 990902975072010314) (lf 10403029131) (lf 10403029131)) (node (lf 4094058533) (lf 7453331375972059414570) (lf 4094058533) (lf 4094058533)) (lf 2064624) (lf 92369446043676)) (node (node (lf 85771907383428) (lf 6936642381429482881036) (lf 85771907383428) (lf 85771907383428)) (node (lf 1548349) (lf 990893079265935416) (lf 1548349) (lf 1548349)) (lf 2056415) (lf 14227767340)) (node (node (lf 1319063) (lf 747678905225494548) (lf 1319063) (lf 1319063)) (lf 1071978770998050958) (lf 3440961) (lf 105012488208392)) (node (node (lf 11342758024) (lf 120952453464100) (lf 11342758024) (lf 11342758024)) (lf 104576584825608357357895706) (lf 954842291477086224) (lf 122609640030244)))) (node (node (node (node (lf 1204363) (lf 111057050353712) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 990895278289027108) (lf 26941055082509) (lf 26941055082509)) (lf 123709890978005) (lf 1080943082922672144)) (node (node (lf 3154255887) (lf 630578717038575624) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957911) (lf 103359462211632) (lf 101717107957911) (lf 101717107957911)) (lf 8121131093) (lf 8855446047466539712540)) (node (node (lf 6107389979) (lf 765688907835981836) (lf 6107389979) (lf 6107389979)) (node (lf 1564855) (lf 990902974870536260) (lf 1564855) (lf 1564855)) (lf 17249018097) (lf 138550143057966)) (node (node (lf 794657) (lf 7748461254658811691028) (lf 794657) (lf 794657)) (lf 120410819158163) (lf 3342673) (lf 1004423672578670604))) (node (node (node (lf 1105927) (lf 1004411580903374904) (lf 1105927) (lf 1105927)) (node (lf 1071961176664227982) (lf 990907372917112868) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1826911) (lf 11274616856)) (node (node (lf 44533509398537) (lf 846751500763168776) (lf 44533509398537) (lf 44533509398537)) (node (lf 466985) (lf 115454224498736) (lf 466985) (lf 466985)) (lf 140754200477880) (lf 116559507521576)) (node (node (lf 103914386186389) (lf 828739304229896204) (lf 103914386186389) (lf 103914386186389)) (lf 14362984647) (lf 3375385) (lf 136353267253326)) (node (node (lf 819750800968704134) (lf 81371645739028) (lf 819750800968704134) (lf 819750800968704134)) (lf 64327135043605) (lf 3195235) (lf 909808494965243924))) (node (node (node (lf 9740061028098481635332) (lf 6980100164) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 91882494582086001678942224) (lf 909818391173873702) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1153045214564941984) (lf 1116992771199516696)) (node (node (lf 12013723795) (lf 74774575710216) (lf 12013723795) (lf 12013723795)) (node (lf 138001394393267) (lf 7453331383668640809016) (lf 138001394393267) (lf 138001394393267)) (lf 17249050813) (lf 12214255660)) (node (node (lf 8117414157133615939732) (lf 76972793921548) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 5033730061) (lf 3457325) (lf 9298239993616737894484)) (node (node (lf 31339370061861) (lf 846770192460890148) (lf 31339370061861) (lf 31339370061861)) (lf 9076798001593970114710) (lf 3187075) (lf 105015708942372))) (node (node (node (lf 13624270987) (lf 111058459811914) (lf 13624270987) (lf 13624270987)) (node (lf 7852154917) (lf 846774590507466800) (lf 7852154917) (lf 7852154917)) (lf 7449731119) (lf 927827290380140572)) (node (node (lf 116558702747780) (lf 765688905285795852) (lf 116558702747780) (lf 116558702747780)) (node (lf 499757) (lf 909830483788464188) (lf 499757) (lf 499757)) (lf 1958111) (lf 16643981356)) (node (node (lf 1269903) (lf 846758097833033748) (lf 1269903) (lf 1269903)) (lf 5436465169) (lf 3547567) (lf 105012755988492)) (node (node (lf 1400875) (lf 846774590507466788) (lf 1400875) (lf 1400875)) (lf 138003407855819) (lf 756683905188560912) (lf 12818743332)))) (node (node (node (node (lf 1409359877) (lf 120952655151152) (lf 1409359877) (lf 1409359877)) (node (lf 11068316684945203691532) (lf 5369266212) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 121510733455517) (lf 8855220860888101011472)) (node (node (lf 9731956871) (lf 6936606350433440595976) (lf 9731956871) (lf 9731956871)) (node (lf 100617327796375) (lf 111055641018416) (lf 100617327796375) (lf 100617327796375)) (lf 8121147447) (lf 1080956277062205480)) (node (node (lf 14698127515) (lf 76970377740300) (lf 14698127515) (lf 14698127515)) (node (lf 1441222253529727024) (lf 115455700910148) (lf 1441222253529727024) (lf 1441222253529727024)) (lf 3187075) (lf 113261912113206)) (node (node (lf 123156108116112) (lf 846758098370002964) (lf 123156108116112) (lf 123156108116112)) (lf 119860996235410) (lf 3424599) (lf 122604942688268))) (node (node (node (lf 9597689991) (lf 103360468910140) (lf 9597689991) (lf 9597689991)) (node (lf 3288719401) (lf 846767993437683750) (lf 3288719401) (lf 3288719401)) (lf 778319) (lf 100059182366744)) (node (node (lf 720655664502898824) (lf 747672308155727880) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3825541145) (lf 990907372917112880) (lf 3825541145) (lf 3825541145)) (lf 8255135803) (lf 136350717116456)) (node (node (lf 121508719730843) (lf 7453331359479384997900) (lf 121508719730843) (lf 121508719730843)) (lf 117661570228358) (lf 3391773) (lf 138552693194836)) (node (node (lf 100067236438150) (lf 990873289667346452) (lf 100067236438150) (lf 100067236438150)) (lf 14832803989) (lf 3309929) (lf 945837291984273428))) (node (node (node (lf 79174032212100) (lf 14966227012) (lf 79174032212100) (lf 79174032212100)) (node (lf 12483739827) (lf 93463857463338) (lf 12483739827) (lf 12483739827)) (lf 6912794663) (lf 16107044888)) (node (node (lf 14161436819) (lf 828737105206640648) (lf 14161436819) (lf 14161436819)) (node (lf 138001260109995) (lf 909828284765208632) (lf 138001260109995) (lf 138001260109995)) (lf 974959) (lf 1116992771199516716)) (node (node (lf 270363) (lf 846758097832935444) (lf 270363) (lf 270363)) (lf 6241787917) (lf 3424567) (lf 12818571300)) (node (node (lf 57728185999397) (lf 93463857414180) (lf 57728185999397) (lf 57728185999397)) (lf 16711950549) (lf 3383707) (lf 6375899172))) (node (node (node (lf 1155085) (lf 6980100176) (lf 1155085) (lf 1155085)) (node (lf 7852236857) (lf 97864319909936) (lf 7852236857) (lf 7852236857)) (lf 131957436039342) (lf 95667980976156)) (node (node (lf 5838921751) (lf 76970377641996) (lf 5838921751) (lf 5838921751)) (node (lf 8389107757) (lf 891816085681651772) (lf 8389107757) (lf 8389107757)) (lf 8658067577) (lf 1135020364117164076)) (node (node (lf 1564815) (lf 990873288056373268) (lf 1564815) (lf 1564815)) (lf 7584096337) (lf 3293509) (lf 105012756086796)) (node (node (lf 102266259726474) (lf 97863514603556) (lf 102266259726474) (lf 102266259726474)) (lf 1810525) (lf 7600815242275805528080) (lf 1004403883113906214)))) (node (node (node (node (lf 2483134469) (lf 1004406082942500914) (lf 2483134469) (lf 2483134469)) (node (lf 11142328842871013425166) (lf 7785185316) (lf 11142328842871013425166) (lf 11142328842871013425166)) (lf 139103322218653) (lf 119856431841296)) (node (node (lf 13892706443) (lf 6789068426640514777096) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651826838) (lf 6979878960) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16577650871) (lf 7600842277067709333544)) (node (node (lf 14698111115) (lf 76972793659404) (lf 14698111115) (lf 14698111115)) (node (lf 565315) (lf 990902974870585418) (lf 565315) (lf 565315)) (lf 3350935) (lf 131953610063926)) (node (node (lf 1368103) (lf 8117414150532183326740) (lf 1368103) (lf 1368103)) (lf 64327672045651) (lf 3318163) (lf 81370236190740))) (node (node (node (lf 11208351879) (lf 108858027065412) (lf 11208351879) (lf 11208351879)) (node (lf 3288703017) (lf 91267250126886) (lf 3288703017) (lf 3288703017)) (lf 1827023) (lf 136347495268376)) (node (node (lf 87970662170760) (lf 801715503818473480) (lf 87970662170760) (lf 87970662170760)) (node (lf 12416630952) (lf 828760195756130354) (lf 12416630952) (lf 12416630952)) (lf 2072701) (lf 8855446054063609479208)) (node (node (lf 103914654638221) (lf 909804095509397516) (lf 103914654638221) (lf 103914654638221)) (lf 14631420107) (lf 3260709) (lf 131956428636256)) (node (node (lf 22542605918217) (lf 828753594659684388) (lf 22542605918217) (lf 22542605918217)) (lf 12618104422856248573974) (lf 3539313) (lf 81371645861908))) (node (node (node (lf 1138699) (lf 122608835002438) (lf 1138699) (lf 1138699)) (node (lf 4094107699) (lf 6936804527508742930474) (lf 4094107699) (lf 4094107699)) (lf 1621361843598311464) (lf 1080980466318344216)) (node (node (lf 5704458261) (lf 74773770665992) (lf 5704458261) (lf 5704458261)) (node (lf 9224227824150620029098) (lf 101162049634360) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 2105583) (lf 963872580610506796)) (node (node (lf 221199) (lf 945837291111481364) (lf 221199) (lf 221199)) (lf 131405532717255) (lf 3391803) (lf 74773166325768)) (node (node (lf 57727649128457) (lf 103358119936036) (lf 57727649128457) (lf 57727649128457)) (lf 16644751572) (lf 16107044931) (lf 111057050353700))) (node (node (node (lf 86321394720907) (lf 115455701016658) (lf 86321394720907) (lf 86321394720907)) (node (lf 4093943829) (lf 909828284765110320) (lf 4093943829) (lf 4093943829)) (lf 13577380161132323209264) (lf 8855274910680699322396)) (node (node (lf 14429642887) (lf 747674507178983436) (lf 14429642887) (lf 14429642887)) (node (lf 8389107741) (lf 945859281344397372) (lf 8389107741) (lf 8389107741)) (lf 8658034785) (lf 1080987063388209196)) (node (node (lf 2214830105) (lf 801722102096216084) (lf 2214830105) (lf 2214830105)) (lf 12396716473473078771728) (lf 3342663) (lf 76972189843468)) (node (node (lf 102266259726474) (lf 101160438923300) (lf 102266259726474) (lf 102266259726474)) (lf 6510321749) (lf 9150341744470226436112) (lf 105014769352746))))))
set_option maxRecDepth 524288 in
private def p18001 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbdc295435d923a245c1a6891886730ce4237835c97c3146c29d4bdf97be0d641a88a9697bf2a741a78aa897bb13941714bdb8a22113a487c20f121d2f662dc85648a57062c120807b0a552e962868ba497af112c5cb810897ab14340ca84d1089d2f4e0fe822897a3150c2bc43e7896e0ce41f34bcf86322e9c0844bcd897a0fd25e5c8fb121e080448d452b863614ac0584bc9813602fa5e3c0f102f52f1601d81b2978703d408443f3822e0fca2dec5bd09012f0609084bd07e52efe5d98bbd8ad6169c2254bbb8a0a0c6a5dcc09b017914ae295856a976f02641164ba5883e2e925dac54f0ad12ece283831a976302645d14baf96ae11225d6ca9d06aa24725d5c06b011516fe2b085be9753065422745318a6e14c22dec5bd08952e9e29a856a974b064c22745bd8b4e16f25d1c47304592e8623a822c973f11bc10f4b9d8a3a15d25c7c34f142d16be2dc85ae968b16e42d04aad839a27a24b8c56b0b4e2de2262c4b50989176e01b803902f514b605884810a5a16fa2ecc47106d1175e23884828bab13ec20284468ba70e8c4b845d188e608aa2e7c0d704b51726002800d01d9170e2dc84c68b8314cc08445bb80ee02ea2dac311171d16a61878aac81df0ab4077411f8876047a193c01b064d167e0b58b448adf0c842da456d8a12134a19dc32306751126218844886530c84194432d86420cb20d2c19b0349068e0cd81a2870f0c941c3432b86420caa1c1c32507050e2e192838a870b0c941c243e788660f9a1aec43706b915862b7856c8ab715bc2ad452d8ade14b229cc5a90a7114ae2d4852a8a6b16a429a45438ac2150a293c5610a4d16362cf858c8a9f16ec2a745978b92165a2dcc5d50ba5166e2ea859a8abf17542af454d8baa15322aec5d70ab915562eb85548b6316e42e0459d8b7216722c4c5c30b11154e2e185528b0f17442c345ad8b9e16b228ac5cf0a2916462e7859089b3176c26c45af8bb21362228c5af08a116b62d684508a3316c422840038a32000a28ac51500050efe21a83be87130c941c444478862111a221c43108851116218844496f3063c5bc4a1b861a286a074c43b01d128be1868a2e96ab141c5aa45c58622171259fc419167d08ae188822a84630c441184365887e0d921b1c43f06c50da621f836885370c3c14d429f861e0a7a150c30f05410b9618682e485bf0c3416f42dd861a0b721e7c43d079d0a76187829c87eb10ec1fa43f188760fc21f9c43b07e5113e21c844e968f0c3c5a34b9b88e6120a5ccc0bf007e06ca5cbc5a30a6717242994b95819a03b25c9c025171516662d485988aaf17242ab4b91876e01725c7c4f3044e05ea19bc047066d2e36050809d00212e2e18f832696f310c428384468d4f2de431782a90d4d2de615b8b78971312e420c84d297070c4404c85c4962b0e9c58a4b17875e0e9c58b411f823e02540bd4b23831e2e0a50dc4bb05bd25864b08a1912b20e8450d444b8862112a2e3c5c90b8d2c6e4db8b1b074a2c8a5c3c7c111060e9442b4b85954225e41d28ab8970710c4283844716ae0c6a170c30d05c12e06066839696ff097400881f5023a0b8a5bec03b03692dee0668394945f12ec1704961945e257c1ce8960945f0eac1d28a2e96f30a9c3254b778b6e14962cf852496eb00ac02c4aad853e03f402c4aa5954a2ab41ad8ab485c70c341714b73861a12ec1714b71822a05425b7c07503f908be188822e961f0d5c1aa834b161d225644a88c10156244a44ac0ad015e22522bbc59f0aed2db604c80bc96d713f418c40c1832a2d7205dc0c102d202ea5b4c09b01712d9e06b83988a47148c2b94b65851a2cf25b1c06b06812d8621e8b41002204440bd4b5f8ac615462eb85508a6f175429b4b5d813202fa046c9e3147606fc46440898112001c0464b5b80d60d0a1b3c43f014a0d9a5acc06b06892d5e2b585a78b52169a5aac18f06392d4e016857b00210b2625b810f05912d4621d830d097a13ca0aac0d704b1054e0a9816502a9148e2e88522969f07640cc4b4d8a2e15c25a5c1d3040206625a4c2d102f5020e05a8082968f127c080829c968b05a40b3822f09d60a7a2e2c473045d03be0798497051612a42aa85d70b8903a625c83f080bb03bc00480e880b70174002805a8b2b01d41a1457b8192031c0bd45458b2a15121b3c47506cd08b6188822c8a9310fc1b3451f8a3e152228bc5170af516562e785b28a3b14742ca45b588a60caa28dc51b0b6915f628d857c8a8f17442a34229862208a25a1c5cf0a8914a62dd8528968303ec07f801081f303f407c8010967f12e408b83f0967b011c0da4b3b8196096259cc05300aa0042354c2b3054a0abc354464f85660a94158864e966b059c0b6815095cb2cd456e834f15c92cd61a8835915ad2cbe0898117068927b60b4816f02a1067614682c2833306640ce425f84be27b45974923924623d4137893c93db2cd450982611585097e4f6827704be09cc4fc4b31966209dc13989ea966f138426d811505c12cd6132827b13dd2cce4ef826f14dd2cbe59789ed966609ac14089ec9667280c1338abe966327741408a86965f27ec55e826f15a92cb65948b2b8e7e0de43114b2986ee0db4395488d807e010c0bd401d805a03b200ac01d111a005400c88e0911b007444d801f1119007600b801d0046223a593c18f0631) (ReplayFast.packedGroup 6 0x10fc412482f88a611543fb8c6704f61ed2412c825066e1fd23fbc43d087e20bc19b87f68a8f05e4428845508a61ed4633854704de1fd22a3c851087a10fc19b845304de20920bcc43902f20a3459d452183c62df2273cb430a4105e60bc84390a8e31d4273454786b6151a273c0cb09ce05cc01680e702860b8c12d4c7586b608742a347b5887a10fc63a47b18286039a0bcc4ef02f208ba3b6c5270afd10e61ad876d0f6a10e43d5479383a61e4a21cc43b16b20d1c3d84425828a10e421d83b708491e060a3805c8a8f151c3c04c7b84b20b9263cc10518df2e9c18c435b98b20d6a636c0cb01cd318e00f820f03a606621adcc6d18de0edc631432b86b60caa43cc8790ae531de22a8031039a068a3c3c3b50f0d31d622a845318e71f1419b87dc98e30c941d1832692e3063c2838971063931be3d8834f0f5531b6632835906a2210a635c02b03c631a601d805898cf10f421f87fd066e217a632c869069e213243cc51b08b521b6065825a865700d422b832a90a3214462c886d068e21e2631c439087a0f6a630c43d087e315232ec3770cb9317e2e384a898bb10f421d8b6698b70a841614bd9887210f41f047e997b2130a122c5790a4e09141304787887a10ec3c345478a8e1df43cb82810ee51e1e06683928a8f31643c3878f08461db43cb82850ee508f622e823d009914b621c843d09460f82122c5730a3615e429385710a2e114c3f48547006611740268469048a06142964423876e108a62cc43b087e0cfa211c439087613442114c55807a0cc23c3c34d06b21e1a623c4fb098d2f7e25e812105c50d765ef835c9157011c19a489d806a068a44dc89d04de09c444d489d913a0a144554c31859a07f260bcbe103312e0625684f291170f8c443850f09e5221e1f1849b07b52176180825a8a8f114c019832a8a3f0a340da45198a3e1462001c547000520d61dd83da90670a3412c4829893e30c2076c02d01da1fbe007808a8f7b0fa45c047a18ede31043d041278302049a3d0c7bd0f420a1441447bd84de09b43de423d847a068a3e5c501094e0c742e6c5610b991dbe620876f0fa21f2c13587ee8f33140418e476f98821f2c3b7830d1066209c3cc483384e21fba413c1430605208e004800f010d206e0058086901300a462a4085801e0212400c17702d602f23d3c2850f4d1fa6229803308ba01341ba832a8f9f114c3c947c3809a2ddc22e479388fa1172165c23305951d8e229845c8a47006c5c58523009906be0d787c28ebb08e434842618066013a0d7cc41035e316c42941af98820c3c13087cb0f261f3c0d7875d00361fbc243827104d61e643e88763097e13443f483a9171615d42d88c4709251d8e18687628f2709943f74763860e051c0a187e906b21dba130c8011012099c13682610ec51d9e002800d01d506be0f181ae8ec71d8c0138c5910ba222c41d87bd106a114c61f81e30ece00cc60b8b8b073601740a38143110e0d643c94763837206bc0dc830f0ec60afc419476383a607643b14809988220a2400c02718823164137827b1036208c4138c3f0372202440085410a7615dc28d8b8b091e3112400cb4b0fe6200261fc30f187d316e3ea882184de208260bc30f0af215cc293851b009e117c15a84a3058620d2395cc170e560dbc3104c59861e0c4462bc047036d315602b800b01090ca6229832898a70fa45ac4c518782313e01e8334989b0aa436b47f3861a0c440fc47c38fe61f0a625c14500b91fee00780ea8fe731043f9826f0ff531260a2801c988f128c161432d88a600cc1964c4588a6117a5bdc3c116f5310e06680ea98830c341878256987f0b04270830f09da0afc25741af861e0c4401d81ae987b0bcc5b54c3b8aaa158a5e8cbd1033130e62888ba8877f125407a83be8933048425e83f08517025404b801081ef126407b828a986f07544f44c35986a30dc50081d1150930de0ef81d913b930d646088d703a622b22adc44b1866156c2d54b5380d22d4a616c2ad185930ce15680f3092e0a2a618c101079d30be24a84a6985b03cc61340d181aa03440bd4c2b82a22dc408981fc9853001c0058058984f13fc5ebc18917ad3096002800b0115308e0c382f309fa0ac418c4c21861a04540bd4c1f8826113a60ec11505c5306e26d8482976711d405283688f9308243e4455f93be24541048a54896f04ec2bd42cb83e20bac25b810f17660b2c2a5c55f0ac9087603481fa82b711ac17581f1042a152c2a785510ad208740ad8bba8e5f0dac3974be386022f8a60cc18f1765305e1b583790c351d261bb836b0e91305608a8a2e982715442b1831c982302840d6822e981f00c40d24c0788ea301a2acc1090a6a1562467c26f119d3036015805698170444071814c9813032c12a439987320ee2603c0a5045d30161b38b6f1741300e00680e69803124407089b68a6314c40914a29929a083c5144bfd834e08ac11484eb17f92ffe0d3822f17fb05d414f4ba1814a2e825edc19317b52fee2bd80ea97f300ac2ed8010968b2d142234bf782de02fa5fac5330ace0c725f9c19517712fc606580ea824f0c6c0938bef8a7215aa296c0910a592fb60d6825300212fae088811316712fa603f8be781022d825f2c111022600422cdc11902f5160e2cd858297c704545b9491d8222038c0a7452b88962e5c085446f89fa)) (q (ReplayFast.packedGroup 6 0x3cc664452f89e20aec38f80f30d820bd429786848c6b15540858cd28b970644639455582161bb229ac40505f22d5a085c2430216330a297c19117d202f2085c10b04863302144c6171955042e085822709be13ac02a86d708ee119c14484af03c62db2144c2430c6a18e40c386ef0a0a01245e386cf01e6125c36081090a5e14d42aa85cb051209ac2534bc78a0a02640ca804909ca137c0d3875509a6107c637866c8eab13c427782e70eaa2f1c4f94b6d832a2db45d28cbb01152ebe20d83de8daf0654278809b017a1b5c0458981974a119a085c2430215258e0d3896303c9042e660810b0b830ddc375410b844e0124282805309e2139426f84eb021612bc15e82a303c632b404c8ca5130218f42e082f318de0b9c3818cb90ce2134c05e842117d20f6a4c0c505184d042e08586ee92c733a46524635854618d40f2410b844e258c656809900a613c40858cb90ce202f45f483e08217026402a80490c7219b461681910d9e02f40d38cbb0215258e28280490c7230ec637422792c6089c66a89630dd9237e46f81df03a622c246fca2b03a2237a4b1c2270486330a44ec507175e2c9a2adc4ff0ab5089e113868f19ea07b40f381a7113a089c15189628a63036c29849639966328432b871f0e7e1a1407982ef01b62c9c4adcba718cd156e0c4855a91a326144b1489d8486089a364c98112b514c60bf85310209089e3768cc10dda33d40f3822703da0a8c65980bf03221bac468866d0d470bc465b46918c2e32ac44e415982b21a8c34882370d9133d666c8cad0dd933ce121865699e31d540bd4cef806632bc3b14ced8af6040a675c2d502f533262838bd698df061c06d82f118de041a36bc09b0dad309e23a8c910c720a8c02484eb184e1bbc15e8cc90d9d309e31c82a30092309c61680f50d9e33a437445c38b861592674c1e31052040415080d70b9e07d459c46d780ce01ac639874d06c918d636b86350c7e069c1554bd38a0e27ca36bc2bb0dad234637583710dca11d4656489d8c1e08e4364489b82020a7a34bc3b70f01115e0578606835b003402b415d88ae22720acc6a30d221a5a0abc89b114609b446841298252055c095410b89e213bc07c8c2102f62f4c08881ad0021041e0858159020d04960ae8124994f26d46538697048e183a114c333014208a2673cccf008e11d41994ce584861d0a511cb6d1445338e1f183e107620f3a670c1191671336e0148cdb0052327411441c383ba070c4e446c18a0227ca2fec2bb0d8117de2fe85f7179f0dc42fd46178486185a5bccb7911ae071c45c4b7983be07145214a2396f202f24f9c187179d256e511895b04e227ca347c2430d1d337e0358086936b090c4da4cdd8052331266dc09d010d33661218cd28d47090c3514cd78486335611f86b499a708cc3854cd182420b92351c23f04661a8a667c0470365331e45281c7116532f60218cc69977027465d4c7788aa31dc2a2845c916b226c45a4c338a02061c619472181ea03cc3904c2f891a30ba3aac16f197a08a23a6c04507920cd2347c2410c450f9e347874d07ce1d5230bc2410466185a4dac241047e17f22abc5330aae171c144810504e2129a4d4c9a9136a26e2666c4f7091a129a665c2e5060502160168084999303cc5eb4cc7852606d2662c0670266022a661c2490d25330612686069937001c64d4635847618d261dc2bb0ddd30ce6198c3b06311b5e11d82a90d96069c36b42ab855618da659c195018232ca65fc0af0a4532f6168807117a5317e62f85669963061c65845c1830e0c6465885670da6170265dc06904511b4e07a80f30da60f5436a4cb9832206543384691847609243484cb7831e32c265ac175016d32ce05f8b79813611da5abcb7916ae2c9a658c507177a2c9a657cb77009932b611d86c2810b050c04280e6995708ec1268602995305240444613849a184a653c24d049217ba652c0990451198e15982b10cc5328e24682b315a91b8e17982e90dc5328604c8c9f832202fa64ec069010d326e00580569933033c12c4c1d85c6307408e808a89cf006c0188c7709ce013264bc029010d32560c8814a99270bcc34d4c91807a0cca2bcc099032202da11ec0310ae215e42b98b430a4e146c11e4c8f80e207ea295c1890a5530062728c1a82b708ec0ad43e78816300219cc0930671043e08783e681df13fc0774b4f80322d3a5bdc3b316f5307e0c98c1e864f0c7c1934b278a0e2c9a2ecc09b0bb12cfe21d8b3e991b05940b780bc991708341008a6899130c14643c30b022a0b92642cc35039e07744594c8387d20d12640c02b01d531d620b8c748513125c1444c7f88262f6a63ec06900ca08b263ac38d07e3045c1f84c37808205ea565c1db03c230da563c191012e05ea4dac3a9075e26d20d1c4550345260e4c1826d050a2b224c1c9af04de260a4c0c98104de09b44d6498193020a14563498598ea2b2c142898498eb09bc13689b898e710fc04d817a98cf061c082482f80ea10641a247fd836e079a3fcc07307da0d123fac06903f91f160ca80bc8f630a1413887cc8eeb20bc21c835b0eea1f1401687fd04de0a043fa87f901961ec2417c7fd050a1f120bcc1790fed2096268830a8fef10f421f8c7282f3319c137828504f620940bc87f68f6b0c042694547905e151c229845518ce0a143da4825887a) (ReplayFast.packedGroup 6 0x70445b4a19943225641d38a1e8d3f08cc34f46a18d5a0dac359423b8d7e08ec3504b9994b22a4c10389e8972f20a41f040418b46059405f8c73008127de5ac89f68db3106c2274679844607ea001c0c50005014600c80508c2b185417a82ed0db1185633682eb0cf10aae30a82ab0c7d2dfe0c781870ca92ca6594873e936330ec31c49a793620e8c4d346e18a0a0c72240c5050901174e2e989748b7b2ef45aa45038a0616f233ec18f0a0e2efa338c6e10cfa0bac338447f8a0a11fa370c2f505da1b8227dca1b09f628ba314c18f030e06043144b6d854632da571c34f15c5173661e85cd1999235649580a911a92d2620d84d28257036c095429383da0a4c0f34b4584fe26ba225c18d08952c9e065853695f3035c1cb4ac98052015a20ec41d17b503be23e80ee958305441db814a8c6b18d432a4abf823a338255ec1e318b529461f08101058529165648267145928ce5058ac104de2c0a4fbc09b06c91a3620183f90d1927ce0b38cb4938f09a455f498395aa26241388abc8e3703d4079871a8b47059c2d1464581ea19123fec7fd0e7d1a9628085050e8504ae17886a517de04aa468c2f3194519fe17882e90cfd1ff611d87088f03019c032817a89df13c42778223044a33c23a3c4f109de07e42218b488083010419945ab80ce16aa391c07102f51c46096808a82cb05945fb46d79916282c10189d68d9b0644646814c888b0dac22245a1883a30e22ccc41b187110260b385a0851310045ab410588f20a2206ec2f501ba102408245578b3215aa27fc36b0e59125e1078924855b0ab40c484ff092e0bbc2b38b26892f03cc24b85568d4b0604178831882ff036c178810582fe041418c465181ba061c17c840b16d604162b3856b0a6614e4082464985be323c17044fb823a07ea092c4fb01b604922d1c175017d16860ba80bc888f2e5c2234125880a049229bc02d01cd04960bf84470b4616842998537020b0494082464784761b12322c18701b60bc463c4615857631322d7c2e90db1167e0d3859e8b5704d4045411f823e055a2c1c02900b112a624a84a88aab32140ed8c3482bb08cc0ae42398d8608e430345458dae1832261c117072d112624584c282bb090430a410b821611940ae444380da07ea0aec15d0886042c23982330e1d110e0ae86f086730ce4119823f0d490ce636682370d350bf63a3848f0e6d043e087858306710576224823302ba042c239864282bb1124119810b0e46110c61c8449097e11c423984df09d616ac0dc85af09460f5c25783d5057a0a8c19786490092078c17e864702ba0c2c3c081490aaa037c322415d95f22c24522815d0a8a3112323c2fd0922191638884fd01ea27ca2d7c10b0e46110c61c83f708e6170c38645ab88e61b4a262c5af0989110e224810b08e211cc26f84eb0b56191c3228443095e0a8c328464584660dac3224443889208cc08584490b5611cc22186468ca30bdc65b463586d619422d5c449021611cc26f84eb0c6a12bc15185ab04661c22324c0bb0ffa192438ac0050016064404545ab831213ec20084470b56158417b83188c6b112408584730c6a08cc38a850105ee061c15d83cf11a1258e119823f0d4118d6224810b046611cc17e86350e19234617b82bb16d5192605f80970ff918d624686348c8f08cc32343cf8ace15942e385b9079d131e15d8cb08887192420084fb088616842dc84c68eab0ec41fa46d3847e08cc34e438d87c20e341f1444991a211243aa86390882137c27586ef07ae12bc15182bd0da61b9c06f895b1845242e0e981bb11752346391810b089230e41fb86390b8713dc61182f3091a170a224c10b08e21db422448b585f219c2224c63908921baa3b6c6eb06d61b923aac10b08e61a4c11b86c28e931d243aa475d846e1b1a1c6c38d10511d5651581bb14a118d627b86348ea72f145cc46358802062431a474983a6071c4e341c583be07140e889c88e471d2408584730e4608cc30a47498e46181a1e7c48d079d1c8e120810b08e608e436144498a0e061c224412981ba04a2224c401089216ac2b08c228e4310641f946d784721b1a301c2cd03f1131e27f82fd091a1004263444b89fe112a2f8c0790cd917be36b85ef047e08dc30145ef8dae17bc11985f08daf091c120875c8cc704041504635968a311a30bc0db01be1a2a2aac965041e23aa297c04903cd13060d381e4823f077c0e8811e894f107c23e8477930a047e468811f1465107e4c18a2d12ba09c44fa432d80660cb43b6804c82af055c45a43cf898213542534227844e23cc100890a844f083c10289cc823f09c414289f68217047c0858cd70dd9047e08f810b0cad047e2aa810b044e137c2758241023e12bc0f183cf083e188c02a8b6d08cd107e2aa822708ee185c02a86d6879f13ac26f84af05460af4024873f0e3e0bbc0798bd2823f1554120810b0c46155408582270092139426f8635013214bc0ca8467023e198c1e78baf09a50f3e3a182e70a021b043aa81a70e41047e23a8c9109d6258c1e8841f032a11d4648809900aa014c024811f01e205b407d83cf0d821d0a20fc2bb05521c8a1e7c4e509be0b9c17582f509a62dfc20f82e10cfd047e27884ef09d60f3c0688b39023e0e5a297c6350aaa042c113847519220264029804909d60f844b1852f0ea61d2439182a9178f))) (q (q (ReplayFast.packedGroup 6 0x28922c5c34b06aa28522c4c4eb178a0a7a2c3cced02f51616544891506aa2a3a2bfc57d124e24ac1a389288afb15f456c834b15ad15f61aa8ae28a872564562826d135514c624e829c8a4f2f940a5448f801e001c07344358faa214c3d3830d061e3024410442d86ee1bca214c84d087e10a421d842d16c621a2216c34710e910a63c78c5918c90f3e27e82b3079e2daa209c4850711103631880db0cd10fd666780a518590e2e08b81930826053a1c2c68301b619521bfc36306121522095c2b102550cee1cd83e2861305bc1b083f482c706445b4416182422f32064c4710a91030e04d836880e701cc1a24063886e10cc0318463067501460c880bc804b0e140128051109e1f5c061877f101a10dc218847d18c602b42c440c3886e10c4064883709a205246548467014e11e41bf85850b22030c406897f09b614442168429061204843aa40c985021f5a061cc5301862122028c025109e0094425838506ae1f5c028880c818f050c59340518efe10dc219816102c610c423e81d3018e11843e784a5107e03243b280af06fe163c2c585270b3a0144140848f091a14c420640c788fa10dc21885b30b6e145c2c6832906fe20fc05780c90ec900961c2838b004a0d541a983470fd6219c3c6802716b610d443e80c716f60a143dd40c7804e216c5d98329043a15fc40385431696205a012c3550b0e0e2c1c287710e960e8c21a83830026006c01285930afa0ca41a3842f0eae1d7c3cd87db0fbe00f40a2806b16b6004406380828e97161c3b887e518a60d1c3ef458787160e141aa8347004e10d43ac84670b0e1d2c0448145050a1d423a5c027086a1e2c3c28c8307d2003c1d883968b0f11e40138435086e10c4053837f0b0a161c2c685170ae616dc1948b8b07360ebc3a5848f189611840e9879e8eb30d1c0138437086213443ac80a70ed611f40e9837f0b0e16342b985b71716123c230476b901e1dac013843518a620523acc027086a1d643c288650112208c20c8421072d1d663ac876b85021dea3accc5316b22cfc04447518f5e314c3db474b8f161dac5bd878287170e2c1c243b5876a1ef221ac3a30e950e2e1c583a907460d541a3843487170d541a98347071610d43a5cb8b173a0e0a21ac791110a21ac629887e870710cc21a848507050e2e01387ec8193313c648803d0eb20324564809b023701fc0c88be6819300a4648803d0e9a1d6421780c91096202405a838b0f02004408d834916b22102064c029189e0f044248c91007a1d343ac8433085e10c40418809013602d41c58549101a1e04238847d0022032408d87a90ea20e9c1e8874a871702d4639408380522d641b0806b07da020c0bd40c3890a10cc21a838b0706030c062839b18921ea23cac14517210e960348010870b31343df8433086a2154012835506a60d1c3ca888910de314c44080c5074a0e1428e857517150196032806b0a910ca621b843506513136626885498b703340084c4d86aa0d4c1a38795111221bc0168c4c8b130dfc2c4853c989b05145d5489d831e2272623c30f093a13ca61ec4730e2530ee03a8344985b011c1994c27893612ba4bfc10b0905223644681b692b32564142826f12fd17c603d85f0982b1bc424686ee93e30b4c0fe495992b209c44f84bf788e617145fb822a85fb0bf4248848d0e6902761a18595013a08b25fbc09d03f92e7e0f1805a971b12ec172409381262e7a5c2c471163b1444241483183223254268814c905b142c241477990621de41aa882c879b0f34022833483970ac463741bd970a06f40eb81cb13792c5e1798b1c865f22ac1178475065d27260088b8d007608ba4d4c9c9162e26a2521c1bb039e290a5f7c18b06352c7617487268d1f1a3c303824d0dd927264e48b1c977f0bbc5dec2f30de12e165428b8513b90c7662f831c8fd30bcc27e87e9184516f60c785bc97770b1c14e47138a1e120a11dc7130475296648f820914b12aae54f891f069e2aaa165c18f05952ab60a28aac8db3143436c472189721c8244dc49f11352c961808c14947b00a459241bd947a06f44f44ba78d1a1cfa5c2c1c114692c965d2808a95db0d641a9892a95c3002400680588da30d4c1a48a968d8b1b440d086c4953708fc2df4a3b8d6a0ddc35948b78e9222da518c6cf03421b0a084c109174e0c521afc35f19212386013802111c125161a6894491f323ec1a388f893932c941d289b892bf257c518896492bf0e8c1d7895e8ba72a6c2e98b8491ff247c0e088fe8dc31b84549498f86ae0d6454c48b793c62acc0e08a3a8dc3277c0e08a3688ff11fc3704713846e092438941c5838a22da485c8c1150a073451a48d78c5a0aec34c45bf8d5a1acc1b886b488ff16fc23f40b9813202e245dc69305ea199a240cbbb0b7e120245cca05069e2822459c8fd037e241a448c89103822262456c8fd039a23b2273c21b09cd07160e2890b198d22964c589950746263a0e4c1c9117222cc45281cb115922e645c81d7037a22ea45cc8b911ad072657081e1039207544e44ae195c226fc0e68a0095c307640df8a429173070445c44e7839a139a56dcadb075e0e945764adb95c20e9c56d4a31874a28c2556c02d076a2e5245bcaad119a22dc4544aad977a2ab44de4bbd83b206fc51e4baf919a075c4544a9b970a0e9c1d78a9a8fdf00243f748b783b2) (ReplayFast.packedGroup 6 0x62417f42538232094a41ac0270331209e23987508f6701a44f84025804a1eca409c025102520860128844902f009443b4815804a21ca402c02510091f8601287e08f1300943c4480f804a2182406c02510e11916012887a888b009442c43ff85761912095c18702550bfe1ff844482ff0ac40bf412585fe0492360c2bb0d810aa61548c32900f026c2a447ed9212081c47847df804a20e23edcb8d06051f5633183de87eb0fd4448888e8f5323d410289ce8f4f0804107890c8f1f12e4269425384a60b923c6c3c111551d7610e82dc8eaf11cc2c446d188aa070422f45bd8b7a1b445548347153916f65538ab1069a2a622d2cb33152914a6238871289c7040424f8ce289670e6c41a446f8a0e16f200ec01d0cd10246048846e8963309c1ed445189ca134a14fc49d053d112e25984b108a10ff61aa83a312950636572892c824f138c269410d821a0ff417a8126811f0de40c6844b00f61694294808e821f0dac08747558a1a106c5d4474f88420ee2345c41b07c1089e113866594a6277410489128a6b0ae429a454b869e2bf20b9c17309e5070e24e829a837b070c0de410f87f2043a289c4731639140e3ab8754892f0a540da43f5915a076445943a594ea2aec13789e6862711a4281424988e20d8a0eec54b05910166630875d062201643f2868b07ea1d740ee80590fca016c5c18b1d185a120c289850b1772064412488d70cc909263ae80590fca016c12483a517062cf46168513180a125c1638b47059a1d3c108831311e51d3e47a874b94160d54502468b8f4e324459e8c06892f1d7401e84970f1d17ee12085fa892f125c0ee88d70eba092459e80590fca0e946148513041a07f41518b4717da0b3401582790e95125e3ae8b3d0492125c5b2865c892f01643f2875d0622318459e87a7180213cc2858c2d0a2607741d28249168e3014166868b041a125a345c69b11a21a62339c67311a219040e5c1cb0ce919ce38084a78e0e14d43394427848e181a0eec75d00b21f941888c6103ba1e341fac50f180213ca1d2c5d107ea08b20eec75d049232446038ba1167a1e9c0808c2903fa129c3ae80591922144c5d08c2903fa0e940e981dd0d16109c479468b874a07740e980590eba32445d08c2903fa32442898c07167a016c6468c0105c20a344ff835513f90e9634583a514560d5450e468b8a260e9447e4513807a160a1d2c75d1922301c59e87a71742092461481fd02020e94253c2cd17750e960e781d30eba32445d08c07167a092402c8c2903fa109c0fe8b4704a60e943cd44279922301c5b2803d173e160c6468c0105c10f9e5758a2d04e62c0a124c8ab180e315202cc75d007a1e3c02d83e716ca00f402c802b0492129c35a426984d20a043aa426984d22594135895284d309a414189f887cf339c61688ab167a1d74188803d18c22e843d3858317e601640158ae10782119c5a383e707c6096c16b87df09e50fbe27983ef072d0b6e26684268493092416d4427899213ca1f3c509184d0b6e3ae87a9185a339c1fa805b18c22cf43d388ab020200f42c1805900560f0428983d3180a2e8418883e702f61f5416d8b810a610f9e5f981910e9e14c415184ad09e62d4425d842707ce1a2c4b081d313511d3e16b84f30a12119a345c74f0a6a1a2a289c7a911560f04616805b007a160c5f9805900562cf43d3875d1742339c1888c6107c61f6c32e82d709e6144c3efc4cd07711f6e3d488ab167a1d7432e87430f522cf41468c2d00b600f42c18bf30e7e1f6c15c87df03a61e463c889fc8fbf24bc1aa8ade8f371e6c56f47db8cae1c9417484c68f531d7401e878f980e0cca3aec05b192230a40fd8ccf0fda1f6c085875d088200f42c18bb90812120c0c884dd0a16164c35482c5044e1e3a3d3c49f189d1d7601e85830f4e0ccc5f989630eb91e9e01e858319222fcc3ef478f86721aa433282370cd614d4363478d8936313a0e1c78d03861e3a0e3cc29068506ee0e387a9069e201c0dd87a6900f241c0e988ec8fdb056428787e509051fae1f783b88fcb11c4648454392b2150a3edc7db02b11f7e4b186948fb7329c3ebc10b0ef51846239882c8b3708842cd81fc8bff17fc11f86108fab0a5c675462b8c2e038431547bf97ca06440bd80bd00fe03e23dec23f04861afa332c6950cca14d434d47bb83a6261235ecc0706850dce35e83730d7d1936152864c8f6f009c5e88b8a8f5f301c2ca464d856219321d2c03d00520e920e3c7af1386071c50e47af83a606ec52547a98f52074c0dd8a4e8f53289c0e389c48f4f071c47e479f813602541a1479b95d20d54497479191e60d544ff478f8f1a26fc0e38a008f1b074c521478b98fa022a3c2c4dd0f0713ac241477f83fa07e4036822e8ef702641174771813603223b5c6930c0e012c31c4663893e198a3b2ca7704da25e22a1c543143d17c62f886068ebf30ec5d083408eb316441c4475784de0a04142897c8eab1d54136827f15851d564d18267130d1d460d3822e8e97239c4b7820f12ad19861868826824f01f4093465d8202127c5a382a1034e0b1a32dc191029d08d60158c5a816302c4330836d0cb502c61b5865c811f08d404780b08e4709c44f541f783ee01b4391466995b6229232acaa112420d5455a459d95f220a22c9c2c7053d163e083858d830e2fd22c5c58b171e)) (q (ReplayFast.packedGroup 6 0x1a4014803b193a022c05a8be708762cdc28a8380839f06e40e781d306562b4c014803b0a3e2cdc0454327841a083c19384f9040609845fb81f512721af42ed4327864e083410780bb0a8e0c9c05d820d041e24e4101826100b22ecc2ca85db926e0d1c4994327841a083c49d82610406088427c85db104e0c9a2a3c1e30a8e24922edc1d30b2309042fa44f984061a3c04c859109f1166e12187328b23164413087f504061a3c04c8cd708ce166c0b280bf03da28bc0c885cd8fde20ca2cdc0690fea0c4405a8abf167210f40678a2e8b23080c347809909f20834107820319ae069c193454784f624f227cc10b045d139e27c8b028657074c0e888dc864f24f449182851676239a130c201041a080c5d087a714c62d6c533834714d108ce01387630b6e14942bb826101be0c9a10dc10b176d080e10d85cd046608742ed80770ede0574195820313b2229c00d86d303ce173410188a703be151c36b81650e22274c62b8041051a06443ae8614865733642e6821b115e08cc10e85db1422057405389cf09ce270403b876f0a8e1b5c2c88c2d18ae01043b8828d032227bc5d5802d12ae09c4509421b846608740ae86d70b9a01dc3b785470436080c4ec847d19b21b4c0dc81e31376115422e85b30a2e166c2ec89d316b60cac4ea459b8da6014c66c8029016602d410e87e50906136c60e8333066a18540328be6843708cc10e815d0dae17342ed85470546273c66c86d303c616444e087e50436120c28585110e1e2d5c384423382ba17342f3859b03f601b405e819105ea08cc33b459b8b9a166c2f3c7a90406084447745e1847e1a7a2edca05040627422e6c5db043a05742ed8201041a151c36b8a630da633642f081e70b9a315c1468a5d04de29b22f0c80300aa02cc029834714ce2d6c5d5852908760b0a2edc20d041e24ec3d386d3090224e42a3815d0176078c4808cd90ee2115410687a7041e120449b87930b66145c1958c9112691736100820d0dae29ac45e87cf14c916d601884550f85166e47a84811171151e2a3810b19b21c4c119859a8b6309f4509459b8c860aec38645918bb20d1c5ad8a088b0f143c4bf457b98020b8a2bac429010d151e2a3820d040608444e6821d11e5151e4fd8201041e297c10e89248a07140c39140db81b6037c07085e081b7179c06d85ec8a7709e413e89ea8a5b278c48d8213151d145606781028a070a143b24205979601dc10289e30412295a27cc285133913ce13f828112f1131608e8119002112de1de8c248927245c54c834b152d11ee64382de88bf140c42089568087010c01f817a88b70ebc5c5442d86da10b2224c83b04de20721cfc449073a26cc1d489a4873b0e741cf89aa8893269c4db404580e205ea00bc017008910fe00b8844887b005c2cd43ef802e0fba16dc01705b510ee00b87be8873005c2c3442f802e2fea0fbc01703ed020e00b80828853005c3c04425802e2232211c017188d0ef600b8ac68713005c4454387802e12da1c0c01718410df600b8b5281a3005c068435b802e2fe219bc0170bb5099e00b85b4847b005c2bd41f3802e13ca0bdc01702f506fe1518acb0aaa2eba0d1c4f70891043e356869d0d661aac08786b082f30df435d405f8a76146c3b1401784ce206c214869704ce0b9c21d801700be1fc43ce8bd9094621443f18547018a0e9c2e687d9172615c42ba85730b2216c428d8389070e124c22d83bd09f212d440d842f08f6131202fc05f050a10e202fc85100be074c40c405f86b621443e08381170e2e4c2b9851b0a8e14b422f4017870210f421f8017084a0cdc630877510a210e421181bf0a8e0a14011835b170e0c9c11e8818802f10ec19287f10b9a1f743fb879d18c20e9c06288510ec207340bc801700be15c419387d880bf066c28a805f0a8e066c5a185ad0a2a068c0f9821903f61f1a212c7ad050a217a211c769050a1d6a1adc857050a1eaa133c4230fe220f413f826710561f04065881b08520edc624835b0f2d108e2118424809f006401881bf009d10963e982850f4a206c214835b0f2a1df2211c81b08520a04141879d06b610943b94381903610a41c08787087509b600781fc84cf09b4133826b0fe109b612887a3084609b23f3c00518051e8e3d187d28f9b0edc64044239036108c21447b9855e0ac431747b18056039a3d1c7a3107a099c41547a384de0a0440f443b887610f41368b670f461ee22e6c485090e1f9c62e87cc831f063c24a85cc8f47220c14287e684db09b43e0879d04de1e8a136c7b1105609b43f8481b98b2206c4214179806200cc0bc484390860d4c431481b869a0d2442347eb800a206a387c70908021c3a1f5c3eb0fd514be15480f3033e14bc360485988222ea238ac7530e2a06ca42ac4011139214e0f2805a909f29cc55a826f13c52136478891104de2482425c8a9119e22fa424c97912d609bc4a84045808a30da422cbf90299120603a81fa88d311a412184809083284c13889ee907f1b4c12080990be920e61b38c2c86eb0dd45e747cf83a60064388c033015e32bc3e74389818a0e22033c0670e2120de27584df095d1d1e06f82b101ea256c18a45cd85661732102c2050402243a102c9d7040a23ea391c72313b504260c3810882e70b14354822682e305c40b9426985ce09a21ffc50107fd13be277874685ff) (q (ReplayFast.packedGroup 6 0x2522144c58702ad090e257849d036d08fe25e8cd0840310a4045415d80160a22090c02f02b9043e017815d0176055c11f819117922d6c000814918020fcc099816b0b4612dc05f812118720204017821d0bc2258c14581b3038a0804180810e84033004000897f060a143c12982c10d520dac1004121800208fc0998081005e087403f819102ae079c0f6819f035e010c008819f035e00bc0008c01084a0484120c253060908fe0008157046b1194185421b8a160c2a0c7c6170c56197a0b7c1910299055e0178cd88243000426584cf013b067c0d78295021607ca017c02f013a0484017809d0436329a090cbb10241014601f81b4800b002c002404d8a12108a017c18f0c22000404e8ca7013200bc18187f500a100be04e8ca70132042c1178001031e132c267831103e6029c2688245059a07d4180816f0946127415f8b7d167a06d42aa802f184a1f9c23b801502ae1b240268b77188905be11f809d194e0264117831103e6029c0b78c11053205ec0ca87bd194e00041738241055a02ec02c8235176603a454d824314510ab63f785368483150c20f835306ee18c42fe8b5682df2df459e81b5094230943f383bb08ee00540b78156831f08fc04e8001048a0c2c18281f508ce03e4166809d05a6119c2398b1d013a17ec5cd850f055a197412085f9031e17fa07cc311013206445c1817b008606d407c808108110ab612085e30bfe0ab42f9424384861a32169c2410c010b461d5839e82330e7c1d78b1a813b027408c85d1034e0b442908ba3007e2ec45648227187a193a168c09d023217440d381ed041b30f41614119813a18441064005800a0462106c001060a0b34170809d08e608342e281e502ea0c64241420d80020c1416982cd041a0b8404e8479037206a4564805700560cec1cd82d109460caa168c1a705a10cee2398b1d08e60c441c442d180020b9c12082d0841b026404e800106160b840c88055060a07d41068513187a0f82195c4770a8611842db857717162e4c470432789620f8a18cc4dd0a1e2af2170c00103ce07b40d3809d058611cc1888465060a0b4c0bb42d18bca18942978618845703441ca420f841a0f820efc055011505be19686c881ef1dfc115409d8d1e05bc0ef804906220004173809900aa014c67982d103ca042c0cf81a7176e091407b8467099e1344613871b05622f4c1078bf3032a0f5c04e84390b362b9406f88e481ef00045db824519e60264024831118fa02d43fa837d02f60834166841f08ee03c423e871f0e7219340c3855901ed0b460f187d6841f090c39f416f8d1e042c0ef877b034e14840b7864f19ca083c24682d1021600042658311099e07cc2688bb7048a12841e180e9187615fa168c2430e8905be085877b0132069c0ef819f00a62edc1888001016a1fd41be82cd00020b9c6728477083e11f40b7871e8513003c081420f9262083c501420193fe080453041df83be1a3a106c31103fa2d0410641cf870e04ec09781ce848b0b4410bc07103f90836168817a83bf02ec085868f03ce069c0f6831100022edc3d981de81df03bc2ad42038996133c0f941df858605de25584ad03e505be154865682d705ac0bb80be829f2afc171414180fa01ec2f5412b959a2b3c1a38ad0815324e405680a911b5048611f8590823300344e440c58a0e04aa000c20d040600043eb8cdb0002080c0f380c502421712062c00104061f5c4da401382de05a40a74001841a080c000801308e631f464b8bb1016a08ca009c001041a080c0858c7d192e31f401489c9062202d45db87f5087a04640678a2f08cd00061068001040605042398c7d002622bc5028a0b1422006c0ef8711140e30b41b38b5906a60a241f28a0f005a314c5098957141a0ebc5c580c5173a104a009c001041a050410184730906144426d84f518fa184403b8211194208fc1448005002600b410b8bb30e56285c4588a2b14422574122845b1459085e2398311066a30b41b3854716b1084617b82f50d11050610680770002080c0858141115e282c50880af03be11f431186b501322edc06080bf03da07bc39f817d0546085c2838bb506310506347820d0406042c63e82890102084209ac141026a05ea144c0871942022a130c0990622020408a8b2507022fb40218b410a2908ce2398c7d0052272418887f5087a04640678c1b05c108461218210841b000410682ef11e9084617a8684841b0004108874a839f040c0bd4121847e20fa000c261064e1fd410184f908e6120c26e84db0a1e00045c185c502de05d41708c9d0052079c411859304b1000627c820308e6120c130832700d21fd410683110442073c195812111ba2bcc5808b09003208cc5ac83e506a62c1c6298b05074612145c58cbf0ae200043ac423396022bcc1a38afa8243184418887f508e6120c110832b00d21444287812115e2236457a80af046602fc0c8808b005a0a144cb42338c4a188431384a50511048630883110fea11cc2418221065601a40e785110a1e136c23c802702422ecc1198165017e0cec1704233993a1cac01688db15ee08cc4ce4121804e184418887f508e6120c110832b00d2073c288850f09b611e441c8b5902420b8419785db017e0cee0c887ef06762e2c2b988330a3607b423088d10d71176e28884db0112151e63a83888a3f2b5414289888657) (ReplayFast.packedGroup 6 0xce424886c483c3078415481a083c306e407982a7057e143c2b48c390a26307c0d881e10322162e0a48bb9017a02541a0857e8ad303cc1538590855303cc2c582a7856e0a9c31b41a181e618f438086d50552067c0d08b830d8d157e2af85691139164637580f30b1715c45ab457385e219b22a3c6eb0d861b3c3728b550342151a2b8c4010de115a61b5863a8abf1004320455b916a1c0a2acc50109fa1c1a2aac36b08021bda2a7c2f305e219d20f0ca31148107562a781e11422075446e41e183ae0784457454f95a627ec0ec88d2862f140418b454796be024a2a1c6390de21bac092866c8a6f1f6c185452d8d8618e437282af030e024c5af831487b3127c1ec452185720adc31f44f18c721ba411986e688b732dc37544398cc6333c414437d8de218e433686510dcd0a264b886ea8467061c3a3414f856e0ae432c40f996222c3c4a140f388ca0a240a780f3043a0bbc5c1828901f2000423c80a713be0df417f40f3829e03e4079800108f2029c5d88b9905de277c46182ff0032333c23b8a36829f08cc21c8289180200a407c8c1d029d10e6144823301f22ec4600802901e614840008a550dc21a740f88c1d0d5508ce14480b501f208741198b8285130bbc07c80011512084c0008355122905ae2c584f111ed03e622d80f90a1e2e6c14482e701e605ac0b285a309061c540e282e1096e11c41998c3908710a26144845a89f31e14257445b88b602ea1a4c35706920d4c49f445b81f2143c241847101e62e6c0008c2903f60d0c18c8204887303cc00085d90d4210e20dfc1bf186903e622d84f9032a144c61c84d1061e03e4079800101762f243a9804116b6071435686b70d721234552452181e61c5227cc4f901f203cc28ac1bf058e30d227cc0f305ce000423286b90d661004591445b81e60b1435480f9000211e405388c1150a277400c845b08ee29f459e8a3489e3162c47c44ef95da2b9c1aa892c89c703d436044a194f629fc1a68a8282e724844f5820914b503e614480f9081211cc0798bc509d630a40fd84a081f3120c2858409191a1e140798c2902e6164c5e280f9061505ce079817316fa2e0c0fd44bd91fe23c2144c0b501e60a2401480771852160c045833702861e82258c9e1154209bc53844a5861a05ea250c59302e5121627183e088b7006422d4477839a16d222dc1d919dd10f66508714887319f43594413856618ca1f2ca931186073451b42ff93be2a4c46181d905fd0a5e4ef8a9303b2230a0a7c2f705d61c9a079c2ef029e079c14b80f3014e11e40dc800113be0bfc1bec001185a11c45e480650322022c016837c85ff277c54988c31516006467742978176053e0798001029e0bfc2948b5b052d0bfe079820b05fe078c5c184810426000418c43bb93be0df654a828512dd0bfe0a7820f906e1c4a0a7c05500a603cc000820f0166300417f81e3170608740a782c3061e0df21c4c0b3016a17643b88c4f17d22eaa17fc20f180202cc05a805500a603cc00081e5033e06bc119814f05fe0df621d8bab0c2a090217fcbb1036d08ce119821c852f0bbc120ca8f15120d1c5464207800227741038a52842300044f1820714ad083e02a805301e60004400820b041e084c12081e317061204221843b08ca084448a834b1519090607982130416083c08481e5034e120422187710f8a0e22109c0010a59083e161820e8417000412082970426082c4e5429780021fb2107c0f3041d0906000855e841f193c084c00114f2244c10989dc81e7083c079852916b60df2079c0bb052e083c02485290e26081441b82a3057a0004079830b0322090405e40f385ce134461c863516fe0c54084856b0e3603cc2d383d30e2e1c7417f8718852f083c287800108122e6c38984ef0902064418584d10b79086e24d8102841f0a5c10d820f176207b40f381650b46300423283ab833e06bc25b81b7051a32221bec00106570b842de429780aa086c662820f052e02cc05a805305c230e41be848309c20caa1bec2e1187202cc05a84f114a205ea14bc0b3016a015402981e5033e06bc662817b033e06bc6008bb1036e10ec14b8cca85c30524412421b8176083c000820504361f14120c79f0631086e12084711772120c0c8821a8483090410782c308120df402a805307c2127c232830b05c210ea120cc01191a083c1be8055176207941d587c518720654212828b09a209021d5c1e5041e2ec41be8395000219941c48204872b015402985d90136315c232843b06150e2631a82bb0e5e1d021bec0010ffe1f243bb431989260d541a38918841f0b9c00081ef063201dc10e82150a26153c2b4820f06fa0a8c04c82e7000202fc0be831486fb0c6410e851303da083e10e809900d2015405a820e863302ec1be81e31706180c20482c306321e0c150437d81760df404c8611017a0644185437d80a607943018409036e1e1414e433b8132209c161429385260b0a0abc0b502ad0b4e0a182ac851333740b24157816608f459c4067805a019a017c3e11136193a000c001005e1b4a090c0291936021a087c7e71819000609082890216043c029815700020b4c05a80b309061384288832b8a160f845f4830a85a7042c0ab882d00020c2c144810f00aa055c1698191177213742888409017a0b861f18191051632446718c0a85a725fc0ab42c1868e))))) (q (q (q (ReplayFast.packedGroup 6 0x6ee14189ea803f1ee400f4189856218b2002c10b000a056200fc57f072a0b4402d8801191a10240dd801f031215fa0ddcae106b6016a0c4c1890f8a02640ac4189857e06ec51d416b84d60a044fa4107820e0624223401f858e128c15f8001083e0a343a4816b056e0bfc00f8c170da10bfe58982ff164106ee0dd816b051a1eea1adcb75077a1ec20d0cc6b06b60a82092c3730e6e1cc4329812505e60684340443b87fa278a209ccbd04cd101615782b108250d6e015835b18d90ff64b982851569072e0e588488047008c24043cf92362a9c1a88ab087572b94493401f804e007a1baca9f123e0d5455942ff869e253a15bc2ff120a0d3c52640b181620adc2df40239766165200fc01f004623a2038c11500e10dce62885d286b706441ad41c183822a7a0bcc5f706e617dc1ba817884e329cc55a827112e5070651c81c113c10e56020805a871321e45c5414b82ce052a1bec36d08d10d5e177854e821b0004086421580020852127c001049d060e0c185d48693143442c433b868e0ff219cc041144507360e68c76863325b44ee8285150d08264a889690412238a17fca49148e0d2c48142d18632124c553834f123509fe13f8281132902761a4809c85830e841688b188557002c0d942a793fe1edc56c42a58562196207cc4ef01f20d5c4934253854a0ac4325424181a605ea079c09d01e50476007811d18f507fe28784ae835f199c35186b283432d5c1fb86cc82fb2de4485411994f60d5448940f989de2b72079c94d163e0d3c588407180e207fa078cb1b02322c541cf409d81f22c3c160404188ca0102049c50b09f101060498b83008203cc078809d0556069c46b409d81262e0c02080f3013a069c349409d8126144c079817d0eda02720bec0f10126144c1f083e318022e0c5d880f30ee2176461d8b3d18ea05f2049c253012607b4078809301e601240d0851112fe18e4377855905762a1c4ee82850b1d06860d082b101e203cc159863e834303c4049804101e606844ff8ad907c60e6c3db41a184a6068402a8049048206ac078819f035e024c079876d013611c41ca843b090613d433942538342094c144c7150175094e5e281a08483068404981b103da06840d88053036d068604981e501e20104079862d0d36090434c40f18a1e024c27c409d84a61baa049c0f1033e06bc15180f30342078c05d81650b4602742858611090612dc0858471036e0af431c86c30dca1bbc0c380930a02304a04ec0f1034230040f185a302ca02ec0cf81af01e611e40538289032a144c2888bc900860874212809d06660eac5de82fe851306841448c3d06750a2607881a103c602ec6008165054603cc10e82a7033a0b942a1819117920a22153c0f103c605940cf81af054603cc15e82a708490a261c48339030e0a2219cc6ef0dc6131c2aa8b5685d31c8437e42538de22ef442a41cb81b2140a0bec6390dde1b3c2a7852e81e303c40f381a081e303c40be81950322094c19c846500920a8c0798289039618e2144c701046e1c0a0e5c559094e08dc0e5425380920a8c07982890a16120c238825285130a8c079854284a71db414440f188ca03c2120c187046f0bcc1e740f1846e0ce415180f306fa014c02a824101e230e41fb86390dde170c37840f186661e1460080f30eda0e24375855900922e0c079852b17ae036407880f50542101404a828b03f6094c06b830510520aa417486de880b0c3c05e843b04010e26320863d05e6157a120c24117710df61638339808203cc15e8692851318e43678bc70dd508de11b82c2848301540298471090613841c441bd837a117211bcb830342015407985290e26042c11b821d16b616f42d582e10af616bc1204237894602f4079810b008211e43cf816b1556124c23081bd97c220d20d0c0f300821a4a046c0430365010614481bd0a1608dc0d0830f0372168c19c84eb08e602340ca88590b321d4c02083df0b3a0a82046c1b9051202ec0de833901e6042c239850b0bae1c540464289846e06840dc828900520ce42758473178a124219cc82d03790a2611b81b9034206f428584090672120a0dec237034206e40de84eb08e60df414481950b461d4c2c94289846e0df40de80f30216148405d81b901e6071421e86f10dd60a24202866c86fb08dc0de8473037206842758bc506fa00a4248c2c70b510df60de81b9034208dc2048339858e1d5a162c07f01020042154c4e7141506f611b81bd037214520dec0f3046e14840dc8b1d037a2f146348099005202f4153c1910a8506f60dc8237058e06f211bc4650a1e03cc241810b054e08dc1ea83d7177a13c2153c50f090611c4079810b173606e405d81c5033e10f42b9852c846f143c241847101e62e6c0dc8bc50eda22da046c76d0119078607f8be8834306e411b82c5034206e430881e0846f06e424881b9057e06f20d0c1b905520b140d0851303c306c40de41a183720aa416281e101e60a9c0d08535046e06e41be8b82846f08dc0dc83388a6b068407982a70ae225c21becb7d18690ce619c86cb0a6a19aa0d0c2a903c203cc2ad81a08553078407982a705520f5c1be42a983720aa4248c50f173606c2154cb830a1e03cc1538483021611c42a341e183c203cc5de41e1832203cc15381b9057e078461c85130a22168460f81b10b1606e453c8a4115aa) (ReplayFast.packedGroup 6 0x3ba176c29509560b0a16ac66302020b540bd42eb87a22be2077c0410d9e1bbc375863901de1bb210ac67f05d6085433842eb85da0bd4175867a878b01041de422b878a08aa0d2c455034913d600084f4831b00040c6815889f700040c6841e842f085c10544f98cce1a1c22c868488bb1174357437380820dca0c0c6670d5a1ad445d81810d2513d632386fa8023011c00844f18a6e0b72176c66f05da1b6a16ac2d5056d13be34283770d05139e4618a3700622a2429188c2885b01045b483bc86fb12640fe410d8d06043439d418d885a063437f418183020df226eca5913d1131e08587510d2112f60d38c06896f042c348831103e512c60ce81ca8643208c07541c9811200b40e4431f863e0c8458540eb805a03aa104c001041112be25b87ea894f14345a4438f882e0e3a130c07f04c11296309870484bf09cc636825e89272f940a8411384ca044c56040e381ca038c008431384b20c4c12b441180f218221f3c10b01ee1a42118c4fb03f106f60de81f282db05b4118424d8c1a093437f421184222a3a1d5c07302ba0d1217fc469147d034e12c825701a62dca13fc50d08221e3a13bc7af09010896112844280e701cc1d5834484eb09d41bb83790c1d09d6306837b0dfd09ce13f827304ea16c44ab427584ee09d44b2427f85fe09fc501828312a90d6e1ad83e704ee09ec505436585b603a21adc3e706b627fa13ec27d06c909ce13c827304f6268a056c0ad130509f613e897904ea2a5213ec27704fa25ba1b2ca79150e0a0c4b64335866a0d92248c2bd03ce088c0db4477888e0562234c967050a26f21d3cab712ee0e9c55d446388c62a32230c7d50585117e1d98b96859f09640eb42a586b212c20d6c13b025e0cda004c0090359097614882cf03e5071e15281c70746097457f445d8e66116439a445188322d621cfc2d106ea10441a2433183ce0b1a197c50d175108a65d0822881430cbc05080a5066108a6616822887330f441cc40ab82720e7a054c0a9015511265478281956a0a044f1411f838a0a3408f81ca888f2cac1bd83770c410a961528af4887b01740eb440d833a075a1f5c1310b910ef6594837709fd0e261468256835f28ec0d7437586ea2eb45584375931e245c1a9891a86e3079c15e84248473237c4f18ab303b22322037c06f068505c61478291047205c40bd42f98e8a0be4342433b82aa2cec1dc403f807e0da216cc15910da05aa16bc369013e0d12159c4df08a1049e26e812684bb0d541a3825c855311243e842a58a9624f20b5c16b146509b61ea82c6826304f4098817a84cb001c3fd426386f6187212ec33b128d08e60bd82d9056d081e2ab83be839b194c357804b0c3905ae0b58a44820f041c12c415985520564516828312b9072609c8574837b0b5c136825c81231b9c30e873701221ca20bec3710d2502b6056827d04ca25f2056c9a304c62b0a054c0a9015a02bc44b4141800208e206fc615122902ae48a8a8f0156230a022c06d008900be0f587b9005d021653d891306b22a0a017c1eb005d01ee5b98615124900be01781c900820dd42fa402f839200bc28880410112307c5d28bdb16b232a409581e902f9013e0a085f0805f013c2c3802e809f00bc287804f093a12ba027c1eb005e128c0208479037e1a9c5428a7b118228d40de89dd00361b4422a81cd08ee16dc1c4821900f61494489804f043a037c103896d010a29e20bec2ef1925023e15982a4805f00bc0f5817d0d2605f40f5804108f200044608a35150a17d435986b7011e07320deca7b146a2a144ee845503790eae037817a84d709ac141897a873f038c096801700210e3e1c783f08387070c353439580fa01ec2f64393828a0222160cb3104d20b0454a4375912a2354540437180fa01ec2f4423188ea08c21b5c5f506f21aca1afc041011108c6052823086b70a04568431980022a02189c0d305c50bfe28f89fa858309ec4ef42b7819e096a0c4c2af031109a65988a7881f303e42778ad884830edc5d4423b86ee10043a2415985022d12079c95f1431027604e80f302b20bfa10ac3710625075e134845e838f2bbc578834b126505b661d836682b30d644a2414b80fa085200fc16d0295001602d8005062201040ac8005061e007c353880a803f30fc002c05b0082007c05a8583066e00a461480050b56022c59785bc838301043eb8158837720dc5db41a1837625420c6c36b0de9033e067824081e303c41cf83ad05810496572818d07560d3449441198d261bbc22c86ec820f034c06784a504ad02c615b831880b31424257401f872a02c402c801f02b22ecc0e340b180b6007c3cf80bd032202c448d898f1562278c5c883fc8163007c02d835b020e046402c805b081204941ca80b11766030c11d858906ee1932058c107072a02c2083c11900b6049400f8395009203e41fb87910f3e1f1405e81910f3611f40e986310d7e103428381068233016c092801f072a04641ba81a10f3e075c3e28a3a834323c41aa89e0824b007c1ca81c7024a01645d98158824b016c00f82bf058e12ac0e38409191a30a457081a1068a0d6c1ca812517662f140e08a3a824b0b1c02d82bf061e0a8c1af817707d612e409241c1897a0d540e0437382162edc0ac435b8f3e1f120d0c30f03410d461f4839285ff25041a88b0c856f14ec4a8827b12f1)) (q (ReplayFast.packedGroup 6 0x10430e851f06de2e14394425b91921ccc12d80bb04c5096e23388c9118a0d4c1a388cb118e0b845ac827f0e62147c1bb80410e65091e10f8574848b06e400281c4847f23141aa88c88107007c044405f82161a3c5db80ee8093265c024899f06a62672024c95712de2684024847d133901264d0899712de017c4cc823f043e01244508997133a0d1c4cd8b5b0e9a020a024c04912de00044ce80af0c0e087c12d81ce84330864077423f91ce0d544ce4231856a30ba117c395082219b2111c58d18cd087e1178435044601dc10f422f862203ba111c77706aa204210fc2a90f41043610f8465057a0f5c0868421071201a4223868f151d043615e8509054604342698389097601a412b8089061904361fb841509fe000418389710219087e1eb81e3057a142411182a3043e0fdc5c884ff0002068210fc4d3056612ec10f422383c60af40a084210566087e12b80f701de1692007c3c107620d440078c82842b1abc123861c83eb17d41b786ac83bf0f9427341cf803e0dca0e4c46b043d070600084270d25055e1548156831b13b40c641b5855207220d7c2bd00090606191831e803f010400f4177892207b2055c02d015505c625e82c282df0dec1b7872c828312ec21083010ad904d61ea873881df05040208cf481730104395407185d62d9a034c067057d007e233801f032a01c42968071003e0264188825b0f8a01a451e401f88ce007c05c8071062202ec08587f5097603bc0338177058d03be05c800101de103434940ef83da007e23380b9000201c40028099021608bc135801f00aa03bc08080230f16140c11f809c81df001404c810b045e09ac0d3819f00b203ba080c3c7014102e6038801f08ce02e43fa806903be12ec0808c25026a088c0da804d0f720b1c20681ae826b301c0e2818082030c4412d40b980e2007c31480b903ea30141e2821506062a3a05cc0bb00e20b3c646846701320c4405c8475176612f4603851506e231441e3836481730d0c16840b7952224541ac8a8880e3119c0388481043a0272038c01f00e22e4426882310902087405b80050172078c13940b9861e108c14882db02160b4205bc21d017501c60fd800f09a20964118401f8322119c00f821d00e207ec0fc883106022dc41db8264803f119c3f98ba5003e02dc264842101720b6c02683d8817302645d2819104460b541ed40b7803e026423387f3174a064409a84cb048a0c040bd87f502020f8402680b7000a0af441b401f88ce007c05c813506020afc3538b6f03fa002c0da81c1094104d604c8467032230ac15987f504c208ba05cc0b903221fd4130830105661dea05cc0990fe6064405c8c2b02e20154029817b02de073c21783cb07a6080c16182230845007e04c84670fe62e940c884d1084204d412d805500a62fac1ed817b17d22d84089801e826b119c26880990fe6143c3fa8081026a16ac64c8a2e8a1f00142bc44e98a1a0b6c22741eb90a607aa22bc1c503ce1a4a0e9c1d309d226ba1b0c4671046217404441d392f200040e988a30082115c4d741d3935601040e989ad007a0d8456488ea83a725944d589b908f225e402fc0270002074c02f819889d326e41dd897886c30d544d7408386c204d404144e19592202401b803902690c7619f82d0861b013c30a892285bb042c1ba41ff80121f32028c175053a0142043c089076e021c5d28bdb08cd021e0168087076e32740a181ff17c60acc032872b05b107fe016808700d60aa40e48175193a050c23380c90e5607fc16e82d883ff0aa40e48175005a021c035846701921cac3a681390286117c24e81ff063a05aa121c50f04850aa63ca866109c213a42698c41061a2c5c15445358fd63032297c423005d0ba65d282e88a5b026415642dd822a2cec16e452b81422eca292c067058d096e03381ec820f033c12d8107098a2f72290c4c516e501160ae80448a0312ac1ef44298522096218ec429051e2cea15cc5010572091c18e40918c3a1ca41b780908a3f18741bc87308a2b22ac5d9803e85af0b5c19f44fb83b2017c5a744f3893a01621ddc00108fa1bb2135c1e3000906861dd84f3034102b6056826b138e2652258cba507c512663b588c0829b1fd4122814c885708ac0bd442383ca00120f0c1e1166910360dc8005037d0e2627084e909a505c65f58004820f05c4083415582aa126412b437188ea0d9c61d822c8437108c10d4325830e125415d87ca860f25c439f42d380a60012167c00501750ab600280be81f303e43bc82da8387070c202423f89a20d6a0efc1df000907ce0f9829104ad0586183842b02c2165411f403f98ae00fc0db4295807a30320fbc295036104663b58119119906360218496816f27cc05b809903ed019e05d818d00ce0af41568191025a2d7421281e680cf02ec167818d00820ab403384670322051419785a303ce31cc0ce8041077a05aa167c2d303190436282810c831b063405d4003864a000a0c6c2cf0a2a2e940c8804103ce05942d18ca118e60e241b88041031a12c40f34389974a0c041c484fb03950b3e20682bd0a3e1fbc167425584aa075a206c51f081a079a28fc51f0b9a079a28fc51f0a2a0c0c25d8165171a01a40f3867902ed147e28a816503ce0c0c161819d171a069c10e45158082119a289c2f50d05140e2e086ec89ff2d5c37540ef8002) (q (ReplayFast.packedGroup 6 0x6d404e81470992133416884b702d6032c21440038036000c0188175036a01140308005002a006c3b5823f1125018e03782d080c3006c653810b009b1c4c1634045802a062400d8097002a006c03040318006006c031801b012e00c400a800300360afc163849d009a0114101806c809b0afc0028131051e0132036c2c7000a15b425d886d009b1dac4254045809a0aca018c0150312006c0188045002a01860028498808b329c5d185ee8063006c0188301012e0b02018c015000607f45b7818904ca108409240158006005401880610602050c09d812f040621b4036817b079602140fe877f05320112042c227045a02340e1406d80c20c04001886d028600540ba806d0742089a036c06d03f9018600a8003003602140308175036a05d4105810900da110c0fe8221164a032c12c829f080902160968115042d0186001801b00c2018e0168139010e0bea030c015000600c40848063027a049c0304063974a054411e817b1582132426682db07961d9c10d83dc80630054001801b174a00c41598393084204f41058225022607ec33c85c501fd00c6275801500060c040a181470062089c030c059080900c60008b6f06b900560008003002a13ac26f84e500620c0409d812f009a05d4030817509d60afc43682a080c3099c046404d800604bc09d817b057e0a3c0a38143109a0a941d24031802a137c000800300360acc5c48393041630ec168401588ca0b1c00182bf093a080c00d8ba5002a04e42238212802b0b1c15f849d05b6080c001801b00c630ac1054003826603a40688001019e0c0400d8ba50292000c00a81f908ca00c423a8179087500c60fe800b0996080c026877f092e1014042401589a2033a001c149026603a4068800109ba001406780d1041205cc1438001060200540e581d9050a11a42e788f1139622a40cd845513ca01840188003181d052607480d100020764122413381a2000407480cf0602052409981d983960a340584133848a00040e585cf06e20ee435740e981a2000415f80b081a3006c04b81cb019e0c042e785d3174a006c06782e7060209442e78b3f01d2062c09985630aba1d3c0684133862a3064157869481d31834302860b03ba3062068c3010dba0b9c12885cf05922cfc37c40cf8036068404bc465194d02561cb85d280bf073412d401b803632344188191003602f404a809b174a017c20c842106820b44085888705b5017e0c8801b017a025416780bb00aa323415a840901c6310c59f83948037007c067809701a20ccc06780b301d22e94020805f15662a8c54c88c9003607644f1401b803600cc053852309660cb2067c191055a02fc03f80e91672033c0ab841e81a3064406840e983222e94108828301a3026c15680bf051604cc0a48053013601fc040819116720aa4068833501d22d62145c053013601fc040819102ae2fac154865b08a20cd2141cba50789084605e809b078907c642789e310da0ff20b0c46502c105ce000817282c311c419f81f107d20d0c0058b5b0b2a010464d8471021601040b082050e5631fc185416188e20ccc239804108f208443958c7f081e0a0c0f381ed036e0a340b04283836609140fa421193c62acc55184fb119107c62388b5b05b906c626d850b191103fe233888700b20f8a031c087064100960208713106e11cc01282bd00c604840f340638fd606da012c713021611cc10e8041106e14a402d802500c6020e14681b080c701045ad824508ae16f40fa82e104210096020871300b6042c239821d180214a45ad8025048a115c34e806303e21aac19582de80c7091402081f514ad0096389847300821fac0d94021819a00b45ca812d02720b1414580ff02f5003e00780630f12203c1a78820801f018c32287891042205c0108359102a1f840128083088a204c007853f18c500961d783a3004a0ed4406400f8a3a0e0c007880c81072e2c5a6832880c70eac041843105d2119c0318b5b16b2204c5d083490ff9018e40788210c8a018c1d483a3075e20544068aad0049018e041880500c6160428e8645070620341a6881505c22ab43ef828300490ba61d580831026119c1748b5b17421a42174c001011210cc21882e88757204c1d583ad8a2225fa1d5c81301060004020843708621bcc5d085448107204c000801f08620eac126898101050eae085800108622c7437543a7800207440cc43a18d4e14c420242b787020ada1cec5d301210e56039809c8713042c1c342ef85e20bbc3364387803e2eda1b8c3a706e20e744ba4373821608b43484371874e0e841d68ab8843f30c41024069843e01a2083c21f020d0dbe10f85ca808b087c0224365843e14921a8c21f09d10d1e10f84e0835b087c0d641e1843e0782033c21f00cd07ce10f81f28457087c115425d843e0972039c21f00e50cde10f83aa837b087c0de40ab843e02aa191c21f07d504c610f8130811b087c04642b7843e0ada067c21f019d046e10f811a8407087c1014201843e080218fc21f0849010e10f80428623087c2574017843e005a187c21f087d0c3610f83ee85b7087c16d42fb843e10ba175c21f18e50b5610f838681a3087c06842b5843e0cda154c21f16c108f610f823c82f7087c0bd427b843e10aa0e9c27b03a5038617d80e10091098e0698a1a817302e41de426182ae001212dc8c904b6) (ReplayFast.packedGroup 6 0x1ca02ac055065d02ce05c8018813f027c34840af88e611c41558342800f001c00582650a4d02b622382490e55029602080010c0e1bc43778639030a08da04fc389000209d41c48001014a0bc4179866d0006027a052c38916da0004126409f80021292045c1d905fd015e042801880571a440d040198876006455a8a9907522ac434b84488033015c4b98019076603340158a9913c608e43db826501d6213c10f844880af036421d401993c600641fe83b7109e112406383748033278c1fe802b1192278c00c8ab50472015c137819914e61124065826501d6087a02bcab5155e00ac46485410aee31c454c402b8876014c0158057008a01ee29a8374808b0edc0224065803a094c02a801d09a2000c0f684f30112130464d81fb041626c202ac01d0082094c067808e803b000c268808b00ca133419384d104fe01ec02a857f0fde0e5c00e407b89a209fc5ac87f9187601ea032c4cd00ee01946138003009e027c1f1844d0afa1e7c05e409f89a2022a032c003013e02942668065064d029627984d109920edc027801f062602b204fc68b07bd022e1db827280cb106c2688ba504fe0f54279844d07220cdc02a866901da15fa02ac6e70d020bd40954053800a01540208467000601940298bd504bd014e020846700060194286808b17aa014a045c24100b9014e020846700ca022c16181d7000a014c00f80550a1a0654083829101660ce41a8408b803e09ac65280650082119c00181af07ae0292032c04108ce007c002805300aa022c03285210416140c16c4065813e019404582c3191a007c020846700060c0c26884cf0a6e0b7412e409f8116323403280af0082119c001801f000a014c02a81af013e134419d8536813f000c29086150219022e03280af0082119c001800500aa022c05a8201013e06bc1e9815c813f01042338003000a015405a820114a20196057839b0082119c001801f000a06e4029805503ca034406a81b701ae038c072808b00ca027a072c04108ce0f8424f80f881c700140f280d1011d035e00281e501a2023c0858a810082001400f84670216000c28180b1044e123c0ab40d5800a06e40d38ba10c9e027e05c809e81a3010400f800500a60342057c041003e001402980af03ca0f8c068c0cf037606da067c4f308cd02be1f1801f04d632940208467000606bc052c0a504ae0c0c21e40a58082119c001805d003e0014029805504c612ec08e84d10116131459c84f101ae0554078834509ea0b4204fc319054d0276124847105ad025e20284f30d4d024e06a84c280e7000c233405f800a085402f4027931a262c013899308fa25b2013c955004e25b4049889f015e01cc1d3853d0aa60864127409392da262c4c9898d012601041dd409386a60d544c8834711c902160e781c080e707440ed895480db01b4047406f843a1204168406d8546083a031c44f07b501660c8891d058a054c0728492808f128c22c824b029e062c23f84d70571011601b80390645010e00481768063105c1bf8309032e0fb40bd401b805630340d680e6802b09e40e94013833a0cc2007c00f09b1000e00a801b000611943484003800600c40a38013058100c600180150026006c018869109a209f2018c0130126000c21084b08007119400180130036005434880b0800700542328013000600c4022812f028604ec0f2831f09e601b40218ba5093e0a640bd809f01c60f72022c2b30062004c001801b008a0da41b189ed005a337a022c1e503da011c6064031803600542328691174a00c45f1821d09022cb41e74031974a119400d80150d222cb40f84015802a004c001803109d6137c1598059008a2ff42cf81a7029a21b414d40458062004c085847508e6006c5d288370c9e2cb45404031808a1194018405989761ed2022c0150026000c5ff81a7024e0c0407b403180620c04009800300362e9407b81a9088e07b4606868f087500c600a81270026006c5d280590c9e09a4000827506b50056308801506ce1344009801b174a2cb41ad4015883220bc5d0833e802701140188301002a006c5d280130996133c275806280270114018801300db132c00d84cf096e018626883748063005400d8ba508ee004c00a8153099a25fc0d04013808a00c400a8003003601b403084cf0026068426382c280db006c0228015174a134423b40618036011400a80610026134c5c484bb16b21fd41b985bc80c3006c0228015174a0c04265806100c707cc223841e80c3006c022810b002a2e941b0844704e1011600d850b002a2e94241810b08e21cac21d4031974a006c0018031008a0af400a8159083e0c0412b404582160004284848304e900c600a801b174a00c4223843a806300c4255801500362e94012815304060584238872b079d00c600a84d103410056001801b174a00540188301027604bc26784cb05aa05ec022829302f6011415e8c0903ce010c18f8103187a126c22384b7109d00c6001803103ce000c030803100362e94606876708ca04340a0844707ce0a02030c01b000600c40f38295174a0024161845f1901011601c8c0c806300c400d8ba5033a2c94232844705b100c6001801b174a0af42328b3b088e05aa00ac01b02ea06d400a850b0906042c2388062802b05d400d81b502d200540378073014a10643488374802b2e9400d844702ea)))) (q (q (ReplayFast.packedGroup 6 0x307c00a82d708e20cfa00ac04100322f6c0028007049200541c9801e802b006420e8041174a02440108511183e006c0128007003210740208ba50122144460f8193002a024c1c8807104f60f0c0f68050802b19a400a80f2804b002404a4021808200645ed8ba5083a144460f80050036001c0178009193607fc1cb834504920e7200cc041001e001405680b908e20da405182d71766001c29781b704860e32007c01b003100160208007000a30b4429802e800b003c0208121000e003c020803d181a00143a68b8508e230043898c9b00620d1400fc06d0afd001600780050082001c0f5400f801e001c00f8ccf005d007e2328007020208a40508c0707922cf414e8b85000e301404282cd00322efc0ea80288037006c1c480ee80371a3c23280a48027005c591400f800e07b2005c5330b2e171c03d8bc30066002a006c05d031e009a005c4fd09520efc19284950ec6114c24485b30a36145c2d6844b0ade11b40074007803e001c01a806e800f001c009802d000600d400d80410032002c0b9800d0e56107417e4013805a000c01a800b182a1952005c02d0042004c0d04007800e006c01a801f0082009415e800b036e079c606800904b2072a01ac0ef003f00b4001801f00362e6c0528086803f001c25e820d0035003600d84710e26001c0b8801b0082003464d84710e2630045c2802d00060f8c1f08c75068a007a006c01b006a001c23884831802002c016800303ce06dc146800c806b120422180c8801b01040d8847b04162c5c05486068017002c0068343005a000c00d801f814a0b42006c007003600340f381a9035611c401f400d800e003415e8287006e006c0f185c5007a00e40058041005a0a8c0fd801f008a0e34242834502a602b4173820508b5007e0168003003617140fd800703722e140c983ad06860e0415b8181017a2c5c00f846314a90036006802d0006096400580370036001c0f185c503f601040228035180211ea01ac0bd04a900b600d8465003600b41858357014a1612016c35f0037006c016809f018d00ae02980ba803f2a2c51b8a6f15262a5401a84530336069424385188037119c016801b00560f5c00f402b88ce006c0168007174a012402e827f03ae056402183d5033a05bc0b6802a808714341ef8501057a034c12c81bd001a010a00dc467174a00b4044801b0216018200dc4670406006c00382ed03cd006e2338203005a001c0f184ab0012006c2148460805b001c02980668037006c5d2841b0db205a41b9808906e9006e003801f174a106c181827703ce2f04004801b0731007e25384bb08360acc5d28007011201cc161801f034e03da00fc691016d001e00f80a7009a2e940278007003e029c02683d7174a0224042805f005a123c1cf4007814e01345d2801f01120214003841b06e9001e042801f000e030c053804d174a02241518059008e013c48f84f90d4a037202cc08900b6073422e822f113101362338007814e144400f8b85000e09145cd8098800f001c11a80a7000e14440c9804d09ca023409b8bda800f00140428007014e144400f8019173630042418083036602d405787eb04161dac449834b118d001e035801f014e2e9420e8511183e064c13682c70722016400385d701222efc0e3406b800a007c0448085009e0fd445d806a814f015c05c801f088e11c402640738c2a12ec1ab401f81620214002801f00820b3c0b2801900ee01cc05384e505c6185414b86b50d261aac0ad869d01822e842df40a7800a021403980b1014e02cc0e284571176199c0ef839b00ba0382059c387000a0a22058c04108ce0b3c17080b1000a0cbc26784cb040602cc0b28085000a010404685a30032071417585be81670214002801f02d208b400c81f7038a00a2058c2cf00e600140b282e109be2ea418184e5010a007c17282bf051a091400c802986d6010451d401380320b840e580b10026119c1b0805300ce0cbc15f80bf1475004e02080251046022409f8259051e091c0148012813307d40778018810f1444059406b922a0a5c0be40478cb2179431780470cad001e1eb834500d6001a03dc187040e1e62018c3e30f1a00c41dc401b8012006a034c01708dd018e06c82e7071500b64718921075e245a010c02d0042051409c8069095a018a034c05913020f7202cc02507bd00b60438143028a04b402c807f04c20c4407e8068804300841e9808700fe09841b24021828605140968139005a2fc4190807b004201fc130817b00ce026421c8068814b042c38980a4818f111c00c404980ba036c1778048811b0634046407b82ce01ea061c005023102fe08f81be811b104c046407b82ea0782022c26b181a00dc02287e70006119c2e280ef00f5005e22080cb008203340658017088202e404d80c707ee045c0c880cf067a034406184e5071e035416980be81a3031c22080b90196045c1b780d1079a2cfa068c0cb008208ea067c54909ca0fca00bc0cb018e110405c80cf022e03440618807067a064400b83f701ae0f6a06ac2c501a9035e1b7809b01f6046c06a40d188820fdc06380cb019e045c27280d107e103560c8830f02c503460c880b9013608ac1b740cf8196010422080cd880613ba065c441088e11941bc84010c4d031e1bc837707f2187c020873c817b0c140018302816b19240fc40738082) (ReplayFast.packedGroup 4 0x4e173800b0e66006c32b82330269004603483068017006c00b80c700a616ec32b800b00221a1400b8ba7018a1cfa008c00f00a6005c39f800b0e7a064405c842d13ee020403f86ed0026044408a80110e4a05b4165870a8027005c0078053032210b403f800b017227dc055801f0cb60b9c009401f802e007c3a2801305ee1bb200fc4210d0a0fdc00b873f0cae141c0bf401787ae1d0c00b86850cae0f441ff8738802f195c005873d174a1d1425a83d70e860fec24687e88017008c1eb802300161d145d286850cae0f4401087388017008c1e88739002e007c1eb86570e8613dc07a801b0576002c0318222803f007c32b400b8e8613dc32b81850bba177c00d808f17de138c2b385610096002a011c0170e7e0de400740178c46008c3a28755002d008e32b84fd05e6308c2b385c700260f441eb873904621d0a00bc00f0e7e006c20a84b900260b9c2b6808f002e0c1a009c00f0e7e006c009401f830e13f400d84bf05f20c6c2b585390b4e1a1400f80250e66008c0c1873e804b102c09440238d0a0f4439c83d700430ffc3a1401f80ee1a1403c802b0c450066020805508cd005623380058032144402080150112007c2418041009e022400d80050042008c0b08bdf01bd008600d82d0803f006c18e80050139005600c8511000a)) (q (ReplayFast.packedGroup 3 0x4400440238022043a010c0110209007e0088c9a803300440444017802217d2009c61b0023001c00c800f00a602e404d8c9f002200643148041001e140c05c801b0026014c1bb85050a261a0c18d807d0ad6158c2b285390aa215340a581ef17421c240f4819f0392057c1c281228027004c00c8029001d004e02981be80230014005400d800a1ad2005c00b0e8a195c0088017000e006c15882f3002629e2005c011174a195c003800b05620032008c0110562195a00bc017000e002c047800c80231cfc00d8010802f1d0c32b82bb0e86000c3a282f300161ccc245865700360c5c0c387cb0aca13542dc84070345) (q (ReplayFast.packedGroup 2 0x1d7c1be83d1078e0c32001c00f0026006a000c01500060004008801905a20dd41cf84d100ea082a006c007001a06fc0f6801700ad001600286ec801b07b40df800c80370a8c04b4013800e0192007c0070039002e00780050026002a008c00500360042009c16f06da004a00bc37b002d004600880c68013) (ReplayFast.packedGroup 1 0x11002a0034004801f174a008c28680070006002c0008423000a067c01d800f0042022c0db400f974214ac1b38bb308ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18001 : (runProg 6 (evenMask 217) (s18001,get4 s18001 0) p18001).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h26 h32 h36 h38 h76 h86 h88 h90 h96 h100 h102 h104 h108 h114 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u118 (R u114 (R u113 Z2568 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2572 113) 114) 118)
  have u98 := (R u118 (R u114 (R u113 Z2573 113) 114) 118)
  have u82 := (R u118 (R u114 (R u113 Z2574 113) 114) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s18001 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z6298,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1077,(R (R Z7235 u82 82) u116 116),Z1077,Z1077⟩,(R u38 Z2362 38),Z4783⟩,⟨⟨Z284,(R Z6671 u122 122),Z284,Z284⟩,⟨(R u26 Z1306 26),(R (R Z7505 u88 88) u104 104),(R u26 Z1306 26),(R u26 Z1306 26)⟩,(R Z2883 u54 54),(R (R Z5150 u36 36) u100 100)⟩,⟨⟨(R u79 Z557 79),Z6921,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1536,(R (R Z7715 u104 104) u116 116),Z1536,Z1536⟩,(R u63 (R u32 Z3271 32) 63),(R Z5413 u86 86)⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z7098,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,Z2083,Z3666,(R Z6064 u98 98)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6410 u98 98),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,(R (R Z7258 u82 82) u104 104),Z1167,Z1167⟩,Z2393,(R (R Z4864 u36 36) u100 100)⟩,⟨⟨(R u79 Z343 79),Z6737,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1393,(R (R (R Z7530 u88 88) u98 98) u122 122),Z1393,Z1393⟩,(R (R Z3068 u115 115) u121 121),Z5218⟩,⟨⟨(R u79 Z660 79),(R (R Z6958 u88 88) u122 122),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7800 u104 104) u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3351,Z5640⟩,⟨⟨Z922,(R Z7125 u116 116),Z922,Z922⟩,Z2143,Z3759,Z6118⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6539 u98 98),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1196 32),Z7332,(R u32 Z1196 32),(R u32 Z1196 32)⟩,Z2454,(R (R Z4951 u76 76) u86 86)⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z6794 u88 88),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z7581 u104 104),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,(R Z3199 u54 54),Z5310⟩,⟨⟨Z712,(R (R Z6994 u98 98) u104 104),Z712,Z712⟩,(R (R Z1919 u97 97) u102 102),Z3495,(R (R Z5784 u36 36) u100 100)⟩,⟨⟨Z974,(R Z7177 u82 82),Z974,Z974⟩,(R u108 Z2217 108),Z3847,(R Z6168 u122 122)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6603 u104 104),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1290 26),(R Z7427 u104 104),(R u26 Z1290 26),(R u26 Z1290 26)⟩,(R (R Z2673 u36 36) u50 50),(R Z5051 u76 76)⟩,⟨⟨(R u26 Z478 26),(R Z6884 u82 82),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1496,(R (R Z7651 u98 98) u122 122),Z1496,Z1496⟩,(R u127 Z3252 127),(R Z5359 u86 86)⟩,⟨⟨(R u15 Z734 15),(R Z7049 u82 82),(R u15 Z734 15),(R u15 Z734 15)⟩,Z2016,Z3613,(R Z5964 u82 82)⟩,⟨⟨Z990,(R (R (R Z7205 u82 82) u88 88) u98 98),Z990,Z990⟩,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z4733 u76 76),(R (R Z6207 u82 82) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6350 u88 88),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1082,(R Z7240 u82 82),Z1082,Z1082⟩,(R u38 Z2366 38),(R Z4792 u86 86)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z6699 u122 122),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1364 u31 31),(R (R Z7512 u88 88) u98 98),(R Z1364 u31 31),(R Z1364 u31 31)⟩,Z2966,(R (R Z5156 u36 36) u100 100)⟩,⟨⟨(R Z590 u44 44),(R Z6932 u88 88),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z7731 u116 116) u122 122),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,(R u127 Z3291 127),(R (R Z5469 u36 36) u100 100)⟩,⟨⟨(R u15 Z765 15),Z7107,(R u15 Z765 15),(R u15 Z765 15)⟩,Z2108,Z3691,(R Z6075 u104 104)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6446 u122 122),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1176 u88 88),(R (R Z7274 u82 82) u104 104),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R Z2398 u102 102),(R Z4917 u76 76)⟩,⟨⟨Z365,(R (R Z6750 u82 82) u88 88),Z365,Z365⟩,⟨(R u32 Z1400 32),(R Z7542 u88 88),(R u32 Z1400 32),(R u32 Z1400 32)⟩,(R Z3096 u44 44),Z5245⟩,⟨⟨Z696,Z6974,Z696,Z696⟩,(R Z1786 u36 36),Z3395,(R (R Z5761 u36 36) u100 100)⟩,⟨⟨Z949,(R (R Z7134 u98 98) u116 116),Z949,Z949⟩,Z2153,Z3763,(R Z6131 u98 98)⟩⟩,⟨⟨⟨Z141,(R Z6547 u98 98),Z141,Z141⟩,⟨(R u32 Z1200 32),(R (R Z7355 u98 98) u104 104),(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2478,(R Z4964 u76 76)⟩,⟨⟨(R u65 Z437 65),(R (R Z6799 u88 88) u104 104),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1470 u31 31),(R (R Z7617 u104 104) u122 122),(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u118 Z3211 118),(R Z5324 u86 86)⟩,⟨⟨Z717,Z7012,Z717,Z717⟩,(R u38 Z1926 38),Z3506,Z5835⟩,⟨⟨Z978,(R (R Z7185 u82 82) u116 116),Z978,Z978⟩,(R u108 Z2224 108),Z3861,(R (R Z6178 u82 82) u88 88)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6616,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1294 26),(R Z7437 u104 104),(R u26 Z1294 26),(R u26 Z1294 26)⟩,(R u63 Z2814 63),Z5070⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z6891 u98 98),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R (R Z7670 u104 104) u116 116),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,(R u127 Z3256 127),(R (R (R Z5376 u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z744 79),(R Z7068 u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,(R Z2028 u104 104),Z3617,(R Z6028 u122 122)⟩,⟨⟨(R (R Z1020 u82 82) u116 116),(R (R (R Z7212 u82 82) u88 88) u116 116),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,Z2326,Z4751,(R Z6218 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z6374 u88 88) u104 104),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1090,(R (R Z7245 u82 82) u116 116),Z1090,Z1090⟩,Z2377,(R Z4797 u86 86)⟩,⟨⟨(R u15 Z309 15),Z6715,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1371,(R Z7518 u88 88),Z1371,Z1371⟩,(R u26 Z2984 26),(R Z5193 u86 86)⟩,⟨⟨(R u79 Z645 79),(R Z6946 u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7750 u98 98) u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z3298 127),Z5488⟩,⟨⟨(R u79 Z786 79),Z7114,(R u79 Z786 79),(R u79 Z786 79)⟩,(R (R Z2130 u97 97) u121 121),Z3697,(R Z6091 u116 116)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6466 u104 104),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1181,(R (R Z7282 u82 82) u122 122),Z1181,Z1181⟩,(R u63 (R u15 Z2411 15) 63),(R Z4934 u76 76)⟩,⟨⟨Z377,(R (R Z6757 u82 82) u104 104),Z377,Z377⟩,⟨(R u32 (R u26 Z1406 26) 32),(R (R Z7548 u88 88) u104 104),(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,(R u63 Z3125 63),(R (R Z5272 u36 36) u100 100)⟩,⟨⟨Z704,(R Z6981 u122 122),Z704,Z704⟩,(R (R Z1813 u97 97) u100 100),Z3433,(R (R Z5770 u36 36) u100 100)⟩,⟨⟨(R (R Z965 u81 81) u115 115),Z7159,(R (R Z965 u81 81) u115 115),(R (R Z965 u81 81) u115 115)⟩,(R u108 Z2163 108),Z3774,Z6140⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z6560 u98 98) u116 116),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1235,(R (R Z7380 u104 104) u116 116),Z1235,Z1235⟩,(R (R u49 Z2524 49) u50 50),(R (R (R Z5013 u36 36) u76 76) u100 100)⟩,⟨⟨(R u65 Z447 65),(R Z6817 u122 122),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1481,(R Z7636 u104 104),Z1481,Z1481⟩,(R u118 Z3223 118),(R Z5345 u86 86)⟩,⟨⟨Z721,(R (R Z7039 u82 82) u88 88),Z721,Z721⟩,(R u38 Z1933 38),Z3536,Z5863⟩,⟨⟨Z982,(R (R Z7192 u82 82) u98 98),Z982,Z982⟩,(R u108 Z2269 108),Z3868,(R Z6190 u82 82)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6631 u104 104),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1298 26),(R (R Z7491 u88 88) u98 98),(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u127 Z2840 127),(R Z5084 u86 86)⟩,⟨⟨Z512,(R (R Z6903 u82 82) u88 88),Z512,Z512⟩,⟨(R u32 (R u26 Z1512 26) 32),(R (R Z7690 u98 98) u104 104),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,(R u127 Z3261 127),(R (R (R Z5381 u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z749 79),(R (R Z7085 u88 88) u98 98),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2038,Z3632,(R Z6035 u82 82)⟩,⟨⟨Z1025,(R (R Z7217 u82 82) u98 98),Z1025,Z1025⟩,Z2344,Z4769,(R (R Z6232 u82 82) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6400 u88 88) u122 122),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,(R (R Z7251 u82 82) u98 98),Z1129,Z1129⟩,Z2384,(R (R Z4828 u36 36) u100 100)⟩,⟨⟨(R u79 Z334 79),(R Z6728 u116 116),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1387,(R (R (R Z7524 u88 88) u98 98) u104 104),Z1387,Z1387⟩,(R u63 Z3037 63),(R Z5206 u86 86)⟩,⟨⟨(R u79 Z656 79),(R Z6951 u88 88),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z7758 u98 98) u122 122),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,Z3319,(R (R Z5610 u36 36) u100 100)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z7119,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R (R Z2135 u97 97) u121 121),Z3722,(R Z6102 u82 82)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6507 u104 104),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u32 Z1190 32),(R (R Z7310 u88 88) u98 98),(R u32 Z1190 32),(R u32 Z1190 32)⟩,(R u127 (R u79 Z2437 79) 127),(R (R (R (R Z4942 u36 36) u76 76) u86 86) u100 100)⟩,⟨⟨(R Z401 u104 104),Z6767,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u32 Z1412 32),(R (R Z7556 u88 88) u122 122),(R u32 Z1412 32),(R u32 Z1412 32)⟩,(R u127 Z3153 127),(R (R Z5276 u36 36) u100 100)⟩,⟨⟨Z708,(R Z6985 u104 104),Z708,Z708⟩,(R u38 Z1873 38),Z3456,(R (R Z5776 u36 36) u100 100)⟩,⟨⟨Z970,(R (R Z7171 u116 116) u122 122),Z970,Z970⟩,(R (R Z2187 u98 98) u122 122),Z3823,Z6148⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z6575 u104 104),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R Z7408 u88 88) u116 116),(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R (R Z1285 u81 81) u90 90) u121 121)⟩,Z2665,(R (R (R Z5019 u36 36) u76 76) u100 100)⟩,⟨⟨Z459,(R Z6829 u98 98),Z459,Z459⟩,⟨Z1492,(R (R Z7645 u98 98) u104 104),Z1492,Z1492⟩,(R u63 (R Z3247 u31 31) 63),(R (R (R Z5353 u36 36) u86 86) u100 100)⟩,⟨⟨(R u15 Z727 15),(R (R Z7043 u82 82) u98 98),(R u15 Z727 15),(R u15 Z727 15)⟩,(R u38 Z1942 38),Z3578,(R Z5915 u98 98)⟩,⟨⟨Z986,(R (R Z7199 u82 82) u116 116),Z986,Z986⟩,(R u108 (R Z2289 u100 100) 108),Z3882,(R (R Z6196 u82 82) u98 98)⟩⟩,⟨⟨⟨(R u38 Z262 38),(R (R Z6644 u104 104) u116 116),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u26 Z1302 26),(R Z7501 u88 88),(R u26 Z1302 26),(R u26 Z1302 26)⟩,Z2859,(R (R Z5128 u36 36) u100 100)⟩,⟨⟨(R u79 Z550 79),(R Z6909 u82 82),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 Z1516 32),(R Z7704 u122 122),(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R u63 Z3266 63),(R Z5398 u86 86)⟩,⟨⟨(R u79 Z755 79),(R (R Z7094 u88 88) u122 122),(R u79 Z755 79),(R u79 Z755 79)⟩,(R u38 Z2045 38),Z3641,Z6054⟩,⟨⟨(R (R (R Z1071 u81 81) u86 86) u117 117),(R (R Z7226 u82 82) u122 122),(R (R (R Z1071 u81 81) u86 86) u117 117),(R (R (R Z1071 u81 81) u86 86) u117 117)⟩,(R u38 Z2350 38),Z4778,Z6252⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z6306,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1078,(R (R Z7237 u82 82) u122 122),Z1078,Z1078⟩,(R u38 Z2363 38),(R Z4784 u86 86)⟩,⟨⟨(R Z294 u86 86),(R Z6672 u122 122),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u26 Z1307 26),(R Z7508 u88 88),(R u26 Z1307 26),(R u26 Z1307 26)⟩,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R Z5153 u36 36) u100 100)⟩,⟨⟨(R Z562 u76 76),(R Z6922 u98 98),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R Z7717 u104 104) u122 122),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,(R u63 Z3272 63),(R Z5414 u86 86)⟩,⟨⟨(R u15 Z762 15),(R Z7100 u104 104),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2104,Z3682,Z6067⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6414,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1168,(R (R Z7264 u82 82) u122 122),Z1168,Z1168⟩,(R Z2395 u102 102),(R (R Z4865 u36 36) u100 100)⟩,⟨⟨(R u79 Z344 79),(R Z6747 u122 122),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1394,(R (R Z7532 u88 88) u104 104),Z1394,Z1394⟩,Z3071,Z5219⟩,⟨⟨Z692,Z6960,Z692,Z692⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7839 u122 122),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3352,Z5650⟩,⟨⟨Z940,(R Z7127 u122 122),Z940,Z940⟩,Z2144,Z3760,Z6120⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6540 u98 98),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u32 Z1197 32),(R Z7340 u116 116),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R Z2475 u44 44),(R (R (R Z4956 u36 36) u76 76) u100 100)⟩,⟨⟨Z406,(R Z6795 u88 88),Z406,Z406⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z7587 u122 122),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,Z3200,(R (R (R Z5317 u36 36) u86 86) u100 100)⟩,⟨⟨Z714,(R Z6997 u98 98),Z714,Z714⟩,(R (R (R Z1920 u97 97) u102 102) u117 117),Z3496,(R (R Z5786 u36 36) u100 100)⟩,⟨⟨Z975,(R (R Z7178 u82 82) u98 98),Z975,Z975⟩,(R u108 Z2218 108),Z3854,(R Z6170 u82 82)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6604 u104 104),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1291 26),(R Z7434 u98 98),(R u26 Z1291 26),(R u26 Z1291 26)⟩,(R u49 Z2719 49),(R Z5054 u76 76)⟩,⟨⟨Z492,(R Z6887 u88 88),Z492,Z492⟩,⟨Z1497,(R Z7660 u104 104),Z1497,Z1497⟩,(R u127 Z3253 127),(R Z5362 u86 86)⟩,⟨⟨(R u15 Z737 15),(R (R Z7050 u82 82) u116 116),(R u15 Z737 15),(R u15 Z737 15)⟩,(R Z2024 u104 104),Z3614,(R Z5974 u88 88)⟩,⟨⟨Z1004,(R (R (R Z7208 u82 82) u88 88) u104 104),Z1004,Z1004⟩,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z4734 u76 76),(R (R Z6208 u82 82) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6354 u88 88),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1084,(R (R Z7241 u82 82) u104 104),Z1084,Z1084⟩,Z2367,(R Z4794 u86 86)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z6706 u116 116) u122 122),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1366 u31 31),(R Z7513 u88 88),(R Z1366 u31 31),(R Z1366 u31 31)⟩,Z2977,Z5175⟩,⟨⟨(R Z591 u44 44),Z6934,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z7733 u98 98),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,(R u127 Z3292 127),(R (R Z5470 u36 36) u100 100)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z7108 u98 98),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,Z2109,Z3692,Z6079⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6448 u122 122),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1177 u88 88),(R (R (R Z7275 u82 82) u104 104) u116 116),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R Z2399 u102 102),(R Z4918 u76 76)⟩,⟨⟨Z366,(R Z6751 u82 82),Z366,Z366⟩,⟨(R u32 Z1401 32),(R (R Z7543 u88 88) u116 116),(R u32 Z1401 32),(R u32 Z1401 32)⟩,(R u108 Z3107 108),(R (R Z5248 u36 36) u100 100)⟩,⟨⟨Z697,(R Z6975 u104 104),Z697,Z697⟩,(R Z1788 u36 36),Z3397,(R (R Z5764 u36 36) u100 100)⟩,⟨⟨Z951,(R (R Z7136 u98 98) u122 122),Z951,Z951⟩,Z2154,Z3764,(R Z6132 u98 98)⟩⟩,⟨⟨⟨Z158,(R Z6555 u98 98),Z158,Z158⟩,⟨Z1201,(R (R Z7359 u98 98) u116 116),Z1201,Z1201⟩,(R Z2479 u44 44),(R (R (R Z4981 u36 36) u76 76) u100 100)⟩,⟨⟨(R u65 Z440 65),(R Z6802 u88 88),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1471 u31 31),(R (R Z7631 u116 116) u122 122),(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u118 Z3212 118),(R Z5325 u86 86)⟩,⟨⟨Z718,(R Z7015 u122 122),Z718,Z718⟩,(R u38 Z1928 38),Z3527,Z5844⟩,⟨⟨Z979,(R (R Z7188 u82 82) u88 88),Z979,Z979⟩,(R u108 Z2225 108),Z3863,(R Z6182 u82 82)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6619 u116 116),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1295 26),(R Z7441 u116 116),(R u26 Z1295 26),(R u26 Z1295 26)⟩,(R u63 Z2815 63),(R Z5073 u86 86)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z6900 u122 122),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u32 Z1502 32),(R (R Z7672 u104 104) u122 122),(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u127 Z3257 127),(R (R (R Z5378 u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z745 79),(R Z7082 u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,(R u38 Z2032 38),Z3618,Z6031⟩,⟨⟨(R (R Z1021 u88 88) u116 116),(R (R (R Z7214 u82 82) u88 88) u122 122),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,Z2329,(R (R Z4758 u36 36) u100 100),(R Z6219 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6375 u88 88) u104 104),Z35,Z35⟩,⟨Z1093,(R (R Z7247 u82 82) u122 122),Z1093,Z1093⟩,Z2378,(R Z4798 u86 86)⟩,⟨⟨(R u15 Z320 15),(R Z6717 u88 88),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1375,(R (R Z7519 u88 88) u116 116),Z1375,Z1375⟩,(R Z2986 u50 50),(R (R (R Z5198 u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z646 79),(R Z6947 u88 88),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 Z1617 32),(R (R (R Z7751 u98 98) u104 104) u116 116),(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R Z3316 u96 96),Z5503⟩,⟨⟨(R u79 Z788 79),(R Z7115 u116 116),(R u79 Z788 79),(R u79 Z788 79)⟩,(R Z2131 u97 97),Z3699,(R Z6098 u122 122)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6482 u116 116),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1184 32),(R (R (R Z7291 u82 82) u116 116) u122 122),(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R u63 (R u15 Z2417 15) 63),(R Z4935 u76 76)⟩,⟨⟨Z380,(R (R Z6761 u82 82) u116 116),Z380,Z380⟩,⟨(R u32 (R u26 Z1407 26) 32),(R (R (R Z7549 u88 88) u104 104) u116 116),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,(R u63 Z3126 63),(R (R Z5273 u36 36) u100 100)⟩,⟨⟨Z705,(R Z6982 u98 98),Z705,Z705⟩,(R (R (R Z1814 u97 97) u100 100) u115 115),Z3434,(R (R Z5771 u36 36) u100 100)⟩,⟨⟨(R (R Z966 u81 81) u115 115),(R Z7162 u122 122),(R (R Z966 u81 81) u115 115),(R (R Z966 u81 81) u115 115)⟩,(R u108 Z2166 108),Z3793,(R Z6143 u104 104)⟩⟩,⟨⟨⟨Z173,(R (R Z6566 u98 98) u122 122),Z173,Z173⟩,⟨Z1273,(R Z7399 u88 88),Z1273,Z1273⟩,(R u49 Z2597 49),(R (R (R Z5014 u36 36) u76 76) u100 100)⟩,⟨⟨(R u65 Z449 65),Z6818,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1482,(R Z7640 u116 116),Z1482,Z1482⟩,(R Z3226 u122 122),(R Z5346 u86 86)⟩,⟨⟨Z722,(R Z7040 u82 82),Z722,Z722⟩,(R u38 Z1935 38),Z3547,Z5869⟩,⟨⟨Z983,(R Z7193 u82 82),Z983,Z983⟩,(R u108 Z2271 108),Z3874,(R Z6192 u82 82)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6639 u104 104),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1299 26),(R (R Z7494 u88 88) u104 104),(R u26 Z1299 26),(R u26 Z1299 26)⟩,(R u127 Z2841 127),(R Z5086 u86 86)⟩,⟨⟨(R u15 Z518 15),(R Z6905 u82 82),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u32 (R u26 Z1513 26) 32),(R (R Z7694 u98 98) u116 116),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,(R u127 Z3263 127),(R Z5393 u86 86)⟩,⟨⟨(R u79 Z750 79),(R (R Z7088 u88 88) u104 104),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2039,Z3633,(R Z6036 u82 82)⟩,⟨⟨Z1039,(R Z7218 u82 82),Z1039,Z1039⟩,Z2345,Z4771,Z6242⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6402,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1130,(R (R Z7253 u82 82) u98 98),Z1130,Z1130⟩,Z2386,(R (R Z4860 u36 36) u100 100)⟩,⟨⟨(R u79 Z335 79),(R Z6731 u82 82),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1389,(R (R Z7525 u88 88) u98 98),Z1389,Z1389⟩,(R u127 Z3050 127),(R Z5207 u86 86)⟩,⟨⟨(R u79 Z657 79),(R (R Z6952 u88 88) u104 104),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R (R Z7765 u98 98) u122 122),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,Z3320,(R (R Z5611 u36 36) u100 100)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z7120,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2136,Z3735,(R Z6103 u82 82)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6530 u122 122),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u32 Z1191 32),(R (R Z7313 u88 88) u104 104),(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R u127 (R u79 Z2443 79) 127),(R (R Z4944 u76 76) u86 86)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z6776 u116 116),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u32 Z1413 32),(R (R Z7563 u88 88) u122 122),(R u32 Z1413 32),(R u32 Z1413 32)⟩,(R u127 Z3154 127),Z5288⟩,⟨⟨Z709,(R Z6989 u116 116),Z709,Z709⟩,Z1897,Z3489,(R (R Z5779 u36 36) u100 100)⟩,⟨⟨Z971,(R Z7173 u82 82),Z971,Z971⟩,Z2189,Z3830,Z6155⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z6587,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R (R Z1286 u81 81) u90 90) u121 121),(R (R Z7410 u88 88) u122 122),(R (R (R Z1286 u81 81) u90 90) u121 121),(R (R (R Z1286 u81 81) u90 90) u121 121)⟩,(R (R Z2668 u36 36) u50 50),(R Z5032 u76 76)⟩,⟨⟨(R u26 Z471 26),(R Z6832 u104 104),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1493,(R Z7646 u98 98),Z1493,Z1493⟩,(R u127 Z3248 127),(R Z5355 u86 86)⟩,⟨⟨(R u15 Z728 15),(R Z7044 u82 82),(R u15 Z728 15),(R u15 Z728 15)⟩,Z1978,Z3579,Z5960⟩,⟨⟨Z987,(R (R Z7202 u82 82) u88 88),Z987,Z987⟩,(R u108 (R (R Z2290 u76 76) u100 100) 108),Z3886,(R Z6199 u82 82)⟩⟩,⟨⟨⟨(R u38 Z263 38),(R (R Z6651 u104 104) u122 122),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u26 Z1303 26),(R (R Z7502 u88 88) u98 98),(R u26 Z1303 26),(R u26 Z1303 26)⟩,Z2865,Z5130⟩,⟨⟨(R u79 Z551 79),(R (R Z6910 u82 82) u104 104),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1517 26),(R Z7709 u116 116),(R u26 Z1517 26),(R u26 Z1517 26)⟩,(R u63 Z3267 63),(R Z5400 u86 86)⟩,⟨⟨(R u79 Z757 79),Z7095,(R u79 Z757 79),(R u79 Z757 79)⟩,(R u38 Z2046 38),Z3642,Z6059⟩,⟨⟨(R (R (R Z1072 u81 81) u86 86) u117 117),(R Z7227 u82 82),(R (R (R Z1072 u81 81) u86 86) u117 117),(R (R (R Z1072 u81 81) u86 86) u117 117)⟩,(R u38 Z2356 38),Z4780,(R Z6290 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6323 u104 104),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1079,(R (R Z7238 u82 82) u98 98),Z1079,Z1079⟩,Z2364,(R Z4787 u86 86)⟩,⟨⟨(R Z295 u102 102),(R Z6691 u116 116),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u26 Z1308 26),(R (R Z7509 u88 88) u116 116),(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R u49 Z2920 49),(R (R Z5154 u36 36) u100 100)⟩,⟨⟨(R Z588 u44 44),(R Z6925 u104 104),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z7720 u116 116),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,(R u63 (R u32 Z3273 32) 63),(R Z5416 u86 86)⟩,⟨⟨(R u15 Z763 15),(R Z7104 u116 116),(R u15 Z763 15),(R u15 Z763 15)⟩,Z2105,Z3689,Z6071⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6416,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1171,(R (R Z7265 u82 82) u104 104),Z1171,Z1171⟩,(R Z2396 u102 102),(R (R Z4866 u36 36) u100 100)⟩,⟨⟨(R u79 Z346 79),(R Z6748 u82 82),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u32 (R u26 Z1395 26) 32),(R (R Z7538 u88 88) u122 122),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,Z3086,Z5221⟩,⟨⟨Z694,Z6971,Z694,Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7841 u116 116) u122 122),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3357,(R (R Z5669 u36 36) u100 100)⟩,⟨⟨Z941,(R Z7131 u98 98),Z941,Z941⟩,Z2145,Z3761,Z6128⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6543 u98 98) u104 104),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1198,(R Z7352 u122 122),Z1198,Z1198⟩,(R Z2476 u44 44),(R Z4958 u76 76)⟩,⟨⟨(R u1 Z415 1),(R (R Z6796 u88 88) u98 98),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z7596 u98 98) u122 122),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,(R Z3201 u54 54),(R Z5320 u86 86)⟩,⟨⟨Z715,(R Z7009 u104 104),Z715,Z715⟩,(R (R (R Z1922 u97 97) u102 102) u117 117),Z3498,(R (R Z5787 u36 36) u100 100)⟩,⟨⟨Z976,(R Z7180 u82 82),Z976,Z976⟩,(R u108 Z2219 108),Z3858,(R Z6172 u82 82)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6607,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1292 26),Z7435,(R u26 Z1292 26),(R u26 Z1292 26)⟩,(R u118 (R u114 Z2790 114) 118),(R Z5057 u86 86)⟩,⟨⟨Z503,Z6889,Z503,Z503⟩,⟨Z1499,Z7663,Z1499,Z1499⟩,(R u127 Z3254 127),(R (R (R Z5374 u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z742 79),(R (R Z7052 u82 82) u122 122),(R u79 Z742 79),(R u79 Z742 79)⟩,(R Z2025 u104 104),Z3615,(R Z5991 u98 98)⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z7209 u82 82) u88 88),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,Z2295,(R (R (R Z4741 u36 36) u76 76) u100 100),(R Z6211 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6363 u88 88) u98 98),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1087,(R Z7242 u82 82),Z1087,Z1087⟩,Z2371,(R Z4795 u86 86)⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z6713,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1369,(R Z7514 u88 88),Z1369,Z1369⟩,(R u26 Z2978 26),Z5184⟩,⟨⟨(R u15 Z622 15),Z6935,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7741 u98 98) u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z3293 127),(R (R Z5471 u36 36) u100 100)⟩,⟨⟨(R u15 Z767 15),(R Z7111 u104 104),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2110,Z3694,Z6087⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6454 u98 98),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1179 u88 88),(R (R (R Z7277 u82 82) u104 104) u122 122),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R Z2400 u102 102),(R (R Z4921 u76 76) u86 86)⟩,⟨⟨Z369,(R Z6752 u82 82),Z369,Z369⟩,⟨Z1404,(R (R Z7545 u88 88) u122 122),Z1404,Z1404⟩,(R u108 Z3116 108),(R (R Z5269 u36 36) u100 100)⟩,⟨⟨Z702,Z6978,Z702,Z702⟩,(R Z1789 u36 36),Z3399,(R (R Z5765 u36 36) u100 100)⟩,⟨⟨Z960,(R Z7144 u122 122),Z960,Z960⟩,Z2155,Z3765,Z6136⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z6556 u98 98),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u32 Z1202 32),(R Z7370 u104 104),(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R u108 Z2493 108),(R Z4988 u76 76)⟩,⟨⟨(R u65 Z441 65),(R (R Z6803 u88 88) u116 116),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1478,(R Z7633 u98 98),Z1478,Z1478⟩,(R u118 Z3217 118),(R Z5326 u86 86)⟩,⟨⟨Z719,(R Z7018 u104 104),Z719,Z719⟩,(R u38 Z1929 38),Z3528,Z5847⟩,⟨⟨Z980,(R Z7190 u82 82),Z980,Z980⟩,Z2230,Z3864,(R Z6184 u82 82)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6620 u116 116),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1296 26),(R Z7443 u122 122),(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R u63 Z2820 63),(R (R (R Z5078 u36 36) u86 86) u100 100)⟩,⟨⟨(R Z510 u90 90),(R Z6901 u82 82),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u32 Z1503 32),(R Z7677 u122 122),(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R u127 Z3259 127),(R (R (R Z5379 u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z747 79),(R Z7083 u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u38 Z2033 38),Z3619,Z6032⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z7215 u82 82),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,Z2330,Z4761,(R (R Z6223 u82 82) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6379 u88 88),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1100 u54 54),(R (R Z7249 u82 82) u98 98),(R Z1100 u54 54),(R Z1100 u54 54)⟩,Z2380,(R (R Z4803 u36 36) u100 100)⟩,⟨⟨(R u79 Z328 79),Z6719,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1376,(R (R Z7521 u88 88) u122 122),Z1376,Z1376⟩,(R u63 Z3024 63),(R Z5204 u86 86)⟩,⟨⟨(R u79 Z647 79),(R Z6948 u88 88),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z7755 u98 98),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,Z3317,Z5504⟩,⟨⟨(R u79 Z793 79),(R Z7117 u122 122),(R u79 Z793 79),(R u79 Z793 79)⟩,(R (R Z2133 u97 97) u121 121),Z3703,(R Z6099 u122 122)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6490 u122 122),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1185,(R Z7308 u88 88),Z1185,Z1185⟩,(R u63 (R u15 Z2420 15) 63),(R (R Z4937 u76 76) u86 86)⟩,⟨⟨Z390,(R (R Z6763 u82 82) u122 122),Z390,Z390⟩,⟨(R u26 Z1410 26),(R (R (R Z7551 u88 88) u104 104) u122 122),(R u26 Z1410 26),(R u26 Z1410 26)⟩,(R u63 Z3127 63),(R (R Z5274 u36 36) u100 100)⟩,⟨⟨Z706,Z6983,Z706,Z706⟩,(R (R (R Z1815 u97 97) u100 100) u115 115),Z3437,(R (R Z5772 u36 36) u100 100)⟩,⟨⟨(R (R Z967 u81 81) u115 115),(R Z7167 u116 116),(R (R Z967 u81 81) u115 115),(R (R Z967 u81 81) u115 115)⟩,Z2169,Z3794,(R Z6144 u104 104)⟩⟩,⟨⟨⟨Z179,(R (R Z6567 u98 98) u122 122),Z179,Z179⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z7400 u88 88),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u49 Z2598 49),(R (R (R Z5017 u36 36) u76 76) u100 100)⟩,⟨⟨(R u65 Z450 65),(R Z6822 u104 104),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1490,(R Z7642 u122 122),Z1490,Z1490⟩,(R u63 Z3237 63),(R Z5348 u86 86)⟩,⟨⟨Z723,(R Z7041 u82 82),Z723,Z723⟩,(R u38 Z1937 38),Z3572,Z5870⟩,⟨⟨Z984,(R Z7194 u82 82),Z984,Z984⟩,(R u108 Z2274 108),Z3875,(R (R Z6194 u82 82) u98 98)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6640 u104 104),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1300 26),(R Z7497 u88 88),(R u26 Z1300 26),(R u26 Z1300 26)⟩,(R u127 Z2852 127),(R Z5087 u86 86)⟩,⟨⟨(R u15 Z519 15),(R Z6906 u82 82),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 Z1514 32),(R (R Z7696 u98 98) u122 122),(R u32 Z1514 32),(R u32 Z1514 32)⟩,Z3264,(R Z5394 u86 86)⟩,⟨⟨(R u79 Z751 79),(R Z7089 u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2040,Z3637,Z6040⟩,⟨⟨Z1063,(R (R Z7220 u82 82) u104 104),Z1063,Z1063⟩,Z2347,(R (R Z4774 u36 36) u100 100),Z6244⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6406,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1153 u31 31),(R (R (R Z7254 u82 82) u98 98) u116 116),(R Z1153 u31 31),(R Z1153 u31 31)⟩,Z2387,(R (R Z4861 u36 36) u100 100)⟩,⟨⟨(R u79 Z340 79),Z6735,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1390,(R (R Z7527 u88 88) u98 98),Z1390,Z1390⟩,(R u127 Z3051 127),(R (R Z5212 u36 36) u100 100)⟩,⟨⟨(R u79 Z658 79),(R Z6955 u88 88),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R (R (R Z7767 u98 98) u116 116) u122 122),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,Z3324,(R (R Z5613 u36 36) u100 100)⟩,⟨⟨(R Z887 u50 50),(R Z7121 u104 104),(R Z887 u50 50),(R Z887 u50 50)⟩,Z2141,Z3746,(R Z6104 u82 82)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6532 u122 122),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1192,(R (R Z7317 u88 88) u116 116),Z1192,Z1192⟩,(R u127 (R u79 Z2446 79) 127),(R (R Z4948 u76 76) u86 86)⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z6782,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1429,Z7567,Z1429,Z1429⟩,(R u127 Z3166 127),Z5289⟩,⟨⟨Z710,(R Z6991 u122 122),Z710,Z710⟩,Z1912,Z3491,(R (R Z5780 u36 36) u100 100)⟩,⟨⟨Z972,(R (R Z7174 u82 82) u88 88),Z972,Z972⟩,Z2203,Z3831,(R Z6166 u122 122)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z6598 u122 122),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1287 u81 81) u121 121),Z7412,(R (R Z1287 u81 81) u121 121),(R (R Z1287 u81 81) u121 121)⟩,(R (R Z2670 u36 36) u50 50),(R Z5033 u76 76)⟩,⟨⟨Z472,(R Z6836 u116 116),Z472,Z472⟩,⟨Z1494,(R Z7648 u98 98),Z1494,Z1494⟩,(R u127 Z3249 127),(R Z5356 u86 86)⟩,⟨⟨(R u15 Z731 15),(R (R Z7046 u82 82) u104 104),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2001,Z3589,(R Z5962 u82 82)⟩,⟨⟨Z988,(R (R Z7203 u82 82) u88 88),Z988,Z988⟩,(R u108 (R Z2291 u76 76) 108),(R (R Z4577 u36 36) u100 100),(R Z6200 u82 82)⟩⟩,⟨⟨⟨(R u38 Z267 38),Z6659,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u26 Z1304 26),(R Z7503 u88 88),(R u26 Z1304 26),(R u26 Z1304 26)⟩,Z2878,Z5134⟩,⟨⟨(R u79 Z555 79),(R (R Z6914 u82 82) u116 116),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1518 26),(R Z7711 u122 122),(R u26 Z1518 26),(R u26 Z1518 26)⟩,(R u63 (R u32 Z3268 32) 63),(R Z5408 u86 86)⟩,⟨⟨Z758,Z7096,Z758,Z758⟩,Z2050,Z3644,Z6060⟩,⟨⟨(R (R (R Z1074 u81 81) u86 86) u117 117),(R (R Z7228 u82 82) u98 98),(R (R (R Z1074 u81 81) u86 86) u117 117),(R (R (R Z1074 u81 81) u86 86) u117 117)⟩,(R u38 Z2357 38),Z4781,(R Z6292 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6335,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1081,(R Z7239 u82 82),Z1081,Z1081⟩,(R u38 Z2365 38),(R (R (R Z4789 u36 36) u86 86) u100 100)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z6698 u122 122),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1341,(R (R Z7511 u88 88) u122 122),Z1341,Z1341⟩,(R u49 Z2921 49),(R (R Z5155 u36 36) u100 100)⟩,⟨⟨(R Z589 u44 44),(R Z6929 u116 116),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z7727 u116 116),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R u63 (R u32 Z3274 32) 63),(R Z5417 u86 86)⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z7106 u122 122),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,Z2107,Z3690,Z6072⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6438 u116 116),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1174,(R (R Z7269 u82 82) u116 116),Z1174,Z1174⟩,Z2397,(R (R Z4867 u36 36) u100 100)⟩,⟨⟨Z353,(R Z6749 u82 82),Z353,Z353⟩,⟨(R u32 Z1399 32),(R (R Z7539 u88 88) u104 104),(R u32 Z1399 32),(R u32 Z1399 32)⟩,(R Z3094 u44 44),(R (R Z5237 u36 36) u100 100)⟩,⟨⟨Z695,(R Z6972 u98 98),Z695,Z695⟩,(R (R Z1736 u36 36) u50 50),Z3359,(R (R Z5671 u36 36) u100 100)⟩,⟨⟨Z948,(R Z7133 u98 98),Z948,Z948⟩,Z2146,Z3762,(R Z6130 u98 98)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6544 u98 98) u104 104),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1199 32),(R Z7354 u98 98),(R u32 Z1199 32),(R u32 Z1199 32)⟩,(R Z2477 u44 44),(R Z4962 u76 76)⟩,⟨⟨(R u65 Z434 65),(R Z6798 u88 88),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z7604 u122 122),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,(R Z3203 u54 54),(R Z5323 u86 86)⟩,⟨⟨Z716,Z7010,Z716,Z716⟩,(R u38 Z1925 38),Z3500,(R (R Z5788 u36 36) u100 100)⟩,⟨⟨Z977,(R (R Z7181 u82 82) u104 104),Z977,Z977⟩,(R u108 Z2223 108),Z3860,(R Z6176 u82 82)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6615,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1293 26),Z7436,(R u26 Z1293 26),(R u26 Z1293 26)⟩,(R u118 (R (R (R Z2803 u86 86) u102 102) u117 117) 118),(R (R Z5063 u36 36) u100 100)⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z6890,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1500,(R Z7669 u104 104),Z1500,Z1500⟩,(R u127 Z3255 127),(R (R (R Z5375 u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z743 79),(R Z7054 u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,(R Z2027 u104 104),Z3616,(R Z6026 u122 122)⟩,⟨⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R Z7211 u82 82) u88 88),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,Z2319,(R Z4744 u76 76),(R Z6212 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6371 u88 88),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,(R Z7244 u82 82),Z1088,Z1088⟩,Z2375,(R Z4796 u86 86)⟩,⟨⟨(R u15 Z308 15),(R Z6714 u82 82),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1370,(R (R Z7515 u88 88) u104 104),Z1370,Z1370⟩,(R u26 Z2981 26),Z5187⟩,⟨⟨(R u15 Z634 15),(R Z6939 u104 104),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7744 u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z3295 127),(R (R Z5472 u36 36) u100 100)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z7112,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,Z2116,Z3696,Z6088⟩⟩,⟨⟨⟨Z88,Z6460,Z88,Z88⟩,⟨(R Z1180 u88 88),(R Z7279 u82 82),(R Z1180 u88 88),(R Z1180 u88 88)⟩,Z2401,(R (R (R Z4927 u36 36) u76 76) u100 100)⟩,⟨⟨Z372,(R Z6753 u82 82),Z372,Z372⟩,⟨(R u32 (R u26 Z1405 26) 32),(R (R Z7546 u88 88) u104 104),(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,(R (R Z3119 u116 116) u122 122),(R (R Z5270 u36 36) u100 100)⟩,⟨⟨Z703,(R Z6979 u116 116),Z703,Z703⟩,(R (R (R Z1812 u97 97) u100 100) u115 115),Z3432,(R (R Z5766 u36 36) u100 100)⟩,⟨⟨(R Z964 u81 81),(R (R Z7157 u104 104) u122 122),(R Z964 u81 81),(R Z964 u81 81)⟩,Z2156,Z3767,Z6139⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z6559 u98 98) u116 116),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1205,(R Z7374 u116 116),Z1205,Z1205⟩,(R Z2504 u104 104),(R Z4989 u76 76)⟩,⟨⟨(R u65 Z446 65),(R (R Z6805 u88 88) u122 122),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1480,Z7635,Z1480,Z1480⟩,(R u118 Z3218 118),(R (R (R Z5342 u36 36) u86 86) u100 100)⟩,⟨⟨Z720,(R (R Z7019 u104 104) u116 116),Z720,Z720⟩,(R u38 Z1931 38),Z3531,Z5851⟩,⟨⟨Z981,(R Z7191 u82 82),Z981,Z981⟩,Z2241,Z3866,(R Z6186 u82 82)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6627 u122 122),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1297 26),(R Z7490 u88 88),(R u26 Z1297 26),(R u26 Z1297 26)⟩,(R u63 Z2826 63),(R Z5080 u86 86)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z6902 u82 82),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u32 (R u26 Z1511 26) 32),(R Z7689 u98 98),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,(R u127 Z3260 127),(R (R (R Z5380 u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z748 79),(R Z7084 u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u38 Z2034 38),Z3620,(R Z6034 u82 82)⟩,⟨⟨Z1023,(R Z7216 u82 82),Z1023,Z1023⟩,Z2338,(R Z4768 u86 86),(R (R Z6230 u82 82) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6387 u88 88),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1101 u54 54),(R (R (R Z7250 u82 82) u98 98) u104 104),(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2381,Z4810⟩,⟨⟨(R u79 Z331 79),Z6720,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1381,(R (R Z7523 u88 88) u98 98),Z1381,Z1381⟩,(R u63 Z3025 63),(R Z5205 u86 86)⟩,⟨⟨(R u79 Z648 79),(R (R Z6949 u88 88) u98 98),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R (R Z7756 u98 98) u116 116),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,Z3318,(R (R Z5609 u36 36) u100 100)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z7118 u98 98),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,(R (R Z2134 u97 97) u121 121),Z3719,(R Z6100 u122 122)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6495 u98 98),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u32 Z1187 32),(R Z7309 u88 88),(R u32 Z1187 32),(R u32 Z1187 32)⟩,(R u63 (R u15 Z2421 15) 63),(R (R Z4939 u76 76) u86 86)⟩,⟨⟨(R Z400 u88 88),(R Z6765 u88 88),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u32 Z1411 32),(R Z7553 u88 88),(R u32 Z1411 32),(R u32 Z1411 32)⟩,(R u63 Z3140 63),(R (R Z5275 u36 36) u100 100)⟩,⟨⟨Z707,Z6984,Z707,Z707⟩,(R (R Z1817 u97 97) u115 115),Z3452,(R (R Z5773 u36 36) u100 100)⟩,⟨⟨(R (R Z969 u81 81) u115 115),(R Z7169 u122 122),(R (R Z969 u81 81) u115 115),(R (R Z969 u81 81) u115 115)⟩,(R u108 Z2175 108),Z3799,Z6147⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z6568 u98 98) u122 122),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R Z7404 u88 88) u104 104),(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R (R Z1283 u81 81) u90 90) u121 121)⟩,(R u49 Z2610 49),(R (R (R Z5018 u36 36) u76 76) u100 100)⟩,⟨⟨(R u65 Z452 65),(R Z6826 u116 116),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1491,(R Z7644 u98 98),Z1491,Z1491⟩,(R u63 Z3241 63),(R Z5350 u86 86)⟩,⟨⟨(R u15 Z726 15),(R Z7042 u82 82),(R u15 Z726 15),(R u15 Z726 15)⟩,(R u38 Z1939 38),Z3575,(R Z5887 u82 82)⟩,⟨⟨Z985,(R (R Z7195 u82 82) u104 104),Z985,Z985⟩,(R u108 Z2280 108),Z3881,(R (R Z6195 u82 82) u98 98)⟩⟩,⟨⟨⟨Z247,(R (R Z6643 u104 104) u116 116),Z247,Z247⟩,⟨(R u26 Z1301 26),(R (R Z7500 u88 88) u122 122),(R u26 Z1301 26),(R u26 Z1301 26)⟩,(R (R Z2855 u115 115) u117 117),(R (R Z5092 u36 36) u100 100)⟩,⟨⟨(R u15 Z531 15),(R (R Z6907 u82 82) u98 98),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 Z1515 32),(R Z7698 u104 104),(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u63 Z3265 63),(R Z5396 u86 86)⟩,⟨⟨(R u79 Z754 79),(R Z7091 u88 88),(R u79 Z754 79),(R u79 Z754 79)⟩,(R u38 Z2044 38),Z3639,(R Z6046 u88 88)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R (R Z7224 u82 82) u116 116),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,Z2348,Z4776,Z6248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6408,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1154 u31 31),(R (R (R Z7256 u82 82) u98 98) u122 122),(R Z1154 u31 31),(R Z1154 u31 31)⟩,Z2390,(R (R Z4863 u36 36) u100 100)⟩,⟨⟨(R u79 Z341 79),Z6736,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1392,(R (R (R Z7528 u88 88) u98 98) u116 116),Z1392,Z1392⟩,(R u127 Z3063 127),Z5214⟩,⟨⟨(R u79 Z659 79),(R (R Z6956 u88 88) u116 116),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7799 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3328,(R (R Z5614 u36 36) u100 100)⟩,⟨⟨Z917,Z7124,Z917,Z917⟩,Z2142,Z3756,(R Z6115 u88 88)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6535 u98 98),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1193 32),(R (R Z7319 u88 88) u122 122),(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R u127 (R u79 Z2447 79) 127),(R (R Z4950 u76 76) u86 86)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z6793 u88 88),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z7577 u122 122),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,Z3177,Z5307⟩,⟨⟨Z711,(R Z6993 u98 98),Z711,Z711⟩,(R (R (R Z1918 u97 97) u102 102) u117 117),Z3493,(R (R Z5783 u36 36) u100 100)⟩,⟨⟨Z973,(R Z7176 u82 82),Z973,Z973⟩,(R Z2214 u44 44),Z3832,(R Z6167 u122 122)⟩⟩,⟨⟨⟨Z194,(R Z6600 u122 122),Z194,Z194⟩,⟨(R u26 Z1289 26),Z7423,(R u26 Z1289 26),(R u26 Z1289 26)⟩,(R (R Z2671 u36 36) u50 50),(R Z5039 u76 76)⟩,⟨⟨(R u26 Z475 26),(R (R Z6866 u104 104) u116 116),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1495,(R (R Z7649 u98 98) u116 116),Z1495,Z1495⟩,(R u127 Z3250 127),(R Z5357 u86 86)⟩,⟨⟨(R u15 Z732 15),(R Z7047 u82 82),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2015,Z3591,(R Z5963 u82 82)⟩,⟨⟨Z989,(R (R Z7204 u82 82) u88 88),Z989,Z989⟩,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R Z4579 u36 36) u100 100),(R Z6203 u82 82)⟩⟩,⟨⟨⟨Z275,(R Z6663 u116 116),Z275,Z275⟩,⟨(R u26 Z1305 26),(R Z7504 u88 88),(R u26 Z1305 26),(R u26 Z1305 26)⟩,(R Z2881 u54 54),Z5135⟩,⟨⟨(R u79 Z556 79),(R Z6918 u88 88),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1519 26),(R Z7712 u104 104),(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R u63 Z3270 63),(R Z5412 u86 86)⟩,⟨⟨(R u15 Z759 15),(R Z7097 u98 98),(R u15 Z759 15),(R u15 Z759 15)⟩,(R Z2055 u36 36),Z3651,(R Z6063 u98 98)⟩,⟨⟨(R (R Z1075 u81 81) u117 117),(R (R Z7231 u82 82) u104 104),(R (R Z1075 u81 81) u117 117),(R (R Z1075 u81 81) u117 117)⟩,(R u38 Z2359 38),Z4782,(R Z6294 u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18001 ok18001)
