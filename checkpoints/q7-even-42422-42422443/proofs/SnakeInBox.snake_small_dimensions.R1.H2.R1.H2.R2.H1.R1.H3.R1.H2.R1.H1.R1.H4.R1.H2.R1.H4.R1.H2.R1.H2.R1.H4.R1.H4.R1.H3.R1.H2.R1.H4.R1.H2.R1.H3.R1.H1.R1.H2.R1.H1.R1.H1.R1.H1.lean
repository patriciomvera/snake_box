import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s36092 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 6936723446222775697420) (lf 57349)) (node (lf 1269903) (lf 1008906378532012056) (lf 1098976173398753330) (lf 1269903)) (node (lf 110514274869385) (lf 1135030259721961536) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584210991) (lf 860290894866645042) (lf 7584210991) (lf 7584210991))) (node (node (lf 1188963496369373188) (lf 3506545) (lf 81371108507668) (lf 1188963496369373188)) (node (lf 129205167055019) (lf 918820090991345692) (lf 909835983628353606) (lf 129205167055019)) (node (lf 16174932169) (lf 122606687084582) (lf 16174932169) (lf 16174932169)) (node (lf 16712130743) (lf 122608700588100) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035172900632860393480) (lf 14631067738) (lf 882796790993436708) (lf 10035172900632860393480)) (node (lf 93091568025198314593337364) (lf 16107044928) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 189124053745688) (lf 909832137485139980) (lf 189124053745688) (lf 189124053745688)) (node (lf 909407) (lf 134153237332076) (lf 909407) (lf 909407))) (node (node (lf 1677893641) (lf 918844284810657808) (lf 7748479278952925855782) (lf 1677893641)) (node (lf 68723570810909) (lf 123151745286196) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990887) (lf 122607894986788) (lf 1990887) (lf 1990887)) (node (lf 3326229) (lf 7231952413996934955016) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204359) (lf 3195219) (lf 7305739392490930634764) (lf 1204359)) (node (lf 6509830161) (lf 119860189937688) (lf 7453376419664914595896) (lf 6509830161)) (node (lf 129207314784459) (lf 1008926176720978010) (lf 129207314784459) (lf 129207314784459)) (node (lf 1657395039200723052) (lf 105015306715186) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11476770955) (lf 3416479) (lf 7231925398996240449556) (lf 11476770955)) (node (lf 16040452267) (lf 9298077833243826683932) (lf 1098993765584830546) (lf 16040452267)) (node (lf 1080977173958426768) (lf 801715506838388744) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 136905775554745) (lf 108864469696582) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10805715081) (lf 117661167542358) (lf 97863783039012) (lf 10805715081)) (node (lf 135801968418983) (lf 136353133035596) (lf 135801968418983) (lf 135801968418983)) (node (lf 1126021967331803290) (lf 1099000914021089292) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 9445859000902036996286) (lf 9002641686692668473352) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698111123) (lf 9298140877041540218896) (lf 91266445180966) (lf 14698111123)) (node (lf 1564847) (lf 927841584031465526) (lf 1564847) (lf 1564847)) (node (lf 7315693605) (lf 6376095780) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 7305793433487435923464) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3277149) (lf 882782498953134092) (lf 4630814725)) (node (lf 1315106069256880132) (lf 1080981565829988376) (lf 1098979471933669432) (lf 1315106069256880132)) (node (lf 51132458688525) (lf 9298122895628379537484) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577896691) (lf 101161244287032) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887797112474236461066) (lf 100059182293016) (lf 7231970434992514236436) (lf 9887797112474236461066)) (node (lf 32439284424723) (lf 112161863598126) (lf 32439284424723) (lf 32439284424723)) (node (lf 14698569875) (lf 74773166784520) (lf 14698569875) (lf 14698569875)) (node (lf 16980598971) (lf 122609103241290) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013756563) (lf 79168327057424) (lf 103361341259812) (lf 12013756563)) (node (lf 66524279119897) (lf 136354475212896) (lf 66524279119897) (lf 66524279119897)) (node (lf 1826911) (lf 882786897200971796) (lf 1826911) (lf 1826911)) (node (lf 17248952545) (lf 801715503818375176) (lf 17248952545) (lf 17248952545))) (node (node (lf 85837127663780156267462668) (lf 426008) (lf 7748515309948968140842) (lf 85837127663780156267462668)) (node (lf 1459208065340948484) (lf 9150666024534118629430) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1108016365720617126) (lf 1004403883113906214) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326259) (lf 74774039199752) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9597689991) (lf 3342691) (lf 945832894810177548) (lf 9597689991)) (node (lf 100617059360903) (lf 13423050780) (lf 103361341620284) (lf 100617059360903)) (node (lf 43435743043599) (lf 9150593980134220103758) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936103172250566708) (lf 105015977771068) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5301739535) (lf 10940022812) (lf 9002902902068126203924) (lf 5301739535)) (node (lf 33538661834773) (lf 16912449588) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038389123694614) (lf 122604942032908) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 114852675792889672658419772) (lf 1098993770618060882) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537312389) (lf 9664200720) (lf 7248609316) (lf 10537312389)) (node (lf 138001260109979) (lf 1117002670428586030) (lf 138001260109979) (lf 138001260109979)) (node (lf 876645) (lf 122605479460884) (lf 876645) (lf 876645)) (node (lf 3293449) (lf 9002758780282980319240) (lf 3293449) (lf 3293449))) (node (node (lf 270359) (lf 918829986595848216) (lf 9002857882564526833714) (lf 270359)) (node (lf 12027736550504384708614) (lf 981896874993221696) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250187) (lf 1098983323579875366) (lf 16846250187) (lf 16846250187)) (node (lf 3350935) (lf 666609717912698892) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548869) (lf 3162443) (lf 9002758782482003574796) (lf 548869)) (node (lf 1564823) (lf 13422297112) (lf 7453331383668640809016) (lf 1564823)) (node (lf 1663051) (lf 981896882375311436) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 1004410480989077554) (lf 16175194319) (lf 16175194319))) (node (node (lf 13490004101) (lf 3195253) (lf 6936723450620822208532) (lf 13490004101)) (node (lf 1053944579064422562) (lf 927851484870721564) (lf 108858899759174) (lf 1053944579064422562)) (node (lf 15101173961) (lf 860264503768612872) (lf 15101173961) (lf 15101173961)) (node (lf 16577781943) (lf 107764958199876) (lf 16577781943) (lf 16577781943))) (node (node (lf 1224996691971784712) (lf 15033983072) (lf 91266713174052) (lf 1224996691971784712)) (node (lf 31339772796967) (lf 13826064462) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626206978123) (lf 1004418175020449804) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105583) (lf 630578717038575624) (lf 2105583) (lf 2105583))) (node (node (lf 1269787) (lf 8043699229632225706000) (lf 9002857875967457067046) (lf 1269787)) (node (lf 12685099164) (lf 123158724870196) (lf 12685099164) (lf 12685099164)) (node (lf 1925315) (lf 107758515421220) (lf 1925315) (lf 1925315)) (node (lf 3490077) (lf 828737104401334280) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3342675) (lf 828739304229896204) (lf 1597587)) (node (lf 15100813457) (lf 927853678659469336) (lf 7748542339243313807416) (lf 15100813457)) (node (lf 129206509461643) (lf 1117015866312949856) (lf 129206509461643) (lf 129206509461643)) (node (lf 2105585) (lf 1098976173398679602) (lf 2105585) (lf 2105585))) (node (node (lf 11476885643) (lf 3441023) (lf 801722104512135188) (lf 11476885643)) (node (lf 131403384971431) (lf 8265105201110486532124) (lf 134148204101736) (lf 131403384971431)) (node (lf 1728595) (lf 882780300131205128) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284664) (lf 108858631249990) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1543675923) (lf 136352864600099) (lf 891813885987192868) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 123159127523406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555816989) (lf 860278798225293332) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067553) (lf 6567707497755597504520) (lf 8658067553) (lf 8658067553))) (node (node (lf 1286173) (lf 783712100156669976) (lf 1098969576329019430) (lf 1286173)) (node (lf 11806492703664705601568) (lf 1080963973643763766) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443547845) (lf 14966128676) (lf 16443547845) (lf 16443547845)) (node (lf 3326247) (lf 882780300735184904) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 7453376395475658784780) (lf 10000375941)) (node (lf 30239724199943) (lf 1117012562409111576) (lf 882808888305942588) (lf 30239724199943)) (node (lf 59928551661581) (lf 9298140910026889052236) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880275) (lf 105015709368376) (lf 16577880275) (lf 16577880275))) (node (node (lf 112710479093899) (lf 102259078152216) (lf 846758099980615700) (lf 112710479093899)) (node (lf 102816619585683) (lf 138550143057966) (lf 102816619585683) (lf 102816619585683)) (node (lf 16443400341) (lf 122604674154504) (lf 16443400341) (lf 16443400341)) (node (lf 16846250171) (lf 111057922941002) (lf 16846250171) (lf 16846250171))) (node (node (lf 15944596496403) (lf 963849490866044944) (lf 107759119400996) (lf 15944596496403)) (node (lf 1531963) (lf 138555109113976) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 1004411578487455764) (lf 778319) (lf 778319)) (node (lf 3195139) (lf 891787497707962376) (lf 3195139) (lf 3195139))) (node (node (lf 103914386186381) (lf 1638424) (lf 6936804531906789441586) (lf 103914386186381)) (node (lf 13758963909) (lf 1135017069743407162) (lf 13758963909) (lf 13758963909)) (node (lf 1621357445551800420) (lf 1004410480183771174) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3506485) (lf 1098953083654602760) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11208351879) (lf 3260777) (lf 1098955282677825548) (lf 11208351879)) (node (lf 1368201) (lf 119857237147676) (lf 909834883042984004) (lf 1368201)) (node (lf 12322920488879339913230) (lf 9298140915524447191126) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980582645) (lf 1098983325056270396) (lf 16980582645) (lf 16980582645))) (node (node (lf 9731956875) (lf 548916) (lf 9002920916466635718676) (lf 9731956875)) (node (lf 64324987412501) (lf 113261912113206) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 860285394758287372) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719037) (lf 14966128732) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5838675991) (lf 119856431841296) (lf 6936777503711955402790) (lf 5838675991)) (node (lf 9224227824150619963546) (lf 100059853537332) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942183) (lf 1098983322371915796) (lf 942183) (lf 942183)) (node (lf 3244301) (lf 765686710691774472) (lf 3244301) (lf 3244301))) (node (node (lf 221199) (lf 13422198808) (lf 891810588928819250) (lf 221199)) (node (lf 113812943986823) (lf 1135019264605519936) (lf 113812943986823) (lf 113812943986823)) (node (lf 68727060930667) (lf 882798991828877354) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473729) (lf 828739301008506892) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 286739) (lf 3342667) (lf 6936777489418304241676) (lf 286739)) (node (lf 2214830105) (lf 119852807749656) (lf 9002857885863061717048) (lf 2214830105)) (node (lf 50033081278475) (lf 963883583377424462) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911055) (lf 945860937054306354) (lf 16040911055) (lf 16040911055))) (node (node (lf 1006739467) (lf 3252619) (lf 747678908983590932) (lf 1006739467)) (node (lf 1433647) (lf 1117002669220626460) (lf 111057654480970) (lf 1433647)) (node (lf 15101173905) (lf 666607518017028104) (lf 15101173905) (lf 15101173905)) (node (lf 8121147497) (lf 1098986069003329604) (lf 8121147497) (lf 8121147497))) (node (node (lf 9731956873) (lf 16912769148) (lf 909820588183601188) (lf 9731956873)) (node (lf 93696104730989123407855654) (lf 16107765872) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961242) (lf 76972793782284) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056431) (lf 6936606350433440595976) (lf 2056431) (lf 2056431))) (node (node (lf 3959644179) (lf 9298077826646756917264) (lf 882796792604295206) (lf 3959644179)) (node (lf 16912982172) (lf 1008918473160097844) (lf 16912982172) (lf 16912982172)) (node (lf 8929278100447367282850) (lf 122608834625572) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 7231970428395444469768) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409359877) (lf 3277145) (lf 7305757406889440149516) (lf 1409359877)) (node (lf 319523) (lf 1080976068271767576) (lf 9002920936257845018680) (lf 319523)) (node (lf 8634004080183119200394) (lf 8043708269816829296716) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7852679251) (lf 882810542673657912) (lf 7852679251) (lf 7852679251))) (node (node (lf 1155085) (lf 1335363) (lf 7231952420594004721684) (lf 1155085)) (node (lf 1974417) (lf 9298140883638609985564) (lf 1974417) (lf 1974417)) (node (lf 12470512453668972421186) (lf 1004411577682149384) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2056315) (lf 122608834936902) (lf 2056315) (lf 2056315))) (node (node (lf 3422773267) (lf 1117010368419266646) (lf 101162049536036) (lf 3422773267)) (node (lf 35737953558581) (lf 119861129461846) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725987057741) (lf 1004396185324437524) (lf 68725987057741) (lf 68725987057741)) (node (lf 8657969249) (lf 7305577260705321746440) (lf 8657969249) (lf 8657969249))) (node (node (lf 51129505521685) (lf 918820090991050776) (lf 9002812842170206535722) (lf 51129505521685)) (node (lf 614467) (lf 1117002670965456950) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 134153237332004) (lf 7047274567) (lf 7047274567)) (node (lf 3309867) (lf 891787500258377736) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3490145) (lf 891789699281633292) (lf 1105927)) (node (lf 10847144907794593103878) (lf 1135030259721961496) (lf 891816087560699964) (lf 10847144907794593103878)) (node (lf 12249124504285601103884) (lf 9298239989218691383372) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16309182643) (lf 882810542942093372) (lf 16309182643) (lf 16309182643))) (node (node (lf 702640716170477700) (lf 117653515821080) (lf 7453367392674450538516) (lf 702640716170477700)) (node (lf 1089971177395601554) (lf 1638452) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16376283284) (lf 1098983321566609416) (lf 16376283284) (lf 16376283284)) (node (lf 68727732019293) (lf 115461539463250) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 29138736029701) (lf 702640711002193936) (lf 1098987168514752548) (lf 29138736029701)) (node (lf 94905178124558541550600218) (lf 9150404811357684154414) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827023) (lf 945860935041040404) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 74773770305544) (lf 3293443) (lf 3293443))) (node (node (lf 103914386137229) (lf 14630469656) (lf 828760194145517618) (lf 103914386137229)) (node (lf 13758931077) (lf 9298167921729048674362) (lf 13758931077) (lf 13758931077)) (node (lf 1925227) (lf 1004413778718703654) (lf 1925227) (lf 1925227)) (node (lf 3506487) (lf 6789068428839538032652) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13356032135) (lf 3195245) (lf 828743699055018004) (lf 13356032135)) (node (lf 1400875) (lf 138548935098396) (lf 945863680867319876) (lf 1400875)) (node (lf 16040714439) (lf 9150666042126304673878) (lf 16040714439) (lf 16040714439)) (node (lf 2023543) (lf 1004411581708681284) (lf 2023543) (lf 2023543))) (node (node (lf 13892706443) (lf 12482797626) (lf 81371108966420) (lf 13892706443)) (node (lf 31339638464533) (lf 112162668904506) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553853078) (lf 828739303625916428) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140754468946108) (lf 134148203995228) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 14429642899) (lf 138548129792016) (lf 801732000385220646) (lf 14429642899)) (node (lf 35738222026781) (lf 1008906378532012084) (lf 35738222026781) (lf 35738222026781)) (node (lf 942115) (lf 122606686879780) (lf 942115) (lf 942115)) (node (lf 3375377) (lf 7231925392399170682888) (lf 3375377) (lf 3375377))) (node (node (lf 778255) (lf 123151745187864) (lf 909824988512075826) (lf 778255)) (node (lf 127008023109831) (lf 1008923970718318656) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930637) (lf 1004418177033715754) (lf 68727060930637) (lf 68727060930637)) (node (lf 3178821) (lf 909804095509135372) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 801717706734059532) (lf 1204357)) (node (lf 2214797329) (lf 138546787123224) (lf 882806688208945208) (lf 2214797329)) (node (lf 99740291233316286277107722) (lf 981902379933450326) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1974385) (lf 122607492628530) (lf 1974385) (lf 1974385))) (node (node (lf 2885902347) (lf 3187075) (lf 765693307493105684) (lf 2885902347)) (node (lf 11142328850567594819598) (lf 8043699236229295472668) (lf 1098989367538319434) (lf 11142328850567594819598)) (node (lf 16174882961) (lf 860278797419986952) (lf 16174882961) (lf 16174882961)) (node (lf 8121131065) (lf 1004413780866187334) (lf 8121131065) (lf 8121131065))) (node (node (lf 9731940489) (lf 102265520652346) (lf 882803388063301668) (lf 9731940489)) (node (lf 101717107957911) (lf 117661435084876) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407790235) (lf 105012756578316) (lf 138003407790235) (lf 138003407790235)) (node (lf 2023647) (lf 7748263089678137262088) (lf 2023647) (lf 2023647))) (node (node (lf 10537361547) (lf 8855401004873196158992) (lf 891803991859052582) (lf 10537361547)) (node (lf 516151) (lf 1008923970718318644) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 115461539381284) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 846751502910849032) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 846753702739410956) (lf 2483134469)) (node (lf 1400995) (lf 1008919572671741976) (lf 101162318266424) (lf 1400995)) (node (lf 51132458688581) (lf 8043744298613848326220) (lf 51132458688581) (lf 51132458688581)) (node (lf 8255332435) (lf 1004411580903374904) (lf 8255332435) (lf 8255332435))) (node (node (lf 42333143965709) (lf 548888) (lf 828743701471100948) (lf 42333143965709)) (node (lf 30240126951443) (lf 100067235512366) (lf 30240126951443) (lf 30240126951443)) (node (lf 14698602707) (lf 945860934235734024) (lf 14698602707) (lf 14698602707)) (node (lf 8255135803) (lf 945866985240674378) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013707411) (lf 1135030264486920288) (lf 891816085010481188) (lf 12013707411)) (node (lf 66524816023607) (lf 123159932829786) (lf 66524816023607) (lf 66524816023607)) (node (lf 12839492374438441861196) (lf 860288693830090772) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 17249050865) (lf 666607518889443336) (lf 17249050865) (lf 17249050865))) (node (node (lf 51131384569869) (lf 1080949679992307736) (lf 828755797172748330) (lf 51131384569869)) (node (lf 1663171) (lf 8265069186607118663734) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 1004396186532397094) (lf 16040911015) (lf 16040911015)) (node (lf 3506479) (lf 9002920909869565952008) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764852231) (lf 3195235) (lf 909804097791148044) (lf 4764852231)) (node (lf 15503581351) (lf 10469408796) (lf 945859282015502396) (lf 15503581351)) (node (lf 13758931085) (lf 9150548944137946316878) (lf 13758931085) (lf 13758931085)) (node (lf 13724936103172250681444) (lf 105015977672764) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 918820095354028164) (lf 123158389325848) (lf 9002893894868871446548) (lf 918820095354028164)) (node (lf 31339638579237) (lf 14630469684) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 666609717040283660) (lf 1761367) (lf 1761367)) (node (lf 68727329366077) (lf 115455701016658) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10182836929063844724740) (lf 8264843985735028801552) (lf 115455969345572) (lf 10182836929063844724740)) (node (lf 103916399583387) (lf 927851486078681134) (lf 103916399583387) (lf 103916399583387)) (node (lf 12987084341976450695200) (lf 81370236551188) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178761) (lf 6936723444023752441864) (lf 3178761) (lf 3178761))) (node (node (lf 846764701413228684) (lf 16912449560) (lf 7231970451485188653106) (lf 846764701413228684)) (node (lf 47834057990151) (lf 136352864600128) (lf 47834057990151) (lf 47834057990151)) (node (lf 8255266891) (lf 105014501376038) (lf 8255266891) (lf 8255266891)) (node (lf 3440955) (lf 7453151215494289850380) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13745036271621) (lf 3285391) (lf 909808493555646484) (lf 13745036271621)) (node (lf 10994736881380318601250) (lf 918820090991247388) (lf 1098986069003403332) (lf 10994736881380318601250)) (node (lf 15101190349) (lf 9150666047623862812768) (lf 15101190349) (lf 15101190349)) (node (lf 7986667575) (lf 945863680263340100) (lf 7986667575) (lf 7986667575))) (node (node (lf 7600842263877932630150) (lf 1638595) (lf 1098959680724369428) (lf 7600842263877932630150)) (node (lf 64325524299813) (lf 13690830912) (lf 64325524299813) (lf 64325524299813)) (node (lf 8120885273) (lf 1004410478438940684) (lf 8120885273) (lf 8120885273)) (node (lf 1056879) (lf 14966161512) (lf 1056879) (lf 1056879))) (node (node (lf 963870385950048390) (lf 918813493921480720) (lf 828753597075750950) (lf 963870385950048390)) (node (lf 68723570860061) (lf 109963645501492) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 105015306240036) (lf 1990885) (lf 1990885)) (node (lf 3178773) (lf 801715507442368520) (lf 3178773) (lf 3178773))) (node (node (lf 1319055) (lf 100059853537304) (lf 9002956961756329164850) (lf 1319055)) (node (lf 8486430125394151096454) (lf 1008926169741606976) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788191944845590604) (lf 1098983323848310826) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3293509) (lf 76973061996556) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90117) (lf 3260743) (lf 7231871351402665394188) (lf 90117)) (node (lf 1564827) (lf 1080963973643681816) (lf 1098976173398786098) (lf 1564827)) (node (lf 13490512009) (lf 1117024657037197376) (lf 13490512009) (lf 13490512009)) (node (lf 7449731119) (lf 1004406082942500914) (lf 7449731119) (lf 7449731119))) (node (node (lf 1188963496839159814) (lf 3539313) (lf 1098959680723779604) (lf 1188963496839159814)) (node (lf 129204361715851) (lf 1008892084880932892) (lf 945864779573641286) (lf 129204361715851)) (node (lf 13893181585) (lf 122609640030271) (lf 13893181585) (lf 13893181585)) (node (lf 16577880279) (lf 107764958167108) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035172900632860393480) (lf 15033172003) (lf 945847186716147748) (lf 10035172900632860393480)) (node (lf 93091568007182266614972436) (lf 16643981376) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 189124053827608) (lf 909804096918732812) (lf 189124053827608) (lf 189124053827608)) (node (lf 115457138689183988937637950) (lf 134148204101727) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3825410069) (lf 1008916277358231568) (lf 846767995585265702) (lf 3825410069)) (node (lf 11658900736126696767516) (lf 131948912050228) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1892547) (lf 105015977410596) (lf 1892547) (lf 1892547)) (node (lf 3424537) (lf 7305739390291907379208) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335431) (lf 3227987) (lf 7453313345080875483148) (lf 1335431)) (node (lf 6510092321) (lf 123158724870168) (lf 891813887463702584) (lf 6510092321)) (node (lf 120410282221707) (lf 1117012567778066522) (lf 120410282221707) (lf 120410282221707)) (node (lf 1657395039200723048) (lf 122607492759602) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13624254603) (lf 3539325) (lf 7305712375291212873748) (lf 13624254603)) (node (lf 11745419407) (lf 7896134290838605381660) (lf 7248609372) (lf 11745419407)) (node (lf 1080987069697327248) (lf 1004400582565707784) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 141303956283577) (lf 108858027245638) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1187977) (lf 123158725419104) (lf 1098976173398310948) (lf 1187977)) (node (lf 135801968418967) (lf 138552156323916) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956382669815962) (lf 105013292859412) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105473) (lf 666607514057605128) (lf 2105473) (lf 2105473))) (node (node (lf 12550627467) (lf 9150593946049359642640) (lf 1098969576328888358) (lf 12550627467)) (node (lf 11806208975238779568160) (lf 963870381587300406) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852564549) (lf 14966030372) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 7453367386077380771848) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3293533) (lf 882782499758440460) (lf 9463472261)) (node (lf 10773348927598900822020) (lf 1117010363385823256) (lf 7453367414664683094076) (lf 10773348927598900822020)) (node (lf 59928551710733) (lf 8265123241897275113548) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846332147) (lf 122607895281720) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887797112474035109892) (lf 100066497314840) (lf 7305757411287486660628) (lf 9887797112474035109892)) (node (lf 63225878470707) (lf 113261375242286) (lf 63225878470707) (lf 63225878470707)) (node (lf 8929206034056095482002) (lf 122604674056200) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315739) (lf 111063493050442) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161240211) (lf 819734300642705424) (lf 1098981670956531748) (lf 14161240211)) (node (lf 66524816023577) (lf 138553498501216) (lf 66524816023577) (lf 66524816023577)) (node (lf 794719) (lf 1004410478975811604) (lf 794719) (lf 794719)) (node (lf 1157563659344281824) (lf 828737101985251336) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 85837127663781805736230924) (lf 12214255640) (lf 882798992432857130) (lf 85837127663781805736230924)) (node (lf 11953940561512599404548) (lf 109963645550650) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66528037642343) (lf 860290894061338662) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375413) (lf 1098953083654471688) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10134560903) (lf 3178857) (lf 76972794019852) (lf 10134560903)) (node (lf 127005875364007) (lf 112160655638556) (lf 1098981670956892220) (lf 127005875364007)) (node (lf 12322920488879339946054) (lf 9298167932724164952142) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104933028083) (lf 103361073111100) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301723147) (lf 10469531676) (lf 909808494763917332) (lf 5301723147)) (node (lf 64325524299827) (lf 102266795671606) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804116164807) (lf 860278797688422412) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658288700) (lf 1099000918718709842) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85771907383428) (lf 13422952464) (lf 134148204068900) (lf 85771907383428)) (node (lf 7010609527555859234970) (lf 1135017068938100782) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942181) (lf 105013293449236) (lf 942181) (lf 942181)) (node (lf 3326217) (lf 6789167505832317108232) (lf 3326217) (lf 3326217))) (node (node (lf 270351) (lf 1116988373152940056) (lf 882803389674061874) (lf 270351)) (node (lf 98531217821735768159698950) (lf 1008918473160097856) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250155) (lf 1098969576328912934) (lf 16846250155) (lf 16846250155)) (node (lf 3375425) (lf 9002677717688710758412) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 90119) (lf 3195211) (lf 7305676342096147333132) (lf 90119)) (node (lf 1826967) (lf 112155286831128) (lf 846777891189915704) (lf 1826967)) (node (lf 50033081294923) (lf 1008918480139583564) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194287) (lf 891817741525762098) (lf 16175194287) (lf 16175194287))) (node (node (lf 13490069641) (lf 3277173) (lf 7231871355800711905300) (lf 13490069641)) (node (lf 1053937981793255562) (lf 963880281889751068) (lf 1098987168515063878) (lf 1053937981793255562)) (node (lf 16174915785) (lf 630578720997998600) (lf 16174915785) (lf 16174915785)) (node (lf 16577650871) (lf 107759388057668) (lf 16577650871) (lf 16577650871))) (node (node (lf 1224996691971768328) (lf 16107462768) (lf 1098969576328445988) (lf 1224996691971768328)) (node (lf 30239992635415) (lf 14362935382) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398212635) (lf 105012756447244) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105567) (lf 6124949611188743929864) (lf 2105567) (lf 2105567))) (node (node (lf 1946378259) (lf 8265060158517142978576) (lf 7305793449980110340134) (lf 1946378259)) (node (lf 16912982202) (lf 138551887888436) (lf 16912982202) (lf 16912982202)) (node (lf 1925283) (lf 122608700391460) (lf 1925283) (lf 1925283)) (node (lf 3522845) (lf 828737105206640648) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3539287) (lf 828739304498331660) (lf 7158066364012550996100)) (node (lf 123156108116112) (lf 963882476215304216) (lf 909828285973217336) (lf 123156108116112)) (node (lf 129207314768011) (lf 1135030264822464608) (lf 129207314768011) (lf 129207314768011)) (node (lf 1990771) (lf 1099000916571226162) (lf 1990771) (lf 1990771))) (node (node (lf 13624369291) (lf 3473791) (lf 801722104780570644) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 8855401011470265925660) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 63228026216531) (lf 1004410478170505224) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905708437688) (lf 122608834904134) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1812111379) (lf 1008919577168183374) (lf 909828284765110308) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 131955220676686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605901) (lf 747678908379611156) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658067521) (lf 6789068426640514777096) (lf 8658067521) (lf 8658067521))) (node (node (lf 15944730714125) (lf 85765396856856) (lf 6789203553321033809962) (lf 15944730714125)) (node (lf 11806492703664705568800) (lf 1116992771199598646) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16376438980) (lf 12818677796) (lf 16376438980) (lf 16376438980)) (node (lf 3162411) (lf 882780301003620360) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 7748524300655548481548) (lf 13221601413)) (node (lf 56628540203047) (lf 1135026961187029016) (lf 9002893916859104002108) (lf 56628540203047)) (node (lf 59929625468941) (lf 9150593979034708475980) (lf 59929625468941) (lf 59929625468941)) (node (lf 16577880243) (lf 122607895412792) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321394720901) (lf 107214866432024) (lf 846758100785922068) (lf 86321394720901)) (node (lf 133603213631667) (lf 12214255668) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443285653) (lf 105012488142856) (lf 16443285653) (lf 16443285653)) (node (lf 16846119099) (lf 122609103372362) (lf 16846119099) (lf 16846119099))) (node (node (lf 29138736029715) (lf 1008885487810838544) (lf 107759387836452) (lf 29138736029715)) (node (lf 33539064487979) (lf 837765192095268910) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843423) (lf 909832138022010900) (lf 1843423) (lf 1843423)) (node (lf 3219847) (lf 909801896485879816) (lf 3219847) (lf 3219847))) (node (node (lf 88521223348365) (lf 13690830872) (lf 7231952437086679138354) (lf 88521223348365)) (node (lf 15369576645) (lf 7896125300132025040954) (lf 15369576645) (lf 15369576645)) (node (lf 1621361843598311524) (lf 891817740720455718) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3359031) (lf 666609713080860684) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355835527) (lf 3309929) (lf 1098955282677858316) (lf 13355835527)) (node (lf 12416508041) (lf 123155772080156) (lf 909834883848290372) (lf 12416508041)) (node (lf 13893198023) (lf 8855446079352376918102) (lf 13893198023) (lf 13893198023)) (node (lf 16712114405) (lf 1099000917242314812) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731956871) (lf 12215148598) (lf 945837291782946836) (lf 9731956871)) (node (lf 33538930286629) (lf 131953610063926) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553951430) (lf 801717705861644300) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140754468946164) (lf 12818677852) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 3691175955) (lf 123154966773776) (lf 7231925408891845099558) (lf 3691175955)) (node (lf 9224227823600260169882) (lf 109963377033268) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843843) (lf 1098959680724262932) (lf 843843) (lf 843843)) (node (lf 3260685) (lf 9002776794681489833992) (lf 3260685) (lf 3260685))) (node (node (lf 778267) (lf 112155286732824) (lf 891810590002561074) (lf 778267)) (node (lf 127008023060679) (lf 1008919572671742016) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129722712141) (lf 1004410480452206634) (lf 62129722712141) (lf 62129722712141)) (node (lf 3506497) (lf 846753699786424332) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 7231925394598193938444) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 123151745286168) (lf 7305793459875714990136) (lf 2214830097)) (node (lf 99740291233317385855918146) (lf 981897981886939214) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040911023) (lf 1004418177570586674) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812045835) (lf 3375481) (lf 747678909252026388) (lf 1812045835)) (node (lf 25841409253391) (lf 1135017067730141212) (lf 111057922916426) (lf 25841409253391)) (node (lf 16174915729) (lf 105012487553032) (lf 16174915729) (lf 16174915729)) (node (lf 8658034805) (lf 1099000917779185732) (lf 8658034805) (lf 8658034805))) (node (node (lf 1187983) (lf 117660831105076) (lf 93465468026916) (lf 1187983)) (node (lf 93696104730989123407855638) (lf 16644636792) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 105012756545548) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056415) (lf 7231754255613330292744) (lf 2056415) (lf 2056415))) (node (node (lf 6107127827) (lf 7896134284241535614992) (lf 882796793409601574) (lf 6107127827)) (node (lf 1564735) (lf 1080976068271767604) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 111063492804644) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 7305757404690416893960) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3293529) (lf 7453331359479384997900) (lf 2483101701)) (node (lf 352291) (lf 1117004865827602456) (lf 945857082992246840) (lf 352291)) (node (lf 8634058123378647646346) (lf 8265069198701746569292) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7852679219) (lf 1004410481391730744) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944059559947) (lf 10939924496) (lf 7305739396888977145876) (lf 15944059559947)) (node (lf 16107552912) (lf 9298167905236374257692) (lf 16107552912) (lf 16107552912)) (node (lf 12470404365078690807826) (lf 909832137216704520) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8389615707) (lf 1098987173548294214) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570453523) (lf 1135024766928781398) (lf 101162317971492) (lf 5570453523)) (node (lf 31339772813337) (lf 123159664394326) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555702301) (lf 860285395295158292) (lf 53332555702301) (lf 53332555702301)) (node (lf 8657969217) (lf 7748299118475156291592) (lf 8657969217) (lf 8657969217))) (node (node (lf 33537050976269) (lf 963856087935844376) (lf 7231952432688632627242) (lf 33537050976269)) (node (lf 680003) (lf 1135017069474971702) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 134148203995172) (lf 7047274535) (lf 7047274535)) (node (lf 3326251) (lf 909801897694150664) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 7748542315054057996300) (lf 2617319431)) (node (lf 10847144912192639614982) (lf 1117024657037197336) (lf 909830484996472892) (lf 10847144912192639614982)) (node (lf 13758980293) (lf 9298276018015710412876) (lf 13758980293) (lf 13758980293)) (node (lf 2007157) (lf 882808887433527356) (lf 2007157) (lf 2007157))) (node (node (lf 7526974222789667537028) (lf 117658683621400) (lf 882786896999645204) (lf 7526974222789667537028)) (node (lf 1089973376418857106) (lf 13690830900) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134154513055892) (lf 1098953083654496264) (lf 134154513055892) (lf 134154513055892)) (node (lf 70926889558125) (lf 115455097012306) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 83417800140907063963435012) (lf 900805697044971536) (lf 111056849027108) (lf 83417800140907063963435012)) (node (lf 103916399648939) (lf 7527109347266800336942) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843297) (lf 945837291984273428) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 74774038741000) (lf 3318163) (lf 3318163))) (node (node (lf 6936696433977169445004) (lf 15033171992) (lf 828760194950823986) (lf 6936696433977169445004)) (node (lf 15369543813) (lf 112163608428608) (lf 15369543813) (lf 15369543813)) (node (lf 7315742795) (lf 1004418176765280294) (lf 7315742795) (lf 7315742795)) (node (lf 3522871) (lf 6936642381429482881036) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7305658333200028598407) (lf 3244397) (lf 846758097832935444) (lf 7305658333200028598407)) (node (lf 32438747488267) (lf 783712101364776988) (lf 107759119597636) (lf 32438747488267)) (node (lf 13893165199) (lf 9298276023513268551766) (lf 13893165199) (lf 13893165199)) (node (lf 8121147479) (lf 909834889686761540) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222791) (lf 1335360) (lf 1098959680724238356) (lf 11745222791)) (node (lf 64325255864357) (lf 113262180548666) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798001593970114710) (lf 1004403881369075724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105000128700) (lf 134155384815708) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 12282159239) (lf 819734300642934800) (lf 9002812839971183280166) (lf 12282159239)) (node (lf 68723839311931) (lf 1080963973643681844) (lf 68723839311931) (lf 68723839311931)) (node (lf 106994141370981130044981282) (lf 105014769303588) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457297) (lf 7305712368694143107080) (lf 3457297) (lf 3457297))) (node (node (lf 86441664369572614215221262) (lf 131948911951896) (lf 9002920932959310135346) (lf 86441664369572614215221262)) (node (lf 127008023044231) (lf 1080981565829988416) (lf 127008023044231) (lf 127008023044231)) (node (lf 13429788193594314408036) (lf 93464864456746) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195205) (lf 945832893064970252) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3490127) (lf 9002812825677532119052) (lf 1335429)) (node (lf 4362346521) (lf 112163608428568) (lf 882806689014251576) (lf 4362346521)) (node (lf 99740291233317385788735498) (lf 1008923977697722454) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856946281) (lf 105015306682418) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033517067) (lf 3219847) (lf 9002776801278559600660) (lf 5033517067)) (node (lf 91277957943849737030778894) (lf 8265060165114212745244) (lf 115455700992082) (lf 91277957943849737030778894)) (node (lf 16175079569) (lf 1004393985495842824) (lf 16175079569) (lf 16175079569)) (node (lf 8658034793) (lf 945864786217418822) (lf 8658034793) (lf 8658034793))) (node (node (lf 10805715085) (lf 1116999922454822970) (lf 891810587452260388) (lf 10805715085)) (node (lf 135802102669491) (lf 119860458373196) (lf 135802102669491) (lf 135802102669491)) (node (lf 1126021967331868874) (lf 76973062479884) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2023615) (lf 630578720796672008) (lf 2023615) (lf 2023615))) (node (node (lf 12550643867) (lf 9150548910053085855760) (lf 891803992932794406) (lf 12550643867)) (node (lf 516143) (lf 1135030259721961524) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 115455096930340) (lf 7047258149) (lf 7047258149)) (node (lf 3227941) (lf 846751503716155400) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 846753703007846412) (lf 4630618117)) (node (lf 1466531) (lf 1117005965339246616) (lf 1098979471933538360) (lf 1466531)) (node (lf 59928551710789) (lf 8265105227498765598796) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255332403) (lf 1004413779926663224) (lf 8255332403) (lf 8255332403))) (node (node (lf 42333143932933) (lf 1597464) (lf 828743702276407316) (lf 42333143932933)) (node (lf 63225610018867) (lf 102266258800686) (lf 63225610018867) (lf 63225610018867)) (node (lf 16309215443) (lf 945830694914506760) (lf 16309215443) (lf 16309215443)) (node (lf 16980599027) (lf 945866978798223434) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161191059) (lf 702640708586242064) (lf 945859281344233508) (lf 14161191059)) (node (lf 66524279136281) (lf 131956025983066) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839366271999406604316) (lf 828743701672427540) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 17249050849) (lf 9002677715489687502856) (lf 17249050849) (lf 17249050849))) (node (node (lf 85837127537679366701088780) (lf 1116978477548142616) (lf 9002839863767970807850) (lf 85837127537679366701088780)) (node (lf 1728707) (lf 9150512902146787754038) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 860285396503117862) (lf 16577781959) (lf 16577781959)) (node (lf 3522863) (lf 945830694713180168) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2617434119) (lf 3228003) (lf 9002920912068589207564) (lf 2617434119)) (node (lf 12282290311) (lf 100066027552796) (lf 103361073086524) (lf 12282290311)) (node (lf 112713499443340) (lf 8265123242996786741326) (lf 112713499443340) (lf 112713499443340)) (node (lf 13724936103172250681396) (lf 103360469106748) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 918820095555379332) (lf 136352529055768) (lf 891794096254402580) (lf 918820095555379332)) (node (lf 31339638579221) (lf 15033172020) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839151175) (lf 1004384090159480844) (lf 5839151175) (lf 5839151175)) (node (lf 68727329235005) (lf 122609640210514) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10182836931262867980292) (lf 9297861653864642740240) (lf 6980075556) (lf 10182836931262867980292)) (node (lf 138001394393259) (lf 963880283097710638) (lf 138001394393259) (lf 138001394393259)) (node (lf 17248821409) (lf 122605479362580) (lf 17248821409) (lf 17248821409)) (node (lf 3211529) (lf 7231871349203642138632) (lf 3211529) (lf 3211529))) (node (node (lf 846763051944411276) (lf 95661001654296) (lf 846774592655032370) (lf 846763051944411276)) (node (lf 12027736550504854511682) (lf 138551887888448) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7181262891) (lf 91266445205542) (lf 7181262891) (lf 7181262891)) (node (lf 3506491) (lf 7748299120674179547148) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9739988966106397196292) (lf 3375473) (lf 945837291111481364) (lf 9739988966106397196292)) (node (lf 10994736874783047434250) (lf 1008892084880834588) (lf 1098986069003436100) (lf 10994736874783047434250)) (node (lf 16174932173) (lf 9298276029010826690656) (lf 16174932173) (lf 16174932173)) (node (lf 16712130803) (lf 1004418178778546244) (lf 16712130803) (lf 16712130803))) (node (node (lf 1187857) (lf 13691543628) (lf 765703198936973348) (lf 1187857)) (node (lf 64325524299797) (lf 13825065024) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120967193) (lf 891817738975625228) (lf 8120967193) (lf 8120967193)) (node (lf 1056863) (lf 134153237332072) (lf 1056863) (lf 1056863))) (node (node (lf 1677910037) (lf 819734301314039824) (lf 828753598149492774) (lf 1677910037)) (node (lf 35738221977629) (lf 13422297140) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876163) (lf 97862910623780) (lf 1876163) (lf 1876163)) (node (lf 3195157) (lf 801715507710803976) (lf 3195157) (lf 3195157))) (node (node (lf 1564833) (lf 109963377033240) (lf 97863514947634) (lf 1564833)) (node (lf 8486466154191170060422) (lf 1135026961187029056) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788193594314358860) (lf 1099000916034355242) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3342661) (lf 1098955282677268492) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 7305658327697637818380) (lf 155653)) (node (lf 1826971) (lf 1116992771199516696) (lf 7231970454783723536440) (lf 1826971)) (node (lf 13490495625) (lf 1135043453861691456) (lf 13490495625) (lf 13490495625)) (node (lf 16175194347) (lf 882810542271004722) (lf 16175194347) (lf 16175194347))) (node (node (lf 1188963496839159812) (lf 3424627) (lf 6272640663966070390804) (lf 1188963496839159812)) (node (lf 129205167022219) (lf 1116978477548437532) (lf 108858631225414) (lf 129205167022219)) (node (lf 16175079631) (lf 14966030399) (lf 16175079631) (lf 16175079631)) (node (lf 16577880247) (lf 107759119622212) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224988445433233416) (lf 15033720928) (lf 91265639432228) (lf 1224988445433233416)) (node (lf 93091568025198314593222676) (lf 16912449600) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1794139) (lf 1004413776973873164) (lf 1794139) (lf 1794139)) (node (lf 2105595) (lf 134155384815724) (lf 2105595) (lf 2105595))) (node (node (lf 3825410057) (lf 7600977371862391160848) (lf 846767996390572070) (lf 3825410057)) (node (lf 11658900736126696718364) (lf 136347495432244) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1892515) (lf 122608163455012) (lf 1892515) (lf 1892515)) (node (lf 3391773) (lf 7453313342881852227592) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204363) (lf 3277139) (lf 7748461250260765179916) (lf 1204363)) (node (lf 10805813393) (lf 136352864600088) (lf 891813888537444408) (lf 10805813393)) (node (lf 129206375243915) (lf 1135026966287581274) (lf 129206375243915) (lf 129206375243915)) (node (lf 1657395039200706664) (lf 1098976173398417458) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 11476787339) (lf 3359103) (lf 7453286327881157722132) (lf 11476787339)) (node (lf 16040452263) (lf 8265069172313467502620) (lf 134148204068956) (lf 16040452263)) (node (lf 1080987069697294480) (lf 860288693024784392) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 140754200477940) (lf 122608834805830) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1319057) (lf 123158725681248) (lf 846777889042399268) (lf 1319057)) (node (lf 7010591510958326464662) (lf 117661569302606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555817037) (lf 81370236092436) (lf 53332555817037) (lf 53332555817037)) (node (lf 8658067577) (lf 6124985639985762959368) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111115) (lf 9298167898639304491024) (lf 91266713714726) (lf 14698111115)) (node (lf 11806492703664705601592) (lf 981884780365217846) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564517) (lf 12818645028) (lf 7852564517) (lf 7852564517)) (node (lf 3211559) (lf 7748515291257270468616) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3342685) (lf 882782500026875916) (lf 10000343173)) (node (lf 10773348927598900822020) (lf 1135024762163740696) (lf 882808887232200764) (lf 10773348927598900822020)) (node (lf 59929625468997) (lf 8855419052257054507084) (lf 59929625468997) (lf 59929625468997)) (node (lf 16443662547) (lf 105015709335608) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887797112474236461060) (lf 100060054863896) (lf 7453331363877431509012) (lf 9887797112474236461060)) (node (lf 92487031301390908245950482) (lf 119858445107246) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443400389) (lf 105012488110088) (lf 16443400389) (lf 16443400389)) (node (lf 16846315707) (lf 111057654505546) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161436819) (lf 79169132363792) (lf 909834881834975268) (lf 14161436819)) (node (lf 16711622839) (lf 136355548954736) (lf 16711622839) (lf 16711622839)) (node (lf 778331) (lf 891817739512496148) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 846751500763168776) (lf 3162371) (lf 3162371))) (node (node (lf 86322065875085) (lf 12482723864) (lf 93465468436522) (lf 86322065875085)) (node (lf 1459221259480481796) (lf 1008916280176803898) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282196226605860044900) (lf 1004406082137194534) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391797) (lf 74774039298056) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208302727) (lf 3211625) (lf 76973062455308) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 113260167282716) (lf 1098981670956924988) (lf 8486322024707295297670)) (node (lf 12322848423038629232654) (lf 8265123247394833252438) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16712114419) (lf 103361341546556) (lf 16712114419) (lf 16712114419))) (node (node (lf 5301723143) (lf 11678277678) (lf 909808495569223700) (lf 5301723143)) (node (lf 29140480991253) (lf 12214337590) (lf 29140480991253) (lf 29140480991253)) (node (lf 118211661586583) (lf 1004393985764278284) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672121417788) (lf 12818645084) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237015) (lf 112159850332176) (lf 134148204101668) (lf 1237015)) (node (lf 9224227824150620029098) (lf 8265069182209072152622) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 827459) (lf 81371108990996) (lf 827459) (lf 827459)) (node (lf 3178765) (lf 7231889363602151653384) (lf 3178765) (lf 3178765))) (node (node (lf 778273) (lf 100059182432280) (lf 882803390479368242) (lf 778273)) (node (lf 118211393167559) (lf 1080976068271767616) (lf 118211393167559) (lf 118211393167559)) (node (lf 15772246187) (lf 1099000915765919782) (lf 15772246187) (lf 15772246187)) (node (lf 3408193) (lf 747674506507878412) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155655) (lf 3244363) (lf 765688909446594572) (lf 155655)) (node (lf 8191210140627507527822) (lf 113254932676632) (lf 846777891995222072) (lf 8191210140627507527822)) (node (lf 58829174317131) (lf 1117004871196672076) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040943823) (lf 1004411580500721714) (lf 16040943823) (lf 16040943823))) (node (node (lf 900799099506311300) (lf 3309941) (lf 7305658332095684329492) (lf 900799099506311300)) (node (lf 1053944578863022218) (lf 981894680399265820) (lf 945866978596896842) (lf 1053944578863022218)) (node (lf 13758963857) (lf 1004379691844468744) (lf 13758963857) (lf 13758963857)) (node (lf 9150697582724241866934) (lf 122608700719172) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731956877) (lf 16644333688) (lf 828755793682972708) (lf 9731956877)) (node (lf 65424633258023) (lf 14631370842) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961290) (lf 76972190040076) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105535) (lf 6567671468958578475016) (lf 2105535) (lf 2105535))) (node (node (lf 3959660571) (lf 8855355968876922372112) (lf 7453367402570055188518) (lf 3959660571)) (node (lf 138551150198940) (lf 927853678659469364) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990851) (lf 108864469516324) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 828737105475076104) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3178841) (lf 9002839847275296391180) (lf 1089541)) (node (lf 1335331) (lf 981896874993221656) (lf 909828286778523704) (lf 1335331)) (node (lf 8634058124478226456770) (lf 1135043458961997944) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7986913395) (lf 1004406083345154104) (lf 7986913395) (lf 7986913395))) (node (node (lf 13624500363) (lf 3506559) (lf 9002812830075578630164) (lf 13624500363)) (node (lf 1433745) (lf 9298122869240100470812) (lf 1433745) (lf 1433745)) (node (lf 50033618214931) (lf 891817738707189768) (lf 50033618214931) (lf 50033618214931)) (node (lf 140754200477880) (lf 108864469827654) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 3422724115) (lf 981902379597906006) (lf 945857082320945188) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 136353267253326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398229021) (lf 1004393986301149204) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658034785) (lf 6936642379230459625480) (lf 8658034785) (lf 8658034785))) (node (node (lf 51129237069845) (lf 85766202163224) (lf 6936777505910978658346) (lf 51129237069845)) (node (lf 565315) (lf 1135007169977516086) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 7248535588) (lf 1892455) (lf 1892455)) (node (lf 3195179) (lf 9002893888271801679880) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 891789698207891468) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 1080987063388209176) (lf 891816086486958140) (lf 10846928735012479320070)) (node (lf 12249052438445024641036) (lf 9298167931624653324364) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16846315731) (lf 1098983324787834936) (lf 16846315731) (lf 16846315731))) (node (node (lf 112710479126669) (lf 4295254040) (lf 846758101054357524) (lf 112710479126669)) (node (lf 837769598262853778) (lf 12482723892) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16376283332) (lf 74774039224328) (lf 16376283332) (lf 16376283332)) (node (lf 9298289549712696230074) (lf 1098989367538212938) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 15944596496389) (lf 1116971880478343184) (lf 1098986069003108388) (lf 15944596496389)) (node (lf 67623924949035) (lf 95661807009838) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827035) (lf 909808494965243924) (lf 1827035) (lf 1827035)) (node (lf 3227907) (lf 945830694041714696) (lf 3227907) (lf 3227907))) (node (node (lf 103914654638229) (lf 13825064984) (lf 7305739413381651562546) (lf 103914654638229)) (node (lf 13490495621) (lf 8265069188806141919290) (lf 13490495621) (lf 13490495621)) (node (lf 1621361844068098150) (lf 1004411579695415334) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3408183) (lf 6124985642184786214924) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208417415) (lf 3342697) (lf 747678904554389524) (lf 11208417415)) (node (lf 1515657) (lf 131951865233436) (lf 909834884116725828) (lf 1515657)) (node (lf 16040714443) (lf 9150593984532266614870) (lf 16040714443) (lf 16040714443)) (node (lf 16980549861) (lf 891820491177246788) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892722831) (lf 12214362166) (lf 945837292588253204) (lf 13892722831)) (node (lf 33538930286613) (lf 12482773050) (lf 33538930286613) (lf 33538930286613)) (node (lf 999917328870719638) (lf 1004400582834143244) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153060609606975676) (lf 7248535644) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 5838921751) (lf 131951059927056) (lf 7305712385186817523750) (lf 5838921751)) (node (lf 1548349) (lf 918834384642424884) (lf 1548349) (lf 1548349)) (node (lf 843811) (lf 1099000914557960212) (lf 843811) (lf 843811)) (node (lf 3293453) (lf 6789203534629336137736) (lf 3293453) (lf 3293453))) (node (node (lf 188431) (lf 117653515960344) (lf 9002902918560800620594) (lf 188431)) (node (lf 118210990497927) (lf 1117005965339246656) (lf 118210990497927) (lf 118210990497927)) (node (lf 68727060930661) (lf 1004411579963850794) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522881) (lf 882782497342259212) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3359055) (lf 7305712370893166362636) (lf 1106053)) (node (lf 4362346525) (lf 131948912050200) (lf 7453367412465659838520) (lf 4362346525)) (node (lf 99739700883462732043010058) (lf 1008919579651211342) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040714415) (lf 105015306584114) (lf 16040714415) (lf 16040714415))) (node (node (lf 2885787659) (lf 3424633) (lf 9002758786880050085908) (lf 2885787659)) (node (lf 61026049810471) (lf 7600977378459460927516) (lf 111057923014730) (lf 61026049810471)) (node (lf 16175079625) (lf 74773166325768) (lf 16175079625) (lf 16175079625)) (node (lf 8121131113) (lf 909835989198389318) (lf 8121131113) (lf 8121131113))) (node (node (lf 88520417976457) (lf 123158389325876) (lf 828760191729549348) (lf 88520417976457)) (node (lf 93696104730989123407757334) (lf 16913072252) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 76972794044428) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056383) (lf 7305541231908302716936) (lf 2056383) (lf 2056383))) (node (node (lf 6107389979) (lf 8265069165716397735952) (lf 882796793678037030) (lf 6107389979)) (node (lf 532543) (lf 1135019264605519924) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 111057050353700) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 7453331357280361742344) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3342681) (lf 7748479264659274694668) (lf 4630585349)) (node (lf 417827) (lf 1135019264605519896) (lf 945857084065988664) (lf 417827)) (node (lf 8634058124478159274122) (lf 9150512914241415659596) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986896979) (lf 891817741928415288) (lf 7986896979) (lf 7986896979))) (node (node (lf 42333143932939) (lf 286744) (lf 7453313349478921994260) (lf 42333143932939)) (node (lf 1466419) (lf 9150666010240467468316) (lf 1466419) (lf 1466419)) (node (lf 12470512451469747699730) (lf 909801897895477256) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8389615675) (lf 1098987168514957382) (lf 8389615675) (lf 8389615675))) (node (node (lf 10134659219) (lf 1008926176385433690) (lf 1098979471933243428) (lf 10134659219)) (node (lf 66524279136309) (lf 131955757547606) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057693) (lf 801722103908155412) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657838145) (lf 666607517815701512) (lf 8657838145) (lf 8657838145))) (node (node (lf 51129237020685) (lf 981870486713761816) (lf 828755796099006506) (lf 51129237020685)) (node (lf 1614019) (lf 7896125297933001785398) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 134155384815652) (lf 6912794663) (lf 6912794663)) (node (lf 3359023) (lf 909801898499457032) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764803079) (lf 3539297) (lf 909804096717406220) (lf 4764803079)) (node (lf 12282355879) (lf 1135043453861691416) (lf 909830485801779260) (lf 12282355879)) (node (lf 13758980237) (lf 8043744299713359953998) (lf 13758980237) (lf 13758980237)) (node (lf 68727597867123) (lf 1004410481660166204) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 918813498284261508) (lf 117660831105048) (lf 882786897804951572) (lf 918813498284261508)) (node (lf 8929061901273685835922) (lf 13825065012) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134154513055892) (lf 1099000913752653832) (lf 134154513055892) (lf 134154513055892)) (node (lf 70926889492573) (lf 122609640112210) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10182728842672787832836) (lf 7526974222785304559632) (lf 111057654333476) (lf 10182728842672787832836)) (node (lf 103916399648923) (lf 1116988373153087534) (lf 103916399648923) (lf 103916399648923)) (node (lf 8657838173) (lf 1004418175557320724) (lf 8657838173) (lf 8657838173)) (node (lf 3326211) (lf 1098953083654012936) (lf 3326211) (lf 3326211))) (node (node (lf 720662262378037388) (lf 16107044888) (lf 828760195219259442) (lf 720662262378037388)) (node (lf 8412634141899923931268) (lf 117661166649408) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315742763) (lf 105014501277734) (lf 7315742763) (lf 7315742763)) (node (lf 3359035) (lf 7231790286609372577804) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3260781) (lf 882786895388770324) (lf 1122313)) (node (lf 58827831894059) (lf 900815593455075356) (lf 107759388033092) (lf 58827831894059)) (node (lf 8781650092016033906830) (lf 9150593986731289870426) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147447) (lf 909834883244310596) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706439) (lf 1597504) (lf 81371109064724) (lf 13892706439)) (node (lf 64325255864341) (lf 138550948364346) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120967255) (lf 882810539720867852) (lf 8120967255) (lf 8120967255)) (node (lf 140754468896956) (lf 12818677864) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 14429642887) (lf 837748699420852240) (lf 7231952430489609371686) (lf 14429642887)) (node (lf 33539064504349) (lf 1116992771199516724) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892581) (lf 93464864047140) (lf 1892581) (lf 1892581)) (node (lf 3490065) (lf 7748434226463977652232) (lf 3490065) (lf 3490065))) (node (node (lf 1319067) (lf 136347495333912) (lf 945853784457363506) (lf 1319067)) (node (lf 8486466157489772093634) (lf 1117010363385823296) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429734148749317144652) (lf 122606955757610) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3227973) (lf 76971988254732) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3539279) (lf 6936804511016068513804) (lf 1597573)) (node (lf 6509830169) (lf 113263120072728) (lf 882806689282687032) (lf 6509830169)) (node (lf 120410416455883) (lf 1117010368754810966) (lf 120410416455883) (lf 120410416455883)) (node (lf 70926084186217) (lf 97863514972210) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9597722763) (lf 3375485) (lf 6789203541226405904404) (lf 9597722763)) (node (lf 11745452199) (lf 8855355975473992138780) (lf 115455969427538) (lf 11745452199)) (node (lf 1080987069697327304) (lf 860280996443275272) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 8121032761) (lf 945864779774967878) (lf 8121032761) (lf 8121032761))) (node (node (lf 10805715085) (lf 113263120769102) (lf 97862709297188) (lf 10805715085)) (node (lf 135802102669479) (lf 123158993305676) (lf 135802102669479) (lf 135802102669479)) (node (lf 999919527894007962) (lf 122604942622732) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1958111) (lf 630578721601978376) (lf 1958111) (lf 1958111))) (node (node (lf 14698127515) (lf 9298122862643030704144) (lf 9002902911963730853926) (lf 14698127515)) (node (lf 1564859) (lf 109963377115190) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 122609640030244) (lf 7852630117) (lf 7852630117)) (node (lf 3260709) (lf 846751503984590856) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3178845) (lf 9002857861673805905932) (lf 2483200005)) (node (lf 1315079680977813508) (lf 981902372551442456) (lf 101162318364728) (lf 1315079680977813508)) (node (lf 42336231399437) (lf 8855401037858544992332) (lf 42336231399437) (lf 42336231399437)) (node (lf 7718199347) (lf 945860937456959544) (lf 7718199347) (lf 7718199347))) (node (node (lf 81000833945388945089052676) (lf 95660598911000) (lf 828743702544842772) (lf 81000833945388945089052676)) (node (lf 32439150206995) (lf 11677466670) (lf 32439150206995) (lf 32439150206995)) (node (lf 14430134419) (lf 1004418174752014344) (lf 14430134419) (lf 14430134419)) (node (lf 16980599019) (lf 1004418179181199434) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013723795) (lf 9663873040) (lf 103360267517988) (lf 12013723795)) (node (lf 35737953542169) (lf 138553095848026) (lf 35737953542169) (lf 35737953542169)) (node (lf 12839492374438441861148) (lf 1004406080929234964) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17249018097) (lf 747672307484622856) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127663781805736280084) (lf 1134992876326060056) (lf 846770195413827626) (lf 85837127663781805736280084)) (node (lf 1613893) (lf 9150548930943806783542) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 1004400584578973734) (lf 16577781927) (lf 16577781927)) (node (lf 3162419) (lf 945830695786921992) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4764917767) (lf 3260771) (lf 945832893736435724) (lf 4764917767)) (node (lf 15503646887) (lf 102265050841116) (lf 103361341521980) (lf 15503646887)) (node (lf 1695823) (lf 8855419053356566134862) (lf 1695823) (lf 1695823)) (node (lf 13724918087124272316468) (lf 122608163717180) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1171471) (lf 138551552344088) (lf 891794097059708948) (lf 1171471)) (node (lf 64325255864371) (lf 16107044916) (lf 64325255864371) (lf 64325255864371)) (node (lf 7986667591) (lf 105012755988492) (lf 7986667591) (lf 7986667591)) (node (lf 68726792364093) (lf 115455969452114) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10182836931263069331460) (lf 95667175669776) (lf 7248511012) (lf 10182836931263069331460)) (node (lf 102816351084699) (lf 981894681607225390) (lf 102816351084699) (lf 102816351084699)) (node (lf 140752589668512) (lf 105013293416468) (lf 140752589668512) (lf 140752589668512)) (node (lf 3227913) (lf 747672311108517896) (lf 3227913) (lf 3227913))) (node (node (lf 846764701413179532) (lf 819750793317302296) (lf 846774593460338738) (lf 846764701413179532)) (node (lf 12027664488512300269574) (lf 927853678659469376) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943819) (lf 122606687420454) (lf 16040943819) (lf 16040943819)) (node (lf 3522875) (lf 666609716838957068) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9739988966106397196292) (lf 3457393) (lf 81370034765844) (lf 9739988966106397196292)) (node (lf 10994736881380117200906) (lf 1134992876326256668) (lf 909835982554611782) (lf 10994736881380117200906)) (node (lf 13893214353) (lf 122605479125012) (lf 13893214353) (lf 13893214353)) (node (lf 16712130791) (lf 107764958068804) (lf 16712130791) (lf 16712130791))) (node (node (lf 9346855575561) (lf 13825761358) (lf 828753594659684388) (lf 9346855575561)) (node (lf 64324987297813) (lf 14362001472) (lf 64324987297813) (lf 64324987297813)) (node (lf 189124053827670) (lf 891789698409218060) (lf 189124053827670) (lf 189124053827670)) (node (lf 1007735) (lf 134148204068959) (lf 1007735) (lf 1007735))) (node (node (lf 1677910025) (lf 1008885487811166224) (lf 9002839861568947552294) (lf 1677910025)) (node (lf 68723839311925) (lf 112155286831156) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876131) (lf 122607492284452) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 9002812823478508863496) (lf 3277077) (lf 3277077))) (node (node (lf 1826977) (lf 918834384642424856) (lf 97863783383090) (lf 1826977)) (node (lf 8486466157489704943750) (lf 1080987063388209216) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 860288695843356722) (lf 1957999) (lf 1957999)) (node (lf 3162439) (lf 6567788564747913576460) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 747674510937079820) (lf 286725)) (node (lf 1237135) (lf 918836583665713176) (lf 7305757431078695960632) (lf 1237135)) (node (lf 110514207752328) (lf 963882483865796684) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175194343) (lf 882803389875388466) (lf 16175194343) (lf 16175194343))) (node (node (lf 13490004103) (lf 3178869) (lf 6567788569145960087572) (lf 13490004103)) (node (lf 837765199679471754) (lf 918844285615964188) (lf 108858899660870) (lf 837765199679471754)) (node (lf 15101190289) (lf 134155384815679) (lf 15101190289) (lf 15101190289)) (node (lf 16577781975) (lf 122608700686404) (lf 16577781975) (lf 16577781975))) (node (node (lf 1224996691971784716) (lf 15033172035) (lf 91266444738596) (lf 1224996691971784716)) (node (lf 1499191) (lf 13691846732) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 945832893937762316) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105591) (lf 5460866824533992112136) (lf 2105591) (lf 2105591))) (node (node (lf 84626873552489231146975240) (lf 7896125277042280857616) (lf 846767996659007526) (lf 84626873552489231146975240)) (node (lf 139100906021021) (lf 117661166649396) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990891) (lf 107764957872164) (lf 1990891) (lf 1990891)) (node (lf 3473693) (lf 7748461248061741924360) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335435) (lf 3293523) (lf 828739303424589836) (lf 1335435)) (node (lf 15100813469) (lf 138551887888408) (lf 9002902921859335503928) (lf 15100813469)) (node (lf 129207314800843) (lf 1080987069293920352) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974511) (lf 1098983324385181746) (lf 1974511) (lf 1974511))) (node (node (lf 13624270987) (lf 3383707) (lf 801722103706828820) (lf 13624270987)) (node (lf 16040452239) (lf 8043744272225569259548) (lf 134148204101724) (lf 16040452239)) (node (lf 1080987069563076752) (lf 882810539452432392) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 1153058410315284664) (lf 108864469794886) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1204243) (lf 131954818441328) (lf 882806686598234148) (lf 1204243)) (node (lf 9076653869361651925158) (lf 119860592590926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057755) (lf 122605478903828) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067569) (lf 6272559592575707807752) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698373275) (lf 10469212184) (lf 1098969576328986662) (lf 14698373275)) (node (lf 96718788228421268288241696) (lf 1008906378532094006) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6778560549) (lf 6980100132) (lf 6778560549) (lf 6778560549)) (node (lf 3309863) (lf 882780299929878536) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 9002893890470824935436) (lf 13221568645)) (node (lf 1368103) (lf 1008926169741606936) (lf 882808888037507132) (lf 1368103)) (node (lf 51132458639373) (lf 9150566957436944203852) (lf 51132458639373) (lf 51132458639373)) (node (lf 16443662515) (lf 122607895380024) (lf 16443662515) (lf 16443662515))) (node (node (lf 86321394720907) (lf 107214597963800) (lf 7748479269057321205780) (lf 86321394720907)) (node (lf 92487031319405306755432466) (lf 123156980039726) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14161584277) (lf 74773770788872) (lf 14161584277) (lf 14161584277)) (node (lf 16846250203) (lf 122609103339594) (lf 16846250203) (lf 16846250203))) (node (node (lf 1220629) (lf 918813493921251344) (lf 107758314094628) (lf 1220629)) (node (lf 16644513974) (lf 138554572243056) (lf 16644513974) (lf 16644513974)) (node (lf 778327) (lf 891794096455729172) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 882780298319003656) (lf 3187075) (lf 3187075))) (node (node (lf 103914386186389) (lf 524312) (lf 1098971775352242218) (lf 103914386186389)) (node (lf 11953940561512599404548) (lf 1117002671233892410) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282196226605860044900) (lf 882810541465698342) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3424565) (lf 1098953083654569992) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355786375) (lf 3228009) (lf 76973062553612) (lf 13355786375)) (node (lf 1515687) (lf 117658213859356) (lf 891820485338775620) (lf 1515687)) (node (lf 12322920488879339945998) (lf 9150566962934502342742) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980549875) (lf 122608163848252) (lf 16980549875) (lf 16980549875))) (node (node (lf 5301985295) (lf 1335348) (lf 909808495837659156) (lf 5301985295)) (node (lf 64324987412517) (lf 13423263798) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164759) (lf 860280996711710732) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067245757) (lf 6980100188) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3691192343) (lf 113259361976336) (lf 7231889380094826070054) (lf 3691192343)) (node (lf 9224227824150620029082) (lf 837769590141796404) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876647) (lf 122605479493652) (lf 876647) (lf 876647)) (node (lf 3195149) (lf 7748398197666958622728) (lf 3195149) (lf 3195149))) (node (node (lf 221207) (lf 4295393304) (lf 9002893911361545863218) (lf 221207)) (node (lf 127007486189767) (lf 1117004865827602496) (lf 127007486189767) (lf 127007486189767)) (node (lf 1126030764498567338) (lf 882810541734133802) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3440961) (lf 801717702841630732) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155659) (lf 3260747) (lf 6789203536828359393292) (lf 155659)) (node (lf 1318945) (lf 117653516058648) (lf 846777892263657528) (lf 1318945)) (node (lf 58829979639883) (lf 1135019269706186828) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943791) (lf 909832140035276850) (lf 16040943791) (lf 16040943791))) (node (node (lf 1138699) (lf 3342709) (lf 747678908178284564) (lf 1138699)) (node (lf 8633913991695749628042) (lf 1008916278163537948) (lf 945866979402203210) (lf 8633913991695749628042)) (node (lf 16175079629) (lf 860268901815189512) (lf 16175079629) (lf 16175079629)) (node (lf 2039929) (lf 1098986074036666436) (lf 2039929) (lf 2039929))) (node (node (lf 9731956877) (lf 16644595832) (lf 882798990016725028) (lf 9731956877)) (node (lf 65424633159703) (lf 15034024032) (lf 65424633159703) (lf 65424633159703)) (node (lf 104575551798932480008470554) (lf 122604942491660) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056439) (lf 6789032397843495747592) (lf 2056439) (lf 2056439))) (node (node (lf 6107144219) (lf 9150503874056812068880) (lf 7748515307749944885286) (lf 6107144219)) (node (lf 138551150198940) (lf 963882476215304244) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990819) (lf 108858027065380) (lf 1990819) (lf 1990819)) (node (lf 3408159) (lf 9002839845076273135624) (lf 3408159) (lf 3408159)))) (node (node (node (lf 872488965) (lf 3211609) (lf 7231970430594467725324) (lf 872488965)) (node (lf 303139) (lf 1008918473160097816) (lf 909828287046959160) (lf 303139)) (node (lf 8043708269824413548682) (lf 7896134317226884448332) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8255348851) (lf 882806686598291512) (lf 8255348851) (lf 8255348851))) (node (node (lf 7453250302387237781643) (lf 3539327) (lf 6936804515414115024916) (lf 7453250302387237781643)) (node (lf 1974447) (lf 8265123215508996046876) (lf 1974447) (lf 1974447)) (node (lf 63227757748243) (lf 891787499385962504) (lf 63227757748243) (lf 63227757748243)) (node (lf 140754200461496) (lf 108858899685446) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 5570207763) (lf 1008923977362178134) (lf 101161244229668) (lf 5570207763)) (node (lf 1515577) (lf 138552290541646) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 765693306889125908) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034753) (lf 7231790284410349322248) (lf 8658034753) (lf 8658034753))) (node (node (lf 18143888187405) (lf 109961631989784) (lf 801734199140040746) (lf 18143888187405)) (node (lf 581699) (lf 1008916279908368438) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 14966161444) (lf 7449944167) (lf 7449944167)) (node (lf 3244331) (lf 891787499184635912) (lf 3244331) (lf 3244331)))) (node (node (node (lf 882786900221427845) (lf 3473761) (lf 891789699013197836) (lf 882786900221427845)) (node (lf 10847144912193109418018) (lf 1117015860944044056) (lf 891816087292264508) (lf 10847144912193109418018)) (node (lf 12249124504285601153036) (lf 9150666036628746534988) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16846315699) (lf 1099000916973879352) (lf 16846315699) (lf 16846315699))) (node (node (lf 112710479093893) (lf 13422059544) (lf 9002857866071852417044) (lf 112710479093893)) (node (lf 1089973376620322978) (lf 524340) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14094467220) (lf 122604674187272) (lf 14094467220) (lf 14094467220)) (node (lf 2072701) (lf 1099000918181838922) (lf 2072701) (lf 2072701))) (node (node (lf 29139004497941) (lf 85771570872336) (lf 108858899480612) (lf 29139004497941)) (node (lf 94905178124558541550665754) (lf 819750793988456494) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827031) (lf 1004413777510744084) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 74772964999176) (lf 3285391) (lf 3285391))) (node (node (lf 103914654638221) (lf 14362001432) (lf 7453313365971596410930) (lf 103914654638221)) (node (lf 15369609413) (lf 9298140900131284402234) (lf 15369609413) (lf 15369609413)) (node (lf 1621361844068098148) (lf 909832139229970470) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3424567) (lf 6567707499954620760076) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355901063) (lf 3178861) (lf 801722100888141844) (lf 13355901063)) (node (lf 12349390984) (lf 136349911810076) (lf 9002920942854914785348) (lf 12349390984)) (node (lf 13893197967) (lf 9298167937122211463254) (lf 13893197967) (lf 13893197967)) (node (lf 1135043461982863588) (lf 891820484734795844) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11745222795) (lf 12483584058) (lf 81370840530964) (lf 11745222795)) (node (lf 64325524332597) (lf 13423296570) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108007568553951382) (lf 860288693293219852) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153060609606975676) (lf 14966161500) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12282159251) (lf 136349106503696) (lf 801732000116785190) (lf 12282159251)) (node (lf 35738222026805) (lf 963870381587218484) (lf 35738222026805) (lf 35738222026805)) (node (lf 942187) (lf 105014500835364) (lf 942187) (lf 942187)) (node (lf 3326221) (lf 6936777487219280986120) (lf 3326221) (lf 3326221))) (node (node (lf 778263) (lf 119852807651352) (lf 909824987438334002) (lf 778263)) (node (lf 127007083520135) (lf 981902372551442496) (lf 127007083520135) (lf 127007083520135)) (node (lf 62129722662989) (lf 909832139498405930) (lf 62129722662989) (lf 62129722662989)) (node (lf 3547567) (lf 891789696731217932) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3408207) (lf 801717706465624076) (lf 1138821)) (node (lf 6509830173) (lf 136347495432216) (lf 7748515317645549535288) (lf 6509830173)) (node (lf 99740291179273090748661770) (lf 1117005970708299854) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8855513644349823500462) (lf 97862910967858) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5033271307) (lf 3449251) (lf 6789167512429386874900) (lf 5033271307)) (node (lf 11142328850567594852366) (lf 7896125283639350624284) (lf 1098989367538286666) (lf 11142328850567594852366)) (node (lf 15101141137) (lf 122604673597448) (lf 15101141137) (lf 15101141137)) (node (lf 66528306077753) (lf 909835982755938374) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731940489) (lf 1116999922186387510) (lf 846774590507466788) (lf 9731940489)) (node (lf 101717107957927) (lf 113263388508236) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 122604942589964) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023663) (lf 7453115184498247565320) (lf 2023663) (lf 2023663))) (node (node (lf 10537361555) (lf 8265105194513416765456) (lf 9002893904764476096550) (lf 10537361555)) (node (lf 516155) (lf 1008919572671742004) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 122609103093796) (lf 7852597349) (lf 7852597349)) (node (lf 3178789) (lf 7748479262460251439112) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 846753701934104588) (lf 1409392645)) (node (lf 1368227) (lf 963883575726948376) (lf 101162049830968) (lf 1368227)) (node (lf 1679437) (lf 9298086866831360507980) (lf 1679437) (lf 1679437)) (node (lf 7986896947) (lf 891813887665029176) (lf 7986896947) (lf 7986896947))) (node (node (lf 42332338626565) (lf 1335320) (lf 7748461254658811691028) (lf 42332338626565)) (node (lf 32439284441139) (lf 11677368366) (lf 32439284441139) (lf 32439284441139)) (node (lf 12470512453668770955282) (lf 1004413776705437704) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8255332443) (lf 1099000917913403462) (lf 8255332443) (lf 8255332443))) (node (node (lf 10403094675) (lf 1117015865977405536) (lf 882808885621522468) (lf 10403094675)) (node (lf 35737953558553) (lf 136353804124246) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718491165) (lf 1004400583371014164) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249050873) (lf 666607518621007880) (lf 17249050873) (lf 17249050873))) (node (node (lf 51131384569877) (lf 1008892084880637976) (lf 828755796904312874) (lf 51131384569877)) (node (lf 1630403) (lf 9150503894947532996662) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 860280998456541222) (lf 16040911047) (lf 16040911047)) (node (lf 3457327) (lf 909801898767892488) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617368583) (lf 3162467) (lf 909804097522712588) (lf 2617368583)) (node (lf 11745419399) (lf 95667980976156) (lf 909830486070214716) (lf 11745419399)) (node (lf 112713566560397) (lf 8265105228598277226574) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727597867061) (lf 945859282216828988) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 918820095555379338) (lf 119859854393368) (lf 882786898073387028) (lf 918820095555379338)) (node (lf 33538930286643) (lf 14362001460) (lf 33538930286643) (lf 33538930286643)) (node (lf 16376168596) (lf 860268902083624972) (lf 16376168596) (lf 16376168596)) (node (lf 68727329366109) (lf 115461539561554) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10182836931263069331474) (lf 8043483056850111528976) (lf 111057922768932) (lf 10182836931263069331474)) (node (lf 138001394393267) (lf 918844286823923758) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510321697) (lf 105013293318164) (lf 6510321697) (lf 6510321697)) (node (lf 3350935) (lf 6567788562548890320904) (lf 3350935) (lf 3350935))) (node (node (lf 846764701413228692) (lf 16643981336) (lf 9002839868166017318962) (lf 846764701413228692)) (node (lf 1630279) (lf 123158724870208) (lf 1630279) (lf 1630279)) (node (lf 7449960523) (lf 122606687322150) (lf 7449960523) (lf 7449960523)) (node (lf 3391803) (lf 7305577262904345001996) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13745036271623) (lf 3342701) (lf 891794094777729044) (lf 13745036271623)) (node (lf 10994520702000933650442) (lf 85766202359836) (lf 107759388131396) (lf 10994520702000933650442)) (node (lf 13893214409) (lf 9298167939321234718810) (lf 13893214409) (lf 13893214409)) (node (lf 7986896951) (lf 1004413780731969604) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892968591) (lf 1638563) (lf 1098959680724336660) (lf 13892968591)) (node (lf 33538661720085) (lf 1638464) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510272537) (lf 882782499154460684) (lf 6510272537) (lf 6510272537)) (node (lf 1056891) (lf 7248609375) (lf 1056891) (lf 1056891))) (node (node (lf 14429905047) (lf 79169132593168) (lf 7453313359374526644262) (lf 14429905047)) (node (lf 68723570860085) (lf 102258876825652) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925349) (lf 122606955348004) (lf 1925349) (lf 1925349)) (node (lf 3522833) (lf 801715506637062152) (lf 3522833) (lf 3522833))) (node (node (lf 1319063) (lf 138546787024920) (lf 945853785262669874) (lf 1319063)) (node (lf 7896134315035445444742) (lf 1135024762163740736) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13429788193594314408012) (lf 105014769811498) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3260741) (lf 76972793561100) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138823) (lf 3162451) (lf 7231952416195958210572) (lf 1138823)) (node (lf 4362346513) (lf 117661166649368) (lf 9002893914660080746552) (lf 4362346513)) (node (lf 129206509478091) (lf 1135024767264325718) (lf 129206509478091) (lf 129206509478091)) (node (lf 1657386792662171752) (lf 122607492726834) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10403029131) (lf 3391869) (lf 6936777493816350752788) (lf 10403029131)) (node (lf 11745452175) (lf 9150503880653881835548) (lf 115455969525842) (lf 11745452175)) (node (lf 1008919579920498832) (lf 860285394489851912) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 113643749955258445950943288) (lf 1004418178912763974) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1187981) (lf 117661167280214) (lf 97863514603556) (lf 1187981)) (node (lf 100617327796375) (lf 131955086458956) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126021967331868826) (lf 1098955282677751820) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1827007) (lf 630578721870413832) (lf 1827007) (lf 1827007))) (node (node (lf 12550627475) (lf 8265123208911926280208) (lf 9002920926362240368678) (lf 12550627475)) (node (lf 1564855) (lf 918834384642506806) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 12818546724) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 9002857859474782650376) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3244381) (lf 7453367388276404027404) (lf 4630683653)) (node (lf 1315106070263537698) (lf 1008923970718318616) (lf 1098979471933636664) (lf 1315106070263537698)) (node (lf 59929625469003) (lf 9150548943038434689100) (lf 59929625469003) (lf 59929625469003)) (node (lf 111830139851395719213236274) (lf 1004418177973239864) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 9887797105876965343236) (lf 13086654488) (lf 9002839851673342902292) (lf 9887797105876965343236)) (node (lf 63225878454323) (lf 13423198254) (lf 63225878454323) (lf 63225878454323)) (node (lf 16309248211) (lf 105012488011784) (lf 16309248211) (lf 16309248211)) (node (lf 16980599003) (lf 111057050501194) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161207443) (lf 783705503086870544) (lf 103361072824356) (lf 14161207443)) (node (lf 66524816023605) (lf 131956428636256) (lf 66524816023605) (lf 66524816023605)) (node (lf 12839492374438441746460) (lf 882810540257738772) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 17249018081) (lf 765686706262540296) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663781805736280076) (lf 11677319192) (lf 7305793452179133595690) (lf 85837127663781805736280076)) (node (lf 1459221259950268482) (lf 9150593966940080570422) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 15503777959) (lf 860288695038050342) (lf 15503777959) (lf 15503777959)) (node (lf 3309875) (lf 74773770764296) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 945832894541742092) (lf 4765048839)) (node (lf 15503515783) (lf 10469507100) (lf 1098981670956793916) (lf 15503515783)) (node (lf 61028197556295) (lf 9298140911126400680014) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936101522781798452) (lf 103361072848956) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3154255887) (lf 10469269532) (lf 891794097328144404) (lf 3154255887)) (node (lf 33538661834789) (lf 16643981364) (lf 33538661834789) (lf 33538661834789)) (node (lf 5839052823) (lf 76972189581324) (lf 5839052823) (lf 5839052823)) (node (lf 114852675792889672658419804) (lf 122609640243282) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537312403) (lf 9664102416) (lf 134148203970596) (lf 10537312403)) (node (lf 138001260109995) (lf 1008916279371497518) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 81370840555540) (lf 843877) (lf 843877)) (node (lf 3260681) (lf 747672312182259720) (lf 3260681) (lf 3260681))) (node (node (lf 270363) (lf 95661806960664) (lf 846774593728774194) (lf 270363)) (node (lf 12027736546106338197510) (lf 963882476215304256) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943787) (lf 122606687453222) (lf 16040943787) (lf 16040943787)) (node (lf 3277117) (lf 666609717644263436) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1188959098322862084) (lf 3482023) (lf 81370840072212) (lf 1188959098322862084)) (node (lf 102816082649227) (lf 9297996768450533867548) (lf 909835983359918150) (lf 102816082649227)) (node (lf 15101190345) (lf 12818571300) (lf 15101190345) (lf 15101190345)) (node (lf 16712130775) (lf 107758515617860) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143082815497) (lf 14362632278) (lf 846767993437601828) (lf 18143082815497)) (node (lf 93091568025198314593337380) (lf 15033172032) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 189122443132952) (lf 1004411577950584844) (lf 189122443132952) (lf 189122443132952)) (node (lf 1007727) (lf 134155384815720) (lf 1007727) (lf 1007727))) (node (node (lf 31337759285257) (lf 1116971880478670864) (lf 7231970444888118886438) (lf 31337759285257)) (node (lf 68723839311901) (lf 117653516058676) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925351) (lf 105015708942372) (lf 1925351) (lf 1925351)) (node (lf 3293461) (lf 6936804508817045258248) (lf 3293461) (lf 3293461))) (node (node (lf 1269911) (lf 927841584031383576) (lf 1098976173398655026) (lf 1269911)) (node (lf 13490512069) (lf 1117015860944044096) (lf 13490512069) (lf 13490512069)) (node (lf 7584211023) (lf 1004403883919212594) (lf 7584211023) (lf 7584211023)) (node (lf 3211591) (lf 6789149493632830849036) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p36092 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb3e11d82ce85a708ec169428f84720a3a1fec3b707f90fe61db83f887eb0edc1fa43f7876e0fda218c3b9086110ce1dc843289d7153c27544ed8a9e13b2291c54d0a45147e2a6851e8a3b153428e45218a9a148295cc3b925714f2e1db93caa75308e49d453078a9e4c1a0eec23b03b94c561cf93148f07225c3c153db898e44b23c7c78f03e54f6601f83c4a7af04bc9df53d58b0219ba9e9c8870cb91f3e44b87cea7a319741e287f911194f3e3bf888ca79b01940388406a79701c42df83fca79303cc077802a878b0eb41e253c7834a03a4106478b8fde1e2a9e2c6c106c94f0e30386050b21225644b88949e6b4f0c79a81b703723c1a79acf3503663c6a9e1cf2d1e2206d47cc505b8876112482d53c18e0e1c3c37553bf875a00fc0ac938d07894ef62a7868707d613c29ddc40708d60ff29dcc3b90bca16429dbc0490bf50d9e1ce83668f671f843d945bd8b7a16e439042c5846a0b129dac6c106cd4ca62ea823326514d1e39c9346a76716c402a85cb01024ec64358761908e1d82974c6230f6b4ba43da53af81be0a621b4c39d06d14eb61ce86c106d14eae0cd81d8a7531794056828ca74f1c9432b86e2a74b16642e553a38466025413b53a18c26183c2c8450189b614029cfc233012a09f29cec40708e20ff29cdd2c1080d415627c84f7185141160c281811fa12e165c29045208210ec8325045970a415421c9044a0b316641e25055887e2e1281fc46d08692e1682c9055088a40fa5bacf630302425a5b4c9f927362e145b4834316e92e1619b833b17094e6e4fc89f513ca0ce44f353998e1e1c143565397873a190c323836aa4eb110421e9274a72b00ec1e353938466026c13e53918c8a133a1e3c59f078d1d1e224859f0baa0eb4119809500761d1a3fcc8470ff14e3e98081588eff211c3bf530f875a111c0da930f26824e363fd87818fc21e029c5c445088e3c7a9c4c5770af21b329c3c6010736037c14b53858e560e9a9c1c5430e6215629c0c59d00664cda9bfc59d0db217e29bec5a10baa08cc04a932504f64dee9708796a6f34d5c39b8720a6ef0edc2a8854f07f94dd60c2818121614dce0c08158a6e3026c13d47bd91321ef29b7cb1d0be22d0a9b6c5a50b4249ea9b5d14b0b3a45329b4c14509850c4e1cc8312a6cf1d6c3f9534d872a4d321e1c03507854d96051842ea6c706740cc842ea6c3153c964802b032e08329afc7e326bb229c3da41bb8a8615640dd935b90964d664508784a6af1af435d859081b714a458d40d781ae005c06d5355814610c29a9c6bf0de14d460518432897f1b0c25f851ea69f150c111934d0ab21fac428c85310a14d3611183aaa6971ae40ca834ea6930e7436493478c0a1c822aec54b0ab94d162a6839d0d961c829a1c04d07a90776328814505a1076e0ed81f503b94ca62b993290bf14d06174812d02b5090e2cd8242a67f16d402f83e0a67b090499dc07f26731e643adc89b0eb54cde117933585f20912357c11f01a91aae35787070d554cce39c86eaa66321cc3cd532f8dae112c2fc532d8ffa1fc21dfc3ad077d4cae2bd857508060fe2994c86f1132215a993c6d70cbd4c96117803904894c8e2e985f4a63b010c98e5321875a0f1a98fc5d50be94c7608c80d4a6370f0c2fc93198fea21ce4488872822b073c08a80d0a62f0be436c865e8ea71fe43a987ab8f3e09023a7c74f1116197a3a3c27d0f561d1c3f883c6a62b1a2c0bb83289013202444c87f0a62706d40615311901222643cb530f8b4600fc1e3530d8c9e1b2c169530b825e056a984c5a505fa0912983c68b02ee13ba982c3b30c6204bc25b530382b64c063ce877d90f21df297fc1f3107222843c752fd901222643b252fb80960f5297ac6bf0a3d17ee05080d08bef0ee497a45618bf615842fb52f9a5de058a97bc5d3087e17e297ac5e5015a10c2979c0a1053a0a2a978c163004a4bbc08d80d0a5df04dc09a820ca5c7172c3d1d2e30f454bb61da83ff08d60f542bb84308deb154430a84748de71bcc38286f4a57f01bc01547a984764afa3abc7570f5120164238804a5a74b4c3d552eb8e06188c45292e9914e21ea973c89910111ff63a387fc800f001c00085b304a14b963fe92e39132218a970c8990f554b7e3ff880aa5bb218c44392da904b1d3c412400980120004432c5b107bd1d2e3a58864a5b7172c2b486588fff1d2c3ff52d9901a224441152d7806600bc7fb52d590124b4e44c886ea5a31c9c31147a591361e92967c8990f451ebe44887aea59b16cc2e552cb909e1dce43f8772a59305c40ba802aa58f05cc0b7802aa58b1afc0ce851ea587037c08443a9872a0ea25d5c13905a127e69618bab06820cd44fc4baba5862eac1998a16a5870cfc198833d14094b061fd847707f94afe09c864705a14af60fb81ff03b14aee5198c4b09ee30fa95cc199033a10ca95bd2b7245e112490a52b7888610f490e52b38892490a958c1f90402076281bd0372076111c92e50378892111481b4241845e0902957d2b125664aba95ad0111fd60b9c81e52b3a566450c16c91e0a5634ac417782d705d6448a959c2dd05e6445a957d2af25634ac417182f922294ac689a82df23ad4abe89291c905ce4842956c06900da08321e0c3ad07814aae95592ad005e00cc7e552ada5563c8c01c8f06a55700c401b803d1e11) (ReplayFast.packedGroup 6 0x19e4189548389721474277842325915206046947f8042058aa3ec075021151ee9e38108a8f3014c2d9933ca8ef012406847858a6a1e12a3ac74b10b151ce25c9306a8e31dbc3fd546f84fa014c3a887b08e9b20343a6546d8b9651ae3a587f2a8d301149a0802aa8cf12a4267546589961bca451c28b050e17944515435a86a119aa31c839109551869f6934ca8bf0ea40df945d8f121faaa2dc0e1020d507ea0f83c4a8b317c43bb40cb81964d821a8c18d06a1515e0cb819900550d461bc83508f231dcc3c848179072205aa2ac19b2759514e0cb815f03ad5146265845aa89f1c1c38786f0a89b1dbc43b544b8e7650e2a24c6830e41511e20594458c06119aa21c64b0e4151063018296a87f172ca1ec74b0f3150ee01d80c2a8731b04378477781be18043bb543784024eb2a00c37f280150d69e38106a867037c08354318e2e0aaaa17c5350e521562a09c37f28250d4635a8350a85b222c3f2542b8d7e4ffaa14c73b0ab9509e06185cb0e961d9aa12c223268d508e067816103a95026300940890e31d2c43854098e665022a10c245283f1e843fd541da70e506e9ae8770a8331ae42058512a82f4b1c195541581ce11a2a09c2150a6a4d1aa08c6cb0a454f9e2ff93e6a81f037ca05540d8092034aa05c3a927da041aa04d3f3280f4f8c31048a3834e14823c5c78b11454fbe9ae87d527de0a5aa02c6670dd54dce9b98558a8074fb41d454018e560ea29ffc19d0a414ff62ff8466a7f716fc1fd53f9831e14bc3598512a7ef4cc42fc4625834e1b2c290461f8c4a1be430f53f5842e15629f9c21527e31ccc1d453ef8dfe0d429f6c7750fd54fae2a784b925894fa639a83a8a68f1cd49a353e781c2119a9f2c87d0c454d6e0df935b0ab14f8e3f68882a7a715644288880a78f20543b853bb8c060a629d7c8250fed4e5640f93d2a70b1acc28853738dca4dc6445884aa68f4d1c1d4534f874e4d1e3f588510ab14d06030806304194cf63a88792a65f07cc4304777820e18843bb8882a64f0384084531b828a4c5e32882d2a61f1b8c2ce86e4a5e30124978530987724eea81fc3b9207d4bce1d6931aa5b7165c96d41bb842e06ea976c03326794b762cb92dca58700c49b952c18b3a4c9a93ac5a5262d41662ce932e915f0e549a748ad8a9a4f1a455c44324e922a62249394914f00d482c48a58d7a4d1a450c39b275d227e1ca9384878f0eb41e343c3875a0f0a44dc03f261d22662ed937090cb0ebc4324897807a4c22121c22f048504560218114912300fc9a0487f8cfa1a92429c23925e5211e22992ec847b08bc11e43ab872a0eaa14bc39b052d09e6119827884fb08cc13e427b846609ea20dc3b1083520ee10f92c28ab3150c2ac43db875e0f6a1f0c3af07c10c561cc831484a708c4129424f8462093a128c23104a10936118824c85330e6c14c44178762105a188c39906210a6e1cd829a847f08bc11f4277846609da122c22f04890b1e11a82c6874f0e541d343a5872a0e921d1c39507451fbe1db92c0896b0ecc25a43dd875e0f721efc3af07bd0f8e1d783e289630ecc25844b3876612ca287c5450a1d144e2a2851288cf1524233450d8a8a14323c6c7ef0f191fb63f787ec8fbb1fbc3ee47d38fde1f4a3ddc7ef0f751dde3f7877683e7214c0f9478990a61e2240dc85310351f86429883a8eeb214c3ba40138fc2004a3d0c7e10f411dbe3f0876e8ec71f843b147c18fc21f023a8c8470ea1210e42388429067211c419476d908e1db2413c847104d21f643f887c903321fc40c47b790fe1eda31fc8970c7d1f1e44b87c69117228444f4839914220e2409c8a110251f5e45087d68f8b22843e2485d914e21723aac8a70ea920de4538836902b229c40a47d5914e1f523e5c8a70f9521e643c888a908321e4420483190f220c23efc8790fbd20fe448883e901b2244406476991221da2417c89b105d215e44c88568e8b22643a2481f9132207a381c8ab0e052216457870290c322b4381485f91521c0a42ec8a50e0518fe442863e8ae721742b9485b90b615ca42cc8590ae5215e42b85728f2b21842b9479390be15ca0f9c79303e51e463c881f28f1b1e540f947558f1a07ca009c75500251d463a880128e9b1d3400947498e92004a3a2c74500251e1610b85430ab2212c4508785031a06f444f86b50dc6212445387d505d20d3a99ac22f0b3a4cd21a7c397069d0d461cb83508a23151428844e18a8e1382232c54908c9118e2a4846288d3152423444158762105220cc3b10831104e1d88412896f0ecc25b53c5873a4f1297ac54d25e94ee611c93b8a76b0e749da53e184424e0a9a6c73526994e4e2ed9392a6c70ee49b1536587724d929b4c65126d14d461dc9350a7bf168499253dd844e1572995c06726554c3611d930ca6970e5c9a5535587724d5299fc3af267d4d0e1da9342a5f70ed497d44bf8a9a12fa155c3a1055511d62a88474850f08e4143428b84720a2a144c23905110f561da83d48a37153428d4435877210d2217c3b9085d10b61dc842c975708ec5d54327873e0c9a195c39f06550cb61cf832c86d70e741b54365873a0d921b1c39d06c5099611b8264851b08e414642cd84760b32168c23b05a1130e1dd84c287f70edc1fd44f38a9e13ca278c54f09e113be2a784ee864b0e7c1924329873e0ca216ac23b05a9)) (q (ReplayFast.packedGroup 6 0x231446482b702b1559e34a89ba99d3556c1cf83a12ace0994028802119d206042cd80372ad70204ab4c75b0f320902674c037073a0e7c753818119d202042af875b0f32091417282cd1c35559e2d695671d4e33a60c08055075e00dc04087590ffa0f8426d8ed71bc213146748e1aaacf160401b859b26021eac02a80370ec255960c08080a6030e741cf81811a020b3c7054d01825a0b949804ce7aab60e741cf83a1002a005c00c802d009a011c02583cd04ca15fc2c085ad05aa339c6808ea71a8a3634705859b025a0b94120879f0efe056c0da8ea09a0334046ae8c8f1a46166c02a82410f2e1e7c3cc87fd0ec21d2c1ef807f0b92558e22e80fb0c321282680c39d073e0b546808c93193e04b4172823d0f3e1dfc0ad9561836a32fa6a5c6332a7934061d7839d073e0b541d0828f00aa55842198d010882025c6cf822f00aa0ebc1ce839f05aa352c3fe874507c204bc09684d909863842ab0c70d0e365574352956319d23694ab08db0aac71c3438d86a51c36389cab0c1810d2a2892674c22f05ca04b46748243048a169477d4ce98f2e1e7c3a2877f016a056a673c39d07420a3c6898cd719f633a46448cdd19ce0b9402a8431048611743cb87fd10c9383e25b8def904e1e7a6a5c7972a120904172859b1c3534066a58e951bde32cc6c98e0f075e08cc04a805505ca04b4aaf950899cf344c66b8cfb19d234046448cdd19ce0ebc11a82e5025a015404d82432abf1d443cf555d8e2a080c262851eaab70e7c1d095598b7e01c41324e4d9c9a1a7434c8efa9c9b391434a8e4caaaf00f4178817f260155561cf83a12aa710b421795518afe007c132554f8b42091499892f6a97f025ca5f80c2aa9b007c0695421a8424c82aa5c7a10489552604b879f0eda030aaa3c46b0bed55162d883daaa87019c1fd55418136176c20c553f812e030aa9ec6950cb9549e0d4838eaa3b0de45764b4f969e0cec4ef5519824602326f0c39d073e051432882d49bb3011c1ea438f8d9e0e3a6eac8730be5373e6e780be9807300c19d8ba89b8f1eec4424dc3873a0e84a9c4dbf8c6604b46df82c50f7e1ef43bf888702b20d0c32e4dbf86720cdc0ac93cf0cb936ee0e883889b6f191c1674d6fa89a030a694c0950185326664c8d6e99c717549cf4c99aa3a36ec64c82e505be0b9c6948dc31bc236fc6ec859b1b8e07446718039048236dc6e7c7690f35371e1ce95189b6f0e741d081a903a237546718dc70186023c04a80971b6e373c2f2828e9b8f111c6e34dbfaa3a36ec64c82d91b7e0e7c1a34dc78996371a64ccdd90b3632646e3951b8082507c1214dcb8ff20f1264ccad11bb2166ca93839f2a7a34a4a8d803d04861e7c3cc877f0e9605641a3868f0b9616c40c08dcb08023262a9ecdd90e1a1c6c2658de12a771a9434a8adeaa730284143530182b24c0412155378b6254d602a83e0aa6700f4a98c1592a5f4c04122552d8b624e92a95c04129b954a631e81330969549e1cf8dbf16d25496386871b0d592dae5b589e9066e2deaa8ec39d073e0b3ca4986471a52378417e803d0b4a09143ce88792a3a1a3c1a38b691b7d548e122865d2a4321e43ce551f83520e32a8ec39d073e0b3c31586470cba3782a8dc39d073e049c09682cd1b755466334838caa2f1804310551586fa227a5e1c3970d6a21725bccbc316f60dcc5bc4bc386ee0df45e1551386e605b433c82b706620c4c44f87cb0fc55446399940b843e502aa87c7ed11095436020950b8ea60efaa21c64f2885542601e823caa0f16a497d55058cce19b49d055038aba540638384f0a9ff51f420354fd81ce5112a17c8250ae51b7ea4686dea6e3149c3598729042e50bc1c09370a9f7033411281d8a9f300cc2d282f329ef0204a7ad33904890f06029803501024d9c1e052bf841a04fc95f40eb834e1b2c28f40e981d203ac01554f38e7e4f72a78d3ed075553be0c694ed8d6a0d3aa75c689065953a639485270ab1539e40e87ed030a4d32a72c73f0ab9538e110945aa9c30f2426a43158cf205b418a54df8f421e52a6ec5a7078931ce27d84f718e5536e2ff86208f0f21f43c3536fa6de2cfaa6cc33b02ce19d418a54d7a9ae48f434c92a8a9af1a5434e9240a9ab288ca69d05518355346a678b3d0a5229c2a67c5270a6a29a2279c17709e526f629389bca99b1acc9b954cba992307427d8a1ea99313d427b8a24a4d32e14455926908924a4a0a1c4fb257504fe0a1813f0419531e2f88b48956314c42998525156153164ec85f113a9530e25c84eaa983530429885351361530651a8533137952fe2978418874f086c1be872b067a0e9aa5ec39d03360832a5dc19b06d152e612a82aaa90b05b4a4254b7839a4bbaa5ad493255d51b6a369320a9674d7c14b5455870e51529f4c22327d14ed60cd93b4a963089c9d554af843e4e1c399935d0fc60eaaa56c0e1042650bca55d2cb020d52a60b6867903e61f4418947918f22041aa53c04301a1529625c84eea93b52740d082cca947014c129549d83ba527416754a18bc60a32a4fc14f042206f2372c6b30dc95276327851ea937011404654999032213aa4bc19702be0752a4ac2b72695524e09c82cca92305dc2785371a6e21b8aa47c4c309a94dce3949372a91b4dc42ac5483a90612e4a45c70f0a3d52261dd83b90a39521e0cd81d6a90b) (q (ReplayFast.packedGroup 6 0x37bc25a459380660b9c1214273993202d42c985a907420e7c2ba826500ca0e742bb801f0af2008416a8051073a0e84147955b04e633446658cad198a324c64e8c9f0baa0ebc2d88695045e20ae3198501a8ea172a139d55b0a021c6c10484f1105634e413942c3a87a1722139c70d0e361a941ce83a1051e0e7c60e892916c22f1c5d884db0586369476b8df71c3600cc26382731aba060446242c3875e0e741d0828f0b62172c43187fd10ca117421888691c4e3c046fc82c31183175442b48698b62172c4348879118236646c98dab1af2131c21f875f1aad23062d885cb10da1e841cf80332766090c0c282e71a6520ae7538d8d1c163acc019863305ce1a5432e952104851406386871b0d4a0824278870d03f6301c60684f518e902d664c955b04121c6c28084f1016a4d0c97d83d5008e32b464788c1191102d664c8501016a20aa652cbcb1876050c515482b880a20aa5dbc2e5048520ae1338cc50e1a0e7c38d86ad194a1a7441548cd8bb6105a280c0b519322334280482b946620ac5db48cd8e1a07ec38d88cd09961a942ae8bca919b556c50388cd1bc232e40c08ce703021c3438d8ea71b1a4c0432386a51d661a545194ce79bc20e741cf84db1dae36dc6734cb99aa2136c6a248cd919a281e01980311a452336aad8cb909b6281c4668d5c940f01541ce839f0302282c50389fd01021d6c3cc8d4b1b4a386c172823c9a9723246a58db1098a36626a5c39f0b36090c9d9833f056e1a3c699c3471bf932e67538d451b1a382c01881811a0131d62ae8c0a9797136495d84f509f228ba5dac57f086120ae19b833b17cd140605a882b0e363264aad820909e228ac1ce870d073e140461f86a50cca0b3a415c0b50e363264aad820909e228ac0c0871b1932556c10484f114560e7c5da839d17961c342808c3f0d4a132c5c782b71a65140638d8c992ab60824278870d03f613ec2ae8c3a82db04b4174875f279e4b0a05acc9904d202d438d955b041213c41ce870d03f60e7c63a816d0a02323c66285b110563344262955d1972157426d812f1a961a3c33282cf193e324c31e859b096a172c3a588209a97323c09784db197e16c44d18c9f0c7a12d441087ff07b61174aaa8cb30a0e28f46338cd789f631924d1c39d073e36da415c5b10b2e1a542e5886310d2207c43c875f193e378465c84db025e18c425a475f8b2e0ba46a54501875e31d438a870d03f6080c02a882b134614046ae8cd71ad216c42cb86950b96218c3fe886507c2117426d8d511bc234cc2ae8d57046a18cc77088570a4217449aa450180aa0e7c018818101021d7c3be88311d360d1c0c0839f1c9a391428089f91dae4b0c6f0812d1c353a6e01881811192339c6f08e271a0236c269cc2671c99268e415870d03f61314aae855d134600c402a818101021d643fe881f1a723b5c26d812f1c7b0f842b484b49a7316c443283e108ba136caaa8ed11d72138420584f5148d268e38d955b041213c41cf8d5d1aa2136c4d1869d068e34e2415c055073a1c341cf871b0d1e1a9433284c5059e20ac6ae8d511a6616c426d81330c7a38d61f08e11896a36fe4128802940b166ca1f8242905700c402a818101021d7c41885011dae38446808d9882db3264aad870d03f63a9c6568d45006205b42ae8a050cca20aa502d55b1d4255740c0839f09c21a741a38e3490574c046c644e194921494527416d9932556c6a2818100623a9c38d820909e21c341cf86a51d66165c34a8a43140a285c33c816d09a212a46f084e11c1620ac17487d31b7e0c5263ac2692ab61c5438681fb04061c6c26584c70d4a147c2ae95611c7a3a9c7598ea11d36165c34a863118ea556c44787a11b1a0e741cf803304860b9ca498e0a9dc3165c2e5886910f231d632c85310a5631d271ec1fb0e1a157410187150a3e1c6c352955b041213c47708ee51dae136c71e870d0e361a941cf95729dc30154386871b0d4a556c10484f1073e55bc77084db134655ce1a38e4caae300cc121556f8b62165c34a85cb10c61ff443283e108ba136caaa8eb9081655b6524956789ee31d2ab0c1fb0e1a157410187150a3e1c6c352820909e25582674c5a505ce0912673c05501021d643fe85b111920f8426d8ee0816b326467383d5016a101426584c70e1a1c6c35281fb0aba080c38a851f2ab608242788ce92ac332b46628cd1197e32e434a84db1c7b31b42928c6699d31c3438d86a503f6157410187150a3e556c10484f1073e099c72689a316d238d426d8e3c9347290c6368bf518ce061439a8525115d266e27c84fb132d23464cd894d09ee268a05acc9919ce0f5464c955b016a35746a28405191e00bc466c8cd030a099c69c48cd80aa16c404087590ffa0f8426d8d51098a35a4464c5970d2a4eca05acc9904d21c6c64c955b041213c405a8cad118323040c18267194923060589561198a07ec38682030e36230465c84c503aa33443529566918307ec10184db03aa26ca05ac209006e1c6c64c955b09e20e741cf8ce90302232402a80810eb21d7c3be956d016a049c1668d78917b152407381f2816b1ff41d7803707260e7c1d0815502b206bc0d580b50e8a15b445e88d1118223341ef80e70a8e0cc4a54556d806e02043af877d025a231405a81549193556c6c648c5825a08d41ce839f01021d643af87450efa) (ReplayFast.packedGroup 6 0xb945a54b77826233ec05a839d073e381469f803d05ca04b463f83091c622f4474482450f3e1dfc0ad81a916ee3a3c1c68cdd8cd20d1a5bbc03d19f6381409682e5048a18cc5bb4bd19c0a34fc172803d17a239447028d3f025a0b9401e8e7c98ff0b941cf8aca97a33a2412242c58b4a18cc12282c50f7a1e5a5e7c21528bd2eb608f80d696ef0e743cf879d0efe21e40ad95270cbd29fe0998a7e96cf169c02082409697169c0208e15088a542a53fc63d096d1efe21d85d30bf1092e1b98ace826333ec6bc8d8719ba1efc6bf8d8d0262348c6c182e11b0e0eb405a839d073e0e846e18d7306962d2c5b3824b04da3a6c6d28c93114e1fcc3cac74b07270d1c34785ca826333ec6c387bf1b1a360c6bf8d790e2a1c341cf813107260ddc15b836f0de22eb21c9cd8305c636c41c9870d03f613246cc8d9f0aba04cc3ca4975979e2f442948a7e8f2b361c05a839d073e0d1c34786691d3636942d993a510c621ac40f87f9096e0efc295852517a10e4e31e8d68826333ec6bc81310c6618f46b48db0826336346c18cfb1af2361c66e8dc31ae60d2c74d83ad016a0e841ce8b4b073e2d9c185824b05262ddc66e8c7f04620e4c08f8dab12ea175410f879102621e523e0c87910e91e5616387c10f29556e39783aaaa9f0dfc57a4d8d99f635e46c387bf1afe33741ce8d8d1b76348a6c6c03f025a0e741c48d8d03521fec3c0815504da06046494d8d9b3e36ac65cc445078d1efeaa787be93cb141c25b47bf9af232e466e8d232ab62794197870d073e1c6c3df86a916d11efe05a83090e1a07ec1cf84c91b32157431e8133030a0b1464987bf104e12d426d84f71b1a100c5d7555b873a0b5c6dd8d8293cb02d4184839f13c932e66bc812d007e0b6c0c181590efa1fdc9908cb91b5555563ab87faaaa34b3c128554f8b3e36aa744c5a11d1139f63cf877f02b606dc73e554ba83e0912a96c019004a0352a84c043011a53e600f80d4a9ef10dc06b54bf803200940695475a6424c642fa53cf878a4ce69d784b49aaf358c2228d56a663151c25a4d5185fa3542974c1a901a14b0e1cf839d29253ab6aa5888e93bb0ce41a189dc9d4302d474ac24704dd39b6029808099f70e741cf949319f5378634b865c9b27006401095189a970064012811f01a533ee6f0839d073e0b3c32384d4997f16cc2e44cb390e632fa64cc5d520b123162838418895f06d4694428f8f4208fa139d3310be902d605a827308b223141398d93095e0a3c2cd80b5086e3264aad8453048232cc3cb879f0f3633ec74a8ea125ce1db44398e0a997f1064061852f25ed32ce64c8269118a364c257828f0b36090465f8cb3191132fe2578d93051e166c12087990e961e7c3b085b100aa172430c8d4b00fd32ce3cd88730f3e1db43cb92e7016a09cc2298d93095e0a3c2cd8437197e32cc705d2f70ba652fa6a5c0fb178f0e8415948c59b2612bc147859b1932556c75685b104d2332c02a8bc7118a0902139cd93095e0a3c2cd8c992ab6352c03a82410f2e1e7c3cc87fd0ec21fe43a58e0b1cda4ce42d882729a97364c257828f0b3609046c984af051e166c05a84370f3e1fe49908d4b19313b4634e85ca9b27326413484af006600e402080b5194e1164644428f993209a46628ed1051e3a0c70587fb0f42364c257428f851e116405a4ed1895e168477a428f851e3bd2705c4af006602d421b9320851f344c2578cc5006602d421b85a1193a0a3c76180971c161e5c3cf879b25ce1db44398419018617e42978ee49c1712bc6fbc5a11b2700cc120428f993a12bc68985a1198a00cc05a8437051e37dc12080950f2e1e7c3cd92e10eda21cc13d80bf0bea17e4300872725d2228264ec5d50ba637dc1478ec2895f32641348c9d095e324c0178cdc993b382c25780b51da23272257c4af258602d464ec4591b0d2e962d885c8895f33746d580b52586361c21b8da51932556c6c68c9d1ae617542298d9304061c542908d9f012a08cc2ca85b1073e09a41338c931afe015425787590eca218c4378df91a52172c97b8343067614bc5d244af875e1ff442b874507c218ac257812709b2130c6cc4c9d993a326299ccca700aa39b2980c7b10eda34a2961cda50b3202d421b8c992ab64c843f9874b04ce36346bf869d2a593c0699c9508940f00f45038c8e9dc30614a7c4ed78dba553a768c041006a324a75ccb9d06762f62739c095012e379c1478e729d6700d41e2936700fd3a9e3fe87f1078932761ce839f07420a24aa88286816b02d464e8e9b9d36166c2cc8d869d373a0c2d38da4993b02d464e8c989c9b1d2c2e34e0b84d232626fec1330e8937e602a80809bdf00f40bf94f69b97161c3374d69899236626a8c39d073e3a3c6db8e04993b32747418da51dea09a4662804104821e7c3fc83c3088a3b92699c095017d327664e8d3319ce352e1348ca69a7311744324d33993a09a46494c9daab632747368d8d19cf0104a0f8240993b24a46c38dab006a16c402a8c9d10d6172c65c93210fe21fec3fe876307c213e40404cb9888a367a64ec0351b9524a62d88055006624a41204c758f4209025e3c0330b6201541cf87590f2e218c04082430b960d0434783471c910a3e1ce83a10bca02b414749298f2e23163cf87990ffa1d843a5827387c2020427c85ca816b02d41e5827290d3)))) (q (q (ReplayFast.packedGroup 6 0x3bcc04b85971d5638d42568e81087a4c843f9874b0d2a4e9276dc0fb0c32128a256c1431de6165c3858719098e3b5435286951d560ec42a5854f0a9a154476384db1d4a4f2cae58dd7198608c402985cb10c621ac3a28761095a559c0404ec78a9e15342a88c67183a31641e4840b187d38d67558001000a00ec0178e811986131cae58ed51d4a18c426d8e349d57153c2a885b30b623a1e6eb93cb1d49358614e8264996702c40fe82051ac2356c6a781d51966359a723c59b264934f62838a7e9967025c22081430b2a174c69e8d55098a350c01d93210fe21fec3fa92e70ede32ca69ec5d30286141c4628811101e4b9c3d9882510de29fc69b8e471a62165497b86cf0dba34f41a9838c9c8f050c2ca8ce325ee0d2436786dd071a34f2705c6471b5304e41694d618992132c058854b0a9e153422d8da91c1639ec73b8e810a0e22ac6b04e0b8286382c6d189ef875a27bc4544e0b875a22a43fa88730ff61dbc3f892e7089200ec0a185951c1654346cb4da98162116c2a5854f0a9a3b2c7778edf1d1a10f42838d619872310c27b8a2c93df00e43a9c59b0ea5050e0a18e871b52169c77489ef2a19345e2a685512b8533263fe881f096a12cc2b4840b07b527be0a18e87086e10e4ad541439c8e116472383c90286131476d89ef099635840c08cc92b963aac26d8ee90a9e07f41028d1703aa06d45454e47828627bc2658d61030233242d495c89c3f017c2da83de8287050c21b854d0aa256a468b93651d8e3be421f8ee89733047c24f41439c3e2e6474389ef0e161c643528e4708b2050a723c7190e161a945cc8e8713de152c7234e1f97323a1c4f7870b0a961c643528e1f1c8f54bc1e490549c3f3bfc5cc8e871a2e56cc38c870b0d4a575470f8ec713de114c0a1c54b0a9e050a70fcee9012e572c75583af076a27bc2a7854d0a0e3b6c9b484c71c3e358411a82e9025a00dc0da818302b6391c3bc874500be09ac6ee55b3ab663b1c5cc8e8713de1c2c2a5854f0e321a9422995d0ab6733245cc8e871dd227bcaea81810a0e35842638eda973356ccae98b98aba354bc0a1c14318752e6677f85a326421fdc43c854f0a9a3b6c1dd93691c3e18cc5cc95d10cb92e6677f89ef09f213ecae8854b0a9e2e62aeac9ef0e16152c2a787190a9a1a9466b956718cd335e2a5854f0a9a13e466b55d389520ef426655d185ce36a2ae7c06726ed57362e9843f0a0e104aae5c54f0aa2019c20083f6ab9310146ec55c787923082ae2c54f0a9a1544217842d004a161c26155c388aa4d92adfc54d0aa256ee05685e5086956de32382d2ab47007c06840e58a961544ad140e381c603943a2552f8e16152c38c952eab4728e427a8a3aaa5f1a945e549f7a85a1b824fac353071527be77489ef0a9627d429389d293eb15344e849ef93de27620a9d52f02a527be6d489f51ac256dcad189ef05ca387cae08edb2b763ba44fa8d6113de0b9470f95c11db61534adf89f71d8e141c51055c18a9e1534acc55bf93ea4c5e1ff84ce93ef153c2a6855107ea0fdc2bf801f086927d677495a30a9a15444fb8da92b6e13242658ef91db63a1c2d084db088a01049908eab0fe227d440f8025004204e49bb8e1f0afe29fc21a85071d8d292e1a9838893ef36a44fb8e1f13820b9c77f95a30a96274c33484f513ad27de4fb838702720b4c98b85810c8e292aadec4472641292ead18edb0a9e154426684db1d560ffc1fa49f78e261c2c37849f58aa2153c9e58ddd02c601240228d171992111c1e049bd937a27d45238535149527d6294852f14a127be77495a30a9615344f889ef0a4e27dc33484f513e956ee26d8eaaab5756ac763544181ce5102adcc54f0a9a30e42938c40ab6f1c4c38586eaab6b11040da8a96ab6356c42a7854d18d214a455655b3808236a2ad8c54f0a9a149c29a8aa6a71b4e340aa55af89fe56b641787f2a967039c30194b2ab5715342a893651a2e112477c55a99df2112c77455a78e6617fc10f93e50755569639983a4ab47153c4e753e5a7ca1fa2ad0c2230e6a1acc293837d2a2a567ea1686e2aad355a404254d38d1e152c2a784fb29a5567609d84c2ab3713e45cc559987764da2acbccff27963392acac06707ed564e39d93dcab231b2c0d38368a8eb174c2cf9474a7f701c49fd49bd936a26f44db558f8e7a1ab2768d46b0b91266e2cc8ed091a3266c468553d8b2e54f2413c77f104e056427c84b4ab1b017c12848c5812e1104462558b8fae0d3aac4d58905ce0ba479155899e520bf47a055878f2e0902ac2c56f096d560e3b687aaab03161c146557f86a64ea2981d30327bd55f640f8778aaf712d400683e0aaf336fc25855778b360902abac2f7036655ce9818244aadf1964ab1c5f10b8955862f28432aa97174c2218e152a4e558c2fa5527812e110c05f545f86920b52434c5b300a609422c9c631026621a42c9538f86a60b4a70ac0970ba63852747c5b11d1301541ef4e7d8b66528a710c5b10b951e963d287489c2b110c20b4db1862e0b426cfd38f27bd366622493209b1b02ac056836889e71a2c2794d738aee15d423583f9003e10c26b4c03900663c4a6b1d3af26412dde3d2879896972ddc0988cfb169631fa6abc5a70082507a63fc5a70082552a5a5cb4b1ac60b947104b4b8b4e01045a5950a97a31e845b34b4b9aae) (ReplayFast.packedGroup 6 0x153c2a88c289c4702841454e0383a20e426a7c54f0aa256526a1c0490e26081409c8e0b005602841b481d102c534c669882d905d6380a698ce2d05be37fa696c763100d319e633959b13e1319e27a84fb13d91eee2a7854d0d3a136c633479389961d1e6b380e519b6388c693822f1a6234b46b6874702861eec2cd83b10f261fe442c874b01ca336c08f8d4f1a86010421d93209a9f050c693859b0f76039466d854b0aa2116425186950c321712696c1431a4e166c0728cdb1a5a15dc2d48d43008235246a7843b0ea64c826aac7a12aed35262a68551014610d2698c5d30baa353cadf8d309a5b050c6938d2d1aaa13146a18d5b088a166ca864d2d81ca336c6968d430096356c7238d4f087e141c22c854f0a9a0f5461c84db07fe3522723c54d0aa2115c9b24e239a2e353a6f8c0a10d5d34b625483bd099d32ce08f84a28e8f153c2a686310c663554acc8d368cbb08cc2ca88c087bf0c2412742bf9e0a3bcc36e8e6a81cb039415f8d2681cb0f7c15f80e52b7e050c6bb8da30cba362c2638d9d0e8e132c6da47478b2a1a543188c990f822c9232ec65d1b6a00ec22585d5012a165497993210e8e1fc43fd8349103e1dbc70580c31afa14bc53f84c91b3931f62f485c4989751ac9d24b258dae196232ec3ad19324c6445443df857e36ba1dcc6310cb90afe07283b90286153c2a6859b007232cc15f8d670e060f7c76f9369098e57147118e8d099210dc9908f050ff60b9c3d08e468e07153c2a885b30b62312a1efc54d0aa208bc2cd870307be17442168437007209043cf87f92642114c74647038072166cac344ab804a058a1efc3b325c2215c9cf863d0c620d247118e0b1e090afe65980e5028637c415f85510a9e102463e87bb1aaa12ac69693cb1a92025401c8541076617542cd822f04821e5c3cc92e10ffa215c3a5827b0c7218d42e4861b0c3a1c0c3db8819053253f402c83de89570ecc2ea80950072166c117854f0a8215342a882410f2e1e6497088570e9609ec31c86350b920a4c14a861d0e062064a228b2709562c926fdc05325d90afe6f88cb301ca050c1dc854f0a9a4da4ae28d37086e0afc2298d42857f1eec01c859b075a4c842ea822f0fe21fec97088570f42338c15f93de9be332cc07280390286166c2a685511be25714217842d003e15fc9bb8dfb048217542a585510f3e1e6c3b688731a663b6c2fa4dfb8baa00e42cd822f089611246fd84cb1de63aac76a8631076639c6a6f95769bf700e42cd822f1ce2118473d83af2b0e1754970885719c618f431883491c12382c7494df1996600e40a1859b086e37c40d48dfa9be310dc65980390286166c6f88dfbab0634a26f8c0e51966050c21b85d50072166c6fd85f91be2114ca858e809bf700e42cd8c7510ed37c62a5854d0a5e533c59c4cb381ca56fc69895bf028600e42cd822f0a9a15446fa8eb72b8a10bc2168df1003e17442bf83b326ee37b42d88cb30f2e1e7c42b87f90c6256f46fd84cb1bd53adeadf814308a637d401c859b1bd632cc3cf87f92b7933561598267055532ce01c9576990f04e40b14c6da8d60f1262cce4d0fe5312e75893cb1bbd30fe1798ade985316cc2d88a479ae24f2c6c845d9a8e24c82072c0b103fa081465980e51ab6353c0ea85d909ad1eee2a785510b6616c469693cb1a9117662208d6d02861c2c2a587190d4a1a5452384ad07922a7c2948c4a895b2a442948c2881cb32cc25680e50bb21eec220870b0e321a942a5854f0d360f2495d4a478a9a311c1e4869a8f7712b465980e50bb2110426381430d2a152c2a68ee30a0e1eecae38c428f77153c2a684f518320f2461c45d982863b3c3dd86950bb11eee38587190d4917662638ebd0bb21a6e2a5854f1852532460e45d98a96153c2a683ff1d32136c6338c6d0792149461f45d78a9e15442d985b11ba24f2c74c45558ade159cabd44618a9e15442d985b1081f37249e58e7081cb12b465981430e161c64352840f1cee3a4c34a85551b9211842d982310d2a165c1d885071cf63bfc072862b0a01155674986950b2e0ec42a7854d0aa24f2c73885b108c2141c73d83bb26d23bfc70480e50c5608d428044618a96153c2a68c5888bf152c2a785410a9a154460b8c2918463074230845f0aae1554285850909be1374997440f8e3232cc38586a5095a050c20786952a5e3ba2207c143081e16cc2d89324881f050c01d85992b7a1fc49738ecf1df21fcc3a587fb0ec61ff41d687190e161a942a7854d1dd21a6c348869d1c9e133477f85810bae0eec9b483d71c5608d442b840f1bca1764a69826b1bf233522ecc26b080d103e2a5854d267e387c27a84f9081e291a2ebcc87259e050c2a785410aa24c9475b823110ae176c2eb85d9110a1eec1fa93770806014466a85c900fe4e1c128552f8b3215a42d985b1264a133401d854f0a9a15441dd93692b7a1fdc43c865d2a5e4f2c70682e71b2154be6de82e71ae14c962a785511bca4f2c75b4ee9807616641d6854b0a9e15347748ecf2b7a1fc49738ef9099a0eec9b48e2b046a215c0728c59aada319a072c54b0a9e15442078c6118b213dc0724eff8a9e1534ace4ef98a9e15342b7862b118a56747714ee980761664ade87f710f2133471ac5990a9e15341dd93690276130c31586590cba1b5c6d782e71c4512b665981431d82)) (q (ReplayFast.packedGroup 6 0x13243528a470d3515561d7854f09b6247c49083c50fe21ff440f855507c2215c02886310c7a37946a18dbc89c3375c640840f0b320f143f887fd028e12bc230854b0a9e07f4102854d09c2306460d83e10a4a14a40288055180e2a2c64d81d5019e033404644e19902103c2cc83c50ff61e04257854b0a9e153426d8dd307764da46de812d09c21d7c6e693be8ebf13dc0a78b8889c304b46ef44af881e0f5c230854f0a9a12bc6e884e11b92101c2cc8a4907764da46de8c81078a1fec3fb878110f232c43a3875f1bca19146eb84c3087236e40968de119ca06d46e081549bc31534524854f07764da46de840f09c237242cc8c81078a1fdc43c84af19621d1c3af8de50c8a130c09684611ba20f5c2038db9004a00646eb84390ff61e0408c8dc125d205526e0c59909f251b26dccdd7078a1fec3c087f10ffa0f840068db91b8233946e281a91bbf056c6e6c2e51ae13716012801901a137062a5854f03fa081405881b503aa055455495b109f619a459b4db99bae153c0fe82050232123467281d52b6932c62648dd71bca291c71a4c81808235c2524c4e11b92166420784611ba6136c5248821104a1ffc3fb83e1185300041e24a499ba613846e484af1ba2292421d8dde9493103c27084db1b9216642578dd108c20efc3f887fd25ce0f842aa800b0832141c6eb44e19bae12bc6e8840f0e161c641e4840509c2131c2658dd30d4a291c26d8ec689c3326c207854f0a9a1d1c0c084e1098a374c26d850714791386385854b0a9e1c642a686a5148e138495d49b5a85e12d2257cd1719ca03946eb95bf1b7226d46e48599007e0f1468b87fb19ca1dbc22384ae936b051c6eb854b03fa08142a68e4719ca07540da840508a6326c4d8c181136a26c429289b688bf051c385854b0a9e07f410287190a9a375c22f8dd11c8e33940ea81b515162a3c54684f50a4e12b454986690d49117e2078c81028e153c0fe82051bae117c6f28a49098a33940ea8dd3036a307626d8a8a88bf1c2c38c86530d2a1a9422f4a499c8e37442a7854d1bae10142628dd309b6141c60c4a478d2a37923a9c2f10ea63724521c26b1c651d4e20782e505e21c2c2a7871904da37fc35695c11c7e136c2028a1f29a630722ebc3c901a915ae402879e881f103c2b5456da77e0554a64866926e2289a2b5c54f0aa2291a207c59b0a9e153452187470ad63a7c1dd93690992131c5249325081e0b9ca8d456b9486039475b87470bae32c4019859b045e11841d98753264a18c46148dcd0ada215c3cb824505f215ac2c08e388adb17446a4856d1d3130a62a7855127961d4c99286310766290c0728eb70bae32c4019859b045e11846ef8e710ba2174c6a48dd08ea70ecc52187470ea6132c20747538bae32c40198753114d103e2a78551081d290e2eb8cb11852290c6e04c298b360bc4aab800d1bdd290e2eb8cb1030200cc6808a492b823a7c1d982671b9a166c230854b0aa2290c2e486192aee1e7c3b087f9010a229c07d8dc907fe1292521c5d7196200cc3d5cd5510d9175e2eb8ee88f270b0c1224703807a55d22ebc4031a9d15b62ed88531bd915ae17382f31492370418b8baa88c316b42d985b10ad632c4ae7856d18521d1c2af85d71b82378423045d7ab9e3be22b6c5b30b6215ac65887931b9a30a4178826b1b8115ae2d985b10ad629243c9855f18520b94173874708c34c943818eab09961184222950c8ad701d42d885b30b5a1c2c2a5854f0e3215342a8856b1b821ab40c28de10d3a289499286470ada4f2c20383c914661384755456d84161c646e6832b26ee0084168456b8f2616c42d987ab0ad6290c992456b8f561e4c323856b05ee30a22b5c5b30b62570474f87ab025e0604018856b0ada16b42a785511d9e4f2c9bb8ee30bae371402880210eb23adc3a282d3012a0d4c6dc45d78b6616c4ae08e9f025e0604018856b0ada16b42a7855127964ddc7718dc500a200843ac87630e8a0b4c3fd8353114e36e4230809b1c8e175a3d5c5b10b66157c3a38c2900663b6c99287ab0ad61fe445384cb08c13b6e61485b30b621e4c2d682f91c7129262a78551149137863c982f31851290e17e8c288f2716cc2d887931db64c923c9ca430b6216cc6f093d1288a1e4aa38c66907214f466f093d128e230a23bdc75b0ef551c62d985b11962157c01982450f3e1dfc3b08081001a51c29e8ca430b6216cc9e854718f26056601e8158a88b060465893d1ab963be61358dcc9bc311842af951b1851290e2d985b11df23a7c6e08a4318521d1c0728eb70abe15a4a8d84611c8e175c26593251bc2221c447881f0f42091400284b70a0e3aaa77cca4318521d1c2d985b11b821a742af85690992131c992846100824f42521c5b30b62370434e87190e161ab42a7854d0aa2060c46d8a43025e04b474f9369149338349e58dbc948716c42d98dc103061c6438586ad0d3a152c527854f148628942a68a490abe4efc23083c9179614947554e9f8a9e15446e993cb1d3d37862af85691bc13ba61348dcc9dc74ddc02880809963153c2a88cb12796326a76dc6530e161c64a9d4e398e8e039475b82f31b8238e4767c2671b9938e6024854f0aa24f2c1fa93771b8a007c0e880d1091a03626e0c54f0aa238e49e58dc09d6f153c2a895969c5b4b3c3ac425180a6172c3d182509853) (q (ReplayFast.packedGroup 6 0x2e1e1108b86837f14a40df4edb822e529a767c0390481248601e89209d8f16649ec499b8b66266a75bc03b2b791efe2cf87be917b0e6c45e4eab81ce511a74fc195283139ee10f94329ce308849a34d438b4e38e20b9c1731a85392e01995769ad301046b44e4786f253ba721c215280122a61d688a8914f0eb445348998466226244bc22f112d37762a692c488bf117c6ee4e3980824c8271ac23b0472384e1c5839103360daa6f6c599078537962d38a429bc302546efc5d504f5375e2d183c49ba71a2ca484dd18cea0c4a6e6c4b91b93067428f4dc185e20bd47aa4dbd9e923e0c1788f309b3f01bc1fb4d4983fe07dc0ea406b80d608326a1c25b0655345e1d1935f114133b667682e705ca4382676d0a305fa47b2672cce524020bf48544ce585ce0b9487b4cd7a8860b4a46ac55101da0832469c8d311aa164249dc215043e086c49d4bcb8d1e2f2c61d84fb145532f641f88229947328c222843b24a5328e922843f24850c0615b8300990718342c84b8781be52ac9f048af8e6a22ba553c0e1149f17fc2344a438082508251fc0a1051928f638487110dd5279639b86a4936714949f041bf831e085c0df475f86720cdc52747538ffa215c2068e8e8d37152c2a68c21151a14d4612440f85fa0ba46be40e381c613143af8ed501c6132c20784db0e8e04bc3a38461081e038c34d875f13660ef422f8d0f13ca368c3a98a3d030609ac7214a3d806e367c77749e58a9e330c0c083c9143d26ce2d4854f03fa0814265874703aa28f44f295c9198606044d94a3d8e8e153cae48cc3030228aa4f2cd0f006e02e44f295c91985279602a818107c234b403e47bb830228fa3afc40f0d36038c2a5854f03fa08142a6875f09b61eec26581d5136226d461d852d18c926d62a7854d0a6614a461c49b18a96153c2a68a97154e149455447bb89b6153c0fe820513621eec26581d49363136c2a5854f0a9a0f2460c852918351eee1e48a8a8ebf1a6c07184c50b52117c0fe82051a1203940da814703aa1eec4d8875f030609ac71f475f8d36038c2628d0901ca06d401b83bd08be1d7c3be879d1b3a1d4c9ef8ede936332f40c083c9135d1eee0da854b0a9a57244d88cbc8d37038c2d484592b92038c2d484c5081e1164265869b0f7626d43a3854b0a9a32f40c089e5145a2f2c5178669146f149c51a49e581c6103c262845909961eec2d4869b1c8e3af421f8ede936b1d1c2a5854f0a9a57244da8cbc8f7716a426284cb0d361d1c72384db2b92152c2a7854d0f7632dc4dac181145628f42928a3e8f77152c2a7854d0a0e319461c8a3d0a62335c63486691d8d1a6e3a38e470a9e15342a88ed51d82136cae48cc3030228ac51e840b146d171609789e481c71eec0718747099203945218599081e17146768d0919c218f409984db00824f3a2e2c7bb01c61d1c264840f1486166422f83d708c217142038d170d3601041e287f10fe6207c3a5826b099211849d2869d1c7e38ec6ff8d3d1c851a6e1d78d7d1b3a36bc6cb823509b618f409985d31369171607285c5081e117c1d7869b04d62e1c6be8d9d1906136c31e813326712e1e2cc8041078a1fc43fd881f0ec637e465e8ca309b654a22e2c599081e117c1d78b8729a61a6c13585c510d61fe464180410789320e4538c968b8b166423085c50c32152c2a8811f09492e1e207845f07ae350a3ddc0e30e8e0394521845f0f520c5c3dd859908c23384679804114431a745c347bb881e290c071874708be1ea418b84c90b32118468b87bb1b0238fc7258e3b0082136c2e9843b078a1fc43fe92e707c2002c51084188f77103c52180e30e8e132422f87a9062e345c38c870b0d5a320c6ce8d970f76141c6d14c838d3a16642308041170f31b49d2469b8e321c2c356854f0a9a1a6c34e8e3f19e6136c68b8c191c7628862838e42919f04bc0968e128ebf05740aa8127025a15b47098d9d0c8e0b4417883171c7d15b62a7854d0823191426140e388be09a407141d386da074a071ca43081e166401f83c50ff61e040a383d7080e038c267854d0c8a153c261812707764da42a581811946325c172815b0ebe2e1a071c40f07ae101c5218599007e0f143fd87810fe2117c385854b0a9e1c642a68551143e288450e8a23119e33942b680e3024e04bc0968e132992191c6d886ac81c70f641d7815501c61d1410b818f0822150426f84db19064bfc287456d8a96288c2a68a210a9e287c01f83c50ff61e0432986450986049c2b64ce5828e153c2a68529099e055432281270985290e20783d70a96153c2a68ce5148632ac2038181143e288451194c90cd2289c2938e80948733942a7854d1a9239ec32284c31b16049c2cd803d0ea654c4521845e9b7304bca994d4999ca051ca334a438306290a672c40f08be0f5c072874719f2132473d84db1d0233946a1c269080d33962a7854d1832141c68b8e769963191c3374c9b807a55ca640c1d1276d292667081b51b45291e31e865c92430bc4122455590ae17446a444e19b4606dc6c244af8a0e5614462445f881e1c2c2a5854f0e3212bc2708dc90aaa117c64d81811446287c26d94c91ba6247e26286a48aab153c2a6855101ca1d1c67284c71c8e374c6e884db182230642058459180d1386257840f08c21c2c38c859919021384072874719ca35c411785551ba6) (ReplayFast.packedGroup 6 0x13dc5ef5659acb22ffa9e9c73127a618829f1d3e32cb50aa62dc82a8acdf2bdc4578b0ea677166c02a933aa4871124921566d8b6e11c430b564da7e24f8e9f1964c919b026c466533d80be4cf2a7ac03329e959ae2cd92a8acd3167c2cc9160accf166c2d085a724ed5996319865eacc718c432f564bac9630324ffc33913fd4cee019933b0489401602a80532009598602a80532335597e01e8f2eacbb16841224a83acba2bda4dbc9b715054f9639993e527e55976530837115dd2e8619d8ba0ac472c8427d89caab17086c1a1965a9507588c541475f8ebe562c1a18a00a85f50bc4e455678b36559ab2dc733075559665f884f91425595e2d3950cacab13c4a655653846e09bab28c181215d593e9f193f0ac9b1ccc310564b89f6286ab24cb0f09f62722b23c3b7076a101a4dbd623043608544db55a9828a134a288c6b3031e14bc288558b8ebe2efa9adc5b72b514bfe1b492ff06c949b6298855888db1774236842c8fbb562c6e84397872e19d419a82b7110a1f4c3ee92699ba2079e0f3834e970b08849ad48ab970a49a4455844b088e49b29adc0b90a664d6ab22c05f04a5562eac587ccac8707dc2ae5209a40a483c21d9208ac731e0443655d18e5e58e25b2c0e101be2d92a02d5d1280a4f0a4a8c21b04222542b20d0af23920b94892487190e217caa4cd4990ab1040e081855892ff5904b21897f06822512b21c33d067e2532b20cadf12ee0d0c4a0559780be565ab1fc043011958f609d84ccac774c6c70584ceaa9b0054aa654058e221c24a02429b81ce0a6ab1cc725180158de877915b05ca47eab1ad23d2052112490d4c71ab6e4c6c2694a4198e258d45208a4cac6b13ec27c8c6a948313d452056338b6e0ff2b18c43d21ad58be9678e7cac5b17c477453738be24dcab15d08105d24482b14c64705a1589e17390aa9807280c19c8a1497832f046014def8b4237bab12c4bd09dd588e1118217043a26b2b10cdd32995587e2db83f4a9ab08a42ae40238046007c00a825b258e01caa65d4cb29a95766aef95d89507284c1088a82a73b4e742db8406ac3b14dc2978c42ac3717742185619813e0274106561780960342b0ac14106aa0b32b09c5df0515584615b9484ac1f02a4106560d82ca0cb2b05c18f03e52b9629981ba91f30ccc57248f791f223dc2c8560990361faa561c0df1585581e2c085870c2d581619e8adeac07580c52c83711599580e1bd836f14b9580633792aeabef57dc19655ff897613baafec1ff25e957ee27584c5080d57e61e484d6abef07fc1b555f587ca13aaaf9c04902c557c611b823b064d57be019933b1c95320e3088c82abdb1c2438b86a4abd729b41bf8b46a6d3495c9b49248abd30e0452f55e7aa0a28f2af2c255068a5612af1c4bb2bc313bc275817507f1577e1dd83b709d5577638487170d5922ee45b88bb0b21243e486890f0b21242648289090b21576e1fe806f0659576696484f0abaf12ec27548179d3e205c755478b8d66063c371878b03795756aea8343067e2702aeac9c706822b3aae9c37f14d557463368a3cab9f02e453055c3804a008407c511b82ee0cb2672cce52236570c8b154cd80aa54dc696807ea6234c44a6655c385d20bf488f55bda88a55d2adac1f50a3d2f061a18337178156ce11288d4ab63059c6e847498eb61d229a7c735269d446e672907e99db33b488d54f5a9ea01eaad5d2ef02f155a60199568ab530f9430b55a3867a0cdc565559da56e40ac80f843b20451b6636e86d92475566e7e28fb508863c72acbc5b507c5563621d83c6ab1300cc7258055267556160bb832aaaf7010480f5551aaa21e5a965c021011937566ea879a82074b2c08155758b6a5632a36d46d166d55ce94a9067087a49daa64c141299155b610a837f113d20e641c87e4aacf00e4ac18d32818300e4ac180c0aaaf3ce41728f7a9eaf0b947ab5311ab123cec1728f7c9ef33de479b41c3a62210620e0c1c103be070aa9dc03d048154c625c80ea9ef30b947bc501985ce4062a35c2fd1bc91e163948784a2a34e94a3583be98e331e452984f718e1446e8a8907705d2446aa23c09f288d54be023808caa37452c7fc843d22ad542e10e8ee8a9df069c1b540c5818a455c8a5843922b9537e2228feca7a3014c9e854cf8f461722a66d5891ea953261aa82d2a95312e42665491802a568aa3ac9d3139f13d44e7546d89f613e45994b3793ae2d0427b8b36a8cf4b849d15447839203429ecc04927b151163d38805267d50ce2218466a673005c99c542f96260d0c57b54218ffa0f82a0cc0311e8d503e57085f115a550069d8807ea7b307440b1802501a1454e09f84c2a28b095419540c5818a451c21f9144818b10ec22291528183031400180c0a7a300d403f936707854f3e0cd836685530aa430b4af5a79e0df41b78af4a79f2bb41bb8b04a77f40cc21d902ea6e34dc48a284431fd94dc6224843b1fe14da621e903aa6bf028406a534796462bc41b98af8a673007c0465325a4f64a6421e906aa60704f416840d986d252ec0d180d8a5ff05041684ed19da24c82979c15b25d3003c06152c58b3251b295dc039260549162a394a8a07f177481f52438b3e4bca68bc21f1a2d2c962ce8b24858b0b9c1624ef9887651d2774c5272999340601e8d009bdf0bc46f74ee3843e503a3c2c3770f09))))) (q (q (q (ReplayFast.packedGroup 6 0xae615c8d3f1b0e0e7456682e51aa10ae62a08d87016a08c41ce839f07422aec47882490e0639cc01c9493159a381415c87450f2e3a6c1204703873a361c67a8cfb1c0a1c0c72882df15991c0e1ce8dba8a830e741cf8ae287b316841399482872f086c10f894a862317542fc42c5a89a34a2161c233012a1d1202cc0591b450176118933c80b3152c2a8805905863a0402e8459093a050c02e82c31d0201642a5855108b210142518cc301f61f2caf7405d80ba18640a182c31d0211842e4886310da1ff43d082411c96000401e8cc31ab6572c2638ea51daa136c1f042c380b2169ca86854d0aa210dc9b28ec108763bba02cc725198615342a887d91d02016476082c3085a15dcae442c38fb23a0402c84531d81016602c805d8b423bba02ccd0f012e1c9466187d91d02572c7528039045e090407283971de60c4401c82410f3a21e43cf877f0f2e207c9708097075e08bc642854b0a82154416182fd0ea21c0ca99815b0cbe548c02f805d00b2397410881ab0f1e07cc3eb87d109f653641628e191c8e57049c98ed51bea12d41a983d917990e5e3cf95cb1d4a0ebc1cb82c30ea2017ca0347d99a1e00e42d382410f3e1fe44548eee8e4b343c01c87251de6169418887d91d8209043cf87f911260f147404893807209043cb822f0a9a1544229842d2b8a174476a83b310ae11840a147d98e4a3bcc2d28d0f012e0ec43e58039045e09043cb874505860392392c7250f97153c2a8805300aa3a1a392cd0f0e4a1f2c76084431ddd1f2e21b80390a9a154421695c5085e3bbc2bf8ed5003e16849bb8c751d4a201c0a187c389b654da392cd0f0f863b04adf8df5012a595c74084c51daa0ecc39247c39a1e0ec404b96571d021c9639282c3072d1c9601c822f0ea21e7c72581428b5f1164a8343978996356a19ac5a51d5a598a161c12f025a0b0a188c6330c620b0e70c95c11da907be31884b683db115c02580d283d7166c725943d1c41079eaa8824083bf0cd415b86750d6a1c9432b87cb0f86224c44e830105fe1a7c370859503be1f641a781eb072e186c2d7803d058609020efc6570d6a1c9415b83350f96227437086e30cea224c34f85950f860c0417f803d03ce077c44f8771060e1a3c3e783112b6237442d981ed03de05ac1cb861b24d22bfc1238a15068e126c137947d128949a629a81552c7217220efc335056e077a3e5c7cb0faa49a2b87c0df0f215c3633f84eaae1719ac3328590ae130e843098720adfb0694b7e56d980865b62b83d6730a755c163618591084e1482b81c6430c8a3722b80c1a70d960d9ab7fd2d92d955bf60d0802aadf712e4aeb94c309da1c3c34381ff2592164421585228843108428d5699ad321642a08c1a728211b0e36186c70b215be625c8c42adef169436d82f92cc55bd66df83dcade71e84a4156f1897230c2b77c5490a8a026c2ed841aaddb15242a285470a8631941f28c5aadd70ac406b56c3ad9e5b0cb6b56e98e7a5a82b73c73f2d415b96051931cadc74e0472956e18146012406a56df81460352b6ec1a901ad55c617e9570ad9715242a296caadb718c42a28547096132f62a285470c625b5c65e84b0adaf15142a196d6adb3028c01553af8a8a151c31893af078d5b5e36b8538a75f4ebc25856d58a8e150c0c084ff2d8e207c41656d39b7e5b1ab68c83110055b3e2a485450ba6104aaa2c5490a8e5512b66c83109fd5b2e04b8414ad9306d429d56c78a8a151c09784b2ad8b1054b61d2e710795b0609d802a832301541ee4099a5c2026413e81910e895afe34e85cead7b174c20c56bb805e01fab5cd2cf29455a060739680a69f088c9a756b7873e1a043905561815a5582b59c0712d655ad600d802701a94ab69568264ad5b5ab417e82e721415ace2df83f8ad632c54568865716255abe1dd84bd279152861ad94a0ad5b41d41749118ad57510c16755238b4a548a326d0f121ae10e487346498c9a192439046418c86190439056a98d820daab53d3510d9217941b456a582be05849e453bb81ce4eeab51c67d0cf61642a78c21f29e15a8633f86a4ad3f549c97e8e14a9e353c4084569d8e6e1baab4dc22503a95a660138432ad2f139403783fa810b19fc2784083810a0004041569587ea587cb49c5bb0e411ed65bc87b4ad2308dc155564da7520aaaa18c21f2c992f6ea18832c8823135c20884ce9793087c1d447b597b60dbc5e446218c0218843da8298ad03180ca7e96810531371e2a4839b0c06371c14c5403a9e2041a0a9c03d02a5040610f940302015a3e568968d95ee0df458a568b8bfe5932b44c5ff02b9092e566824b15c11f761be872b2b3e0e9a0f0c5e10859077e0f081df0fb9079e3f387e30f9e1f540f38312ad0f19a437956858cd22792b41d44129fa5a0640d87b8a80f038c0a1415d8e66501c1d2415782ba00140ab555faabe08f2b3fc03107890aa62ef82a8acd3169cb3455d18e5a57424a8c21912a157fe34195feabcb1a04af255b1867656c2aebc6832bad50563019414ab0b00d46eb54838b423b3aa3ac68b2b094ed61c393b4a57f0edc95f4827825e209aa36d48929054e6eb23939aa73b591c9ce4b37966e51b4a3a567d8b2222ec48484f711fd59ee2ee842cacf308fca908660acef07fc28f5675a64214e4b39c83f0fe959c610a93e297e713dc5f94bdf9416) (ReplayFast.packedGroup 6 0xa639c9438803b00a41da801d0776133c0a38163030e447c8f18187223e0edc1dd84f30b1a00a41da82d1099a4ed43298b69076e0eec0c384ed2bbe0594338911f09e60e9c48b8adf12360adc1808312874f0e9c1db83bb030e13b40b284f309f6231c45f88cb056e3744180c7cd0f8a0c041b788f4874f0edc1dd818709da07dcaef87070aba16342bd85890b0624220c3c7dd030e24bc8f0959329e6478a0c3d1e1030e24dcac991e2830f23d41da83bb099a133ca798669028e236448a893902d2086c1d3833d124a1f9c3c1818700ea591a3eec3b50776154c26686530fba13dc46d91e10cd23ddc46e88bf11ae149c39488f504460df4a4689348fbb0eec1da84cd0ca616342bd85890b06234c27d893123c219a47bb8933122624b429387dd11e924de46c84f9126d236e27a84f711b523b61bf88eca7e703b423a53ed8e5653c29e9c37d28494e4e05c8b86a72308540c781bc926b1acc39586e291af235c27b89348fbb16342bd85890b06234c49689330d661f729b8c2050e41358e02085a70872358c69e533d8d020c9a99bc19b06c54c66a79866ea6034c3428d4273806616841398240a5ab174c21d85f4857b1a0415e52d381f60aca934c59f0bea4c641e151f5823e22aa8f7c5b52c89205e2928816a3d308840834d51844252ac2ac4d3f9aa234fa8f1c58d0af60ed41dd866f0999478601483b5003a0eec0b184cea393457c88e82dd225d1d063a093dca23f19fcaef511b8eea041284fc1ff03ee075a7bbc19d29111bd607b86f49de70abc1454eefab6e4c6c0a092f49dab17c49e94ec1a6e2546a6e5cdcb05f234fa6e5cdcb21060b8c8374dcb85c20bec89149e9971213ec4f44ce79dea11246894bfd8b7619fcaa1457188a615c23a8d6ad0ea12fce2d38ce69707588c58e4a158aee372a501ca1517e62ff24f9ca0313e60cdc1998b829d6f05c47234eb38cfe58925d4d6672cd2452c2ca914896e71c1c27749f393e60cc450a4a0396e6280c19e8ba89d5b16ec33f83fc9d4b002c13d4e8783a257ca741c57f08693a0604b80be9ce741fc170911e9cbb16642d98ed09ca344c434a913482f705dc1fe412982f604a40ac4e478cfe13ba718d70b2d4137b6345911a9897312c6f647518ea2453270cd30119c5383e0c28df89c0b55e4a9b4df58b7e099c98a826487a711241e9844b23c5379eae789629b77007c00b95189ab74ec42e54c7d893e0ac424e4bb588d65aca42cc0ad0bca0a2a423d6cd100511be053846f085d0f4e22591fb176a0f4c22590a70b2a132c26391ff23ea004626d85b1075e1a543188847002200341f088030ffa1ffc43c886310b231f432c4bb58886112c21b8dbb23de47a42b8cd7308d60f5400a8017176a0fe21e9c4370896110c1e980170ae236ec70283d4908f18c42d8859d09b61a5425a8821103e1d2c443956e8ae30f4c00b844b086e211c8ff85a9098a0f546fa857123e9211e225859d223a47ec17e88970b621e743cc88790e961a546ad43d38886112c1e9857f1c32379c26291ef23fe060442391e900aa44742ce8e0e908f0ffc71888469bcf379c22591f49bcf38641e985770afe110c22584370ae20f5400a807d23d20fe423591ee80fb060409783b3006e01f22b8c181025e0ecc01b83ff23d201f602a84db1bce15c42b483e1100e1e043b1801302aa02cc03e4de7830204bc01b805509b612d46f388289c63005423583f89c3310dc22583d30aee37d6ae48f7687a7112c21b83d32b923ddc21b844b088637d48f791f5086213148ff846b0b3a47a40c08055223a383e17e889729ea1e7c05c877f02ad37d61e98443089610dc09791ef086610c4ae4850508ba11ac7bb91e91a73015426d96f509650f4e22585a923fe0ed41e9857d1bea00ac02883cb0886112c21b911d112e1e5c3fe91ef23f6381469c84309c0b47bc6b991e89beb16a4221844b086e049c6fa8443089610dc8f7911d23fe47d42198631112e14147074df5898210cc8f74de78f021d8c0aa80b900f936ee1ff91e89b4711747474d87801a05526add5630cc1354617382f905fa427a69fcd3f05ca0bdc8f04d3fa19e0b7c8564d0f81c208541ca85492cb6569c3f5960b0fd221f43f5881b0eea1ccc10f94db0bfe03842ca8467020e174c05985f925aa5af267dd3ed020933d61b893f299870cdc9f14ca78bf24b4c9c94c85a72219ba63ac6690dd52e7e15b91c895c7153ca2442d5a8860b52566c1770d16095419641a18342130428e44e989d20ff255dc5a5266d294e11281d691e32f0452941e38b4e3ada085c0452d81041608281e3021523b6395818f0a5e2f3a474c0e12a2122a6070947b154d22762ac94630a25224e2cc8eb283bf0ddc0ef47d9850e0294b0747d78d021ab23e8c7d12c0a28ca3e8c33f068627aa3e5c59b047d1e965058b9f06662df23c7d5ab04191d46b5691e705ca4362392c5a70b36486a381c59f0b32168c9544541a98e2d12160c2392d210af639e83450d590ae66c382b90a8239cc01c82bd1a7e0b0467d8e04858302d41cf82e50e060b0456542bd9b0e150401c8e73057202d4118839d073e524c7028703058223b456582bd05b238c41368e83194e014c3d28e7c858308c416082b7049223a4aaf4703873e0e8455b82b71571150615c839d19ea33ec5a58dc31c0a379c1a58dbb1ca1)) (q (ReplayFast.packedGroup 6 0x126cb5a86b8832b1ee435a867304920b041cd823b046e1634186944f0a8a065424988b301be088437c80b10fb623f430194e30f221dc40b2935d0faa0cb4450934b061623aa3edc47b0f711be612487b90e724d4c013858b0df211ec21a449389261ee635a8673017622c43dc88f311d622dc48293e90fc61f543ed94fb033a2404a4a88e68fb722c4485867311e622dc48293e90fd6214411188fb270614943ed8900916f22c405d82250492162c24888fb023e1ae23dcc8b1023e1ee23edc0bb049237740ce86f30992294a3dcd319047608dc6f688b10f72124424694ca8f7322c405d82250492162c35c88fa8df302ec12481db28a21bca35cc43703b6076495c9465115519ce35a92e511e51636124873926a62402289c21f0ee21dcc9ae87e911421be41d5430d891e2412184c7310b1909d633f96848177238418488b3061209d411d823904924f14479911f042a08ec11c8249278a23bc0c6849111f60b04158890b069a1ccc9f889010fd61ae429687e10a262f3c74f80bb2d3e5022184c23b047209249e288ef117623cc186818f0a8a0b0410980df073622dc3aa81f30ce61f8c3dc87db11d62f241d1934b0df20c2445048b7847608dc48688eb1bda23fc0b488b6921b059c45b48bb84ea09241a689008ce70b0406f839b047608dc3aa87e317920e8c397832f267a24321a6c73b26a50c36186837111e50c3611d823904924f1488f891885270b7c843427584ea08ec11c8249278a478213ac90511c2085c11d823904924f14477818d121e09d411d823904924f144779117069a0b0411b90ff05260a5418688eb11e619c62a182c1073608ec11b873527d21fac3f181f30ce22172186c2c105260a542a1839b061909d648288e1042e08ec11c8249278a23bc0c6890f04ea19cc47088f305824fa43f1935d277623f4496847d11f519ce2a182c10736163c2be858b0b0a0a4c33988eb11e64fa43f581f302ce22ea339c2c1052608ec11b8ded11fe150c160839b0b1e15f42c5858511e64fa43f581f302d222ea13ac90511c2085c11d823904924f14477818d121e0b0413a8027003622cc06888b10c322e7c339901101720f648ef467385820a5445980df0a860e6c1a6867311d60c36186873511e519ce2a182c1073608ec11b8ded11fe23cc39a93e926321f8c339890c973f186400d802701a222cc4708237200202e41ec918692230b9c3199522921f241435a823b047209249e282c1121e0ac447988e11216447c67a892d0fc623ec9ae944108fa23f2487c23b047209249e282c111e62384459911f031a037c9f493ef0fc522c6160878385220aca35ac23b047209249e288ee86df1cac7714363825a0b9464d434f8a5e527a187c36f173d0ade3f1935d0fd60e6c06f821f11420c3c0f9424991ce23cc4888363056e23841248e430fca222c11d8237255e4c94329933d125e23ac4808b9f0f0623ba124ce430fca222c3f187d50b1e08ec2be858b0b0a08e413688e7049223bc3c1836512021c3c35887050a5e24bc9d386530d4a243a15bc91106c623cc39591e311de4ff4197826d074a1f8c3ea88e704931ad4458823b046e4e34160823b045a08dc11c82b7235a445c8b491dd069e3dbc13a82491c9600cc04c8796a7fb478c477891106c623cc11d823711ce4c945cf933d11d52e7e1988b9ea71b23ac6f6931911fe243427c88b6a3c708ec11c933686c723cc11d823923c60dfc1b1819b11c14c962c7823b0afa580298cc23b046e0d1499e51e3a3c623ca472c43f1f4d19c6338960c8ce719cc42e48838fd6206ca7e42c19106241447282ad05814a8633486aaa243420416d912099470f2422d42c191e64a844728ca311060abc25284a31166239465188fd04460b049f487eb0eea206c9938aa700ea0f5c1e48406858323941b682c111de4b961b788e6a5432394157890a861b0d34185830d265d49beb548388a4bf0384a7851e386e623ba8f0c8f3223f23841b888ee9237038448d5047843e596a441d0471105416e38886f0a08f122447bc58f0afa162c2c288f6858308ec11c836306ca080438882c09107239447d82af11053dde2ff96709c47163c2be93189ba3087cb454883855a162c651802708625ad4441890b1ba2564c45988e1194602e410988fd120217fc070840b2869374639d86bf1156146c26286ea9107242c6e88ca3116623f448880e10e4e536c440888310361fb49fe840b12021e0c47788f306e62f226e8c5f11221328e07b861505812e161ea88aa927311ec15949378a4e509249ac48f056524ce08f80d09263497c89e82e723b524be2978934925b14cca124783834e1e0a492c60f0555246e39794f0922f089c0ea491583360e2c0ed49138996131c95049098cd21c3c4f248f586ce0d8c46ec5e31c45236e051940c91b330ac547852f1841235e2d9859b0b95232e01f88ca91a719f42e048cba71a0f12463cb89115e2dea45fc72b2b3e0e923eec37d15411f3629a88ae80bb16d402e47c5842e0854109897c8f0708ec11c86cb06d5040e10b85330172040a3bbc93b07451d261c394388b1b08843bb45898e7a1a922c1c83b283622822bdc73f0d5913ce340832a87774c9482d926f0886411a1dbcca324ae492421c925c876b1d2404043a78436596a180d2e51c4100a61c38028830f2e1405c82ed0375) (q (ReplayFast.packedGroup 6 0x399c1c784591ca90e3e36b8011086e22ca15fc36d057e004422c8011086e0e3ca868e92871f004421b82f914863a3411f879d0f3621e4439865f0ade4dfa1a5c45f0e3a08c40a18cff08c2004421b8db51136362c1d6838f0e8e22441a581d11b0a1b6c6d793291aee56fc6cb85d310ae1fc41df434b82861c7444d838f0e8e1c4c385834b12b636121a5cdb509c21c4c385836d0dde0d2a448c62b0c623bfc6ce434b899a3614389854b040a1534ae08eff1afa0d9c2c38975147e0d2c6bb44e18d9e1b6c1c88d84871f362c6da8cff002210dc0a384d5173257043f887fb0fee35f420787bd0f0221e4096863311220b1c32f81a909c20d241c7489b88b2004238ec71d00220f24385854b0a9e1c6435294ca8e3b050c67f889b183e3a4c67c80e5036a051c17e84d51936570438e4c1f9136050c67f8011086e54324adc6eb0721226e6da8d8b19c203940a3889b09aa2566ae08d7c92af256c4ab852712b10afe36d82be9733166401f9320954313dc60f4a9980a638c251bc03d140926d66cb85071b391f463e88be714160d045be49359322149c4c447bb97c2149c5f440118022153449a89b50f76004427b95b8936b152c58e49358022152c2a787130e1631d465247bb946e28b23a9c71f1542149c54c471f8a5214d46244499823e54b2207c40f1ada349c1738d36881f103c71582e51b6900460088498893f1d8471840118a9a1544008842c893312642a5855119661eea24cc54b0a9a154430c89b5085a12640a187bb1d96047c6468595093e0ffc2028e99196e01540a184610b92218c43587fd0ec21f0c7188d091d79126624c85510a9a26d4216854b17321eea38ec12d1c11126621f89b508723a341ff8eb1080a333c24c80130286118430c871f0e3a1c4c38587190ea6170495c86eb1e0a36bc634869500663b7c50284c72b8224d23a9c1431b5e11843a9862b07961642684c4c70e8d1d4e1d8822f0b3617243a988629a0b0054a7c48f380aa23ca634c54b0a9e153428384db18d214c46324cff8b2e166c6da4cdbab8238224dac71d0e2600442f387bb136a323476584391d193236222843f1ced26d6025857725f612649af47bb8f7634742208eca8f77112c21f8d04802315dc2bf854d0aa257149b2842f003e4ddc3dd89b5089633fc6908d090b3a00440a149b59a3a03944d8c14709a11eee96d81fd040a132c0ea87bb1ace3b7c68e8eb109b606d44d847bb840a07f40ea854b0a9e112c67f8cdb1a12572426d8c8d136a1eea96dd2db1d1a112c67c52db888a111c68e49b5936a26c271ec66927812e1629888ae926b58ac17e9626920b14c49a748fd982213dc50e48fb839e17ea479c4db030204bc27f882d0ffa207c71e48c382723a1a180c3012a6d22fe4318e208d071a0c0b884ec91671a541df87f70fe621e43a592da834f069c365959106ce21640ee9410845b1fa443e87270c02504ca8b822d0c4522c62989424913b3fa481682e7201d20ee9bd94828eab0bf484e46918e4e17c4a8b46719c961e5c3cc8393a59e1d2c73e8307072517b6359852f117d0d3e0c7834e802722c4009848111ed162e2f893e28afb14bc44e44dd8a664e4a15bc4b909d908b62f68601044238d406f87310a860e6c3f587e310a21dd49ae85590212041c9c382990da200bc04a85b310ba1a44a1340138582004c30c878282d3059c0b485ce802715f445988f3120a23f416080bb06da1cd477193e90fd61dd441d802f0fc64d7440d94250c0653f4a0a94412776110404b80130a12162a009c055076202ec1b693e90fda1f8c39a82210a860b0406f839b045a221426e933f100e2004009880d2a82064c3aa8671056e05f4461458ba9fa5054a2093bb2a82204440587630ffe37e427b933e8afb24d42c5802708625ad42be801b121623ec24a8b84926b0b041488934898313040af84ce80d701bc03552c98e624fd2370c7270cae0cfc370942d2b494b1e33487370b194ae612394070b7949168a182e9222d478e07a802aa3c312e4afe94a4913b063c9c288392ad9085e0c7821711391a0e2758dd30d060b4288fc12f096d0a6e301829a9dab1c9c2f886e49d3f15740fb94a49c6b14c476a45cfa88a47ba2e6c5cf0abe1732718c0312ac916de2db9692803b0074718410b803a042a6fac01d2e15377600e96d89b970074b4c4cf5803a5c12361c01d0d85320e00e96fa98cf0074b7e4bcf803a5a92065c01d01952e7e00e945695770074b514a53803a505a497c01d2809008e00e8022923300746414911803a579a487c01d2a0903a600e80e8921b00749d04901803a51a247fc01d278523be00e937891d700749b048e7803a4d5a45dc01d258d22de00e92c8805700740154591803a164240bcc6715bd1f6e2b790588f7300f4488479180763fd23c5c67f2b1d1be610193708d731c9ca2c46b5843e0eaa339c37f125d163e1b68dca80e301c46fa458d8d7e1baa124c67b0491161671a80ba89d316ec274457180722aea24dc59b12410e5e111839683db028c0f64493814252821ccc3ff0ae10c3600e829105824f22185c52f0f1509262c095e2832b0e6492240bb803a1ee433980bb0492163c2be858b0b0a06541858485120a23ec47994250a4a24049f5967c8617092405d858b032a009c218942b0f721ad416088fb11fa240440b8905044e) (ReplayFast.packedGroup 6 0x33fe91981b5204933ce9ca84b4999f333c9d44b7fa5ce207cb5e800f09652dbe01c958319e527b65bf89ed066e2dba67cc8b709d933ce01c8e8099c35b4427e4cdb906213f266bc5d307b1070e2e981c2886b12fc21a4ccf81d656ea65bc90105a1158636e8560994f1754653485b8d8614822a7c0970a9d15ce98d86252b3107be2ce85d30762141c318885b0ae6203441281ee822304441064cb39fd244bc0da90708847108c28e4cab8a6a149c54641a38346067c0154c978e961732646c225114931fe69f924520e5108625c842098eb0d4c98d4c69861a0aaa625c29d10b131260a286511b612f5686692511f3a2f543ad8799093645025eac05517a9307e2cb92cc97ab05fc0188080977f53ac0b784c2977b39a41738e00973322dc0b08d4895b302a41064ab196222c1c550c5f116292926218842f0bc2147a521c20d173e25d251bc67f0d5901ae0358185030241c2035cf4303063c8a008c01100d516de00885b6936b0044b55497580224be23c7c0110f1d1f6600887d885ab004416a495b80225c224acc01119ad253600896188c9300443244641802219024a5c0112d29252600892ac92870044b5b49018022510a477c011257d233e00894b6914b0044a5e413f802204fa44dc0111201224600893408f2b004445245bd802216f23a9c01111dd1d1e00893488e430044977471d80224bc238cc0110e410836008820c8e27004432491528e17112c06146a78022071497c43f9802201ac1fc469b8bca02b422984308c672ac43a9456d807200dc838412b825606ac0ad45558b320f122a8c647271d153e9ef80391b9d15362da88568a971e643a58ba4858f18f416344af97aa13dc50444ad9a5a197a230c03329ba4d9c1a543ad8892595a1a5c0331cd9082e01d83c482b3009414641439296252427a894c81cb0054a3f40e392860cc44a24059808a321a008c0590416152c2a7871901c605642a88633280e091c195801101ca0ccc1a08bbd09ee2efa072c011069618cc07187190416501c123832b0f52051c0728d8119e612b4698826f01164f62008c34b0c66132c0a180e3002210dc2308d81075a38ca230c55102861a7456f43c18792532a1d6c59914850d2e1a58747030605621a5c7470286038c0088437078238cc2cc84cf2b8237fc3898d8082b3038c008870b0a96153c38c8159079212ba0acc0e302b20d2c0a183ad1a0237fc0a3854d0a9e1c721d6c15901c61c641058633280e091c19581430696166c1178461002210dc3a380e5099613243d48cf31c6638fc6ff83ad1c72358c31e87f10aaa38ea0acc0e30e32082c3199407048e0cac0a1834b08c2004421b81590e8e154426587a90d3a2b7c16c8e0900824b120acc0e30e32082c3199407048e0cac0a1834b0b36248417895330f3e049c3bf856d119e191c0ac46338d360f041a5854f0a9a1a9c17982d90c6638aa353c14306961a6c1e0871901c61c2c353859b002210dc5218e930d2e2b7a34dc3c102860d2c2cd80e3002210dc7198e4f008238e43fd87a10d3633a46ff469b8a9e1534319d59909990d2e1a58d8b078300441e484ac8697050c2cc8011086e0efc0718d810fe61d2c0a1899b01c636043fb88790286501c6da869706960f02256c4ad0aa3038c38587190d5912be35694ca88bf4b9c40f84ae87832c946d7415982b2049c16888ce871f136c32f8dbf2a510afe2d382f1148508161998ba683fb01140b141b1825a06d464d419598562a8451340e384ce038c6b8845f032a353c6c885b5057e004421b81b11b16050c2cc83bf0fe21ff432f8d9d0992349c01f81fd0d1e4b120fecd4f1b22004421b8599077e1fc43fe865f1b3a15b401281270992349c99f854b20aa232c0d48edb149106c6071845f032a353c6c882bf098a367426d80110a9e153460c8453136906560718d7108be0afc2a5854f0a9a325c02981951b16132c2628d271b3a04bc0188181299619a44de81a9035b02043bd8154832b038c64b8d7108be050c008843708c2312ca6983c081c7050c15f80e3071e117c0a380110a96153c0fe8205299619a4319845903a9038e1c78147057e038c22f832f0a9e15342a88795099e1044ae0812700420fdc0ca94d30d35065601e859b002210dc1df8c7f0fe21fec17287fd259e1e0470694d302aa017c8f7957510ca4cfc0d681b101ce06521c7c2bf08be0e3c34784ad8a96153ca65438f8e8e132c07280e3002210dc2a5854d11ae0e3c43587f91a8633e40e886330cd212b46114795802210dc46b886b0ff2350c2308147146e133c1728cda8e9f16648a8438f8286004421b859b11ae21ac43387f910e6350c72a8e8d002210dc36e92f706220e3a38ed599099d117e22f814300220f241368461002210dc3a78599077e1c743f983070f291d3e2308d8b195619c62cd86708e3b004421b83bf2cae1fc4b178c968e270b94521469b9b163404704465f89b64cfa319c54b0a9a236434d85290a4e2a4a270cad915b6149c57041efad7a003c0f7440f8b4a0b9cb32438f9cee56fc6f5434b8c6218cc4ac8d9c857f00440a18cff0e3a0d2c15f8147007a1164008843709aa57042078a43048a3a4c7468e090f3a1b5c319874e857f050c1a5871d19fe1c4c3858747057e0e3c73586eb1c050e3e0a18cff0e3a0d2c15f874700221c4c38586eb1c06)))) (q (q (ReplayFast.packedGroup 6 0x178c2ef8e54a97b053c185548d9616272427c8b129c9333bc2248e48a2e30104a464ffd9ffa0f4c8b854b7810a4efa9e8d3d115ed52ae0fc84749db70e7c76d54958ad64cfa9c1c03b2705523601c803d1fa952261e48a92a8bb1c3c38286a4953b517454e4b199642272c27c8b18a8ff175402e547d8b0e0a2aa3dc581098551a6342875e953f314c5f3837f153d518e4a3898f09f2261aa2ecc5117ca15f462251dda3ba0bdc16f90a8a3bb477417290caa89b446483a82e1226d31662cc8c58a35f46bc172909898b331641e2542d95b62b5c578c4f713811e165918b1d15a6298c3c28af09a4308e469042178a52085a934c44924d1330e10d8cc2825700dc0954ed58b420c4238fc5330e3d3ace2958ed48847193ca1644218d8e10820d2c1a5084505c60b88eb289d301bc274408b8112021c0458013005516f612385bc830f14cc0c352698baa49a2661c6011985026611980989d630bdc17c90be980b5644acc4b71a1160b948b54a538562004ca264a0185f20b8c88e42379d6208dc192429ba6ba205414d94fd04e210242f3472d8e5a30123afd5f114a50cee3af833a840b08145b889f1066228025b8c337067a2dc24fdcb6b06620cf44fd4eeb887648aa68cc1410419342e6858445088e3462685ceeb0892342a4fbc44324550706a2e81c0913f1cac4fb889ea8b319b447f534ba6963e62a2bc8b709dd513647f92be8a9f110c2a75449843a282aa22d4451e2e10ec78f5445889210f47db413f899e04fc208534ba4b644f40f5924c8dbf1ca436f4a1ba696286aa21d5d513ae5814581412193a62d041a18afe82230484088497792ee1c62612cc25161d50f6a158b38984b2c5457b968f184950165709405159d504657a824aa7934f24af48b04938b271c4e989c5282150e655d9684a86b1ce437853f5a7ea2bfaa16c357059d02ae055842e886b10d42c85427960a14c457c541b86ae2562646c391191a0e2aa0bcdd3277d032e0ba80caa8234ff49a7540d842a0eaa1b8c3712a9d501e33496850e1e3ae2a02c37f14b14ff64ec8531139527164ec837313894fd6ae98b42a7df1cbc3958b48a7a32c541bf8a60a7930df41bd8a70a7871cbc1d253bf93922c3c27b8b0aa4df49bc1c853a7a05a112c91d53a1ac922c4a2dec0b50b794e5658a8af714c223b45864d319a620e2a655d363115530964828b069527272c58c84f716391816303860491b323646558a930a5230929c9d6a1098a391a1b2c1ff015e22ea0cfc369033e32dc1b2538f873e22ec015820d02820cb26e3c0e71b8d4e361688e12a70b2f7c5f15383807e3f2a9bdc6870b814ab60b892aca6f31644716c6871c594dde1ce820ca6e319a4b4e53678b66533c73e445788ae4d529b0c0411cb9169e2d393d0a6af0f24652535387da00aa9a5c4f7180d4d262f1828880bb0ebc02e52b3a5664efa98cc73d0d4a1c6c98c53418b520f5298cc73d0d4a5ba498c53259c9e0a2c2bb83d5002a00640bc52b388864aca98cc70f12954be66f696b31ba54bce605942517a54bc60398b9e9d731ce43764bb1976228944fd833914112ec675c833706862ec2977c183030a3c9a758c68506513a4e7588e92a5cb0d4c1678587147d4b6e1408353259b1a1419652bf8bce164295cc41f0bcd4ab625e84eca48b53241065153814611d226ac64109a91d4e51e8752a2a30e7438c86c58e8e1b12844c70f2111383670687d8a1cf1c6c10496548197031c06550898bce1a1273bc6cb29dd39b60e78e6c8c0b181473b4e4f803e393a82ac01501a9411675684069e0b1afc0f088aa9dff29244554edf83023e3276dc6850e310ba689a911505d241c2733c01107ed30068998e6721792fde39b894295c7352caf9468383ba1a0a102cb81040a284a50cca1918011b16362859092ef2b8c343859092e714d453c494192ee250419b89729433286427b8bf69c5b0fac2e04ba79c5a020219dcba706762ffa768c48127953b2e10e894489ab192426a4ebd830a060c79c4eb1a08a060c7834e99a056408c21f90269d2741147874e8d8d2a40a2740d63121cd23467ea8fe108763f62342c6890d0a16420a1c8d10285175e02585d68c1f0a4416086130c1e39de6fa95ec9cdb54b406a8179129939ae2f087189ccf0b948ea4e558d421a8c38c4e4f804a05e271fd14d0d2a452271dc71906d624043464e3985220b041d0828d116e3832719d42b0c4a0e226c8c8cf039a071c6c84e2b86b20e22706c359041912be2578bd686770cec5094dcf830a373a704ce090d3a1a649314b5196a20cdc4f14bd597aa483a704d2110d2a4832701c5c111cd380627484069bff028447a828681a3027c0684deb9eb206048444dcf83063cb26dad6511efd2f565ea92609b5f1cdc3764d9d840207e40eb48cb830259fc46587fb001a1d8c7184d97809611649af4d9182f208326c5d21105fa42ba64bd5850d2a325c3f94d8588ea128a6c0c5991da135f622c92fa9aef0bd48a14d71929a03526b6c73d27320af46b3c5bd04c9358e09c802a9a9f046c086820c9a6f34dc7fc85951fed34de2cd85a120cd30768948cb3183a44b2698c22503360752696c8e70dd5349e26284ec9a430b24142802a93d327a456f4d1d98ce147a684c0af0055300e361851a978300dc3bf876d25e523c65e08c0311e12eee5f683371775) (ReplayFast.packedGroup 6 0x44d417d9070a7171c1c9c5573d8d0a164448c825d07ce1702b9dd60d2249433e17882eb05e6433ab9cd21917e644bab9bc327064a590e3839642ae6b07742685733880e11fc1fe5731a4761a5491b561d84ba0caa4edcd710686276a53bca77068626aa9add35b09d531deb0e8c76ae5f0fac275572d84ce0cb20aec6ff02b925564c889550a5e2622b95cf091e0e0bf479040d39b3a034ab94ca8f151613dc4d74d859b0a129ab93d4c903a95c96254857cae4706043bd572187fe374a8f1c01307fe478c251536d868e4c1ca654d8587fe36129b5c1cd038e224229fc8430a7d4b2e00c92ca8e074db4381936aae3f2b7c5c784f913d55c762d9874eae370c6c1ab8718ae33430417e924aae2f0e741665111a1aa0b948f24e6780764c843fd876f0f4202fc6998b672221377600994bf1bb9235646a8e66ae2b1334b1e84c2ae2743040c08f90ae23015497696bb2843157ca108758a71f008c9c756518396594263bcc4d0a5a31dab1ed63d09ad04c615c8bf302611dee3bd8080ae1f06d40dc90caae17111cb2b4bbf8b0256645df5709806a00fc791411babe6046cb255705a7f64c1caac5555aaaa39f2b7eca15259a0d1a37cc473080d0d560ff835506590d8618c831b06c21be41064c05a27e1a548a1420badfa301489f90ff226e3d1473e9555041530166b4936d1809574e23f95d2ad271ea40ee84cea3c703c423a46518ca21332430c60110c103c607891e2ac5f5a4c0b081da980b09045f98797248e45fcb178f9097df301498d4a1197de13dc50856fd9fd62fcc81756fb8e121702b7ac4a129aa1272684c3f126f52ef65de8d82916f0bdc17c90d8815f02bc45b43e987d211cc2358d089cc31a5473056d9a26e4764173924aada3524c5d5864f29750d8610683612b555b3645d832cad8306cc831536d8e064db2b5bd1432cae492aab2c7112ac94c369868dc89e831c1c7a056b5833a1472b56d5e309453d06387871712ed28061f384a29263280449842e39eaa0b8c7a056ab87365c3a105c70304155aa628a8410ad4b5a94b5596a8ad4b0bdcb525111812e4442b55c2e52cae4762b54d0732cae4302b52c2df2cae42828afc4d303ba163a500ca0122be0b7c8ff538b8e1e1c5c38d8976a6ef4ddc1684af3a27a41cc0da8fea86e72cbc57d837315e517862f093549ae32d345aa834113bd0d7e0e58d7085ab4e2c7d5844b1e2505662f1835f02b20b52291c6c30a454bc60ec92b107ea4bc2b51c96b017229aab4fc85911555a66008820d07f203c40154ad9814a2b62a3bc94d28ed379e6f38b0681c7038c4a05695856253cc06b5693a57a2e760ec92b125e12dae5b589fb14120ccc5ce4e6d81ae035400f8e6cad23269c19b8a5aad17115446d46d98db2490436d92388d9b0d7c3664ac3a64e2b0c08456058cfa5812b3ec4491f4d454e04e9152ace30be490f566990b2116a1b2c20706c9599e0fc8bcf03a958aeb159665acca111c2249238accb40ac2229026acab297c05c8960ab2352ecac881e0ac734eb4ac880aaa9c717048a84eeba3d2538c5614a5594aa58e42228eeaaca3057c0e280110055295690e9239087248ba528c03500823d0a522ca4514a213d452a564d869a1042b25d4bf2be55926333866d0b21591eb049414ac8b11148975639a43210fc90a5631929a034ab15d21d2432112c80f56279f1e0bf47955625ac4a0bcc16e8f40ac4b3df416c8f54ac47472c89382e7243d37566ea8240ac334814b2b9124ac2723a44e646cd8bc61b32af3d6b32bcd583e09e82d0ac1b2fcc902560b8c2a128ab02c70f0cf6294ab00c5d507b157f614182aaabe3185437a80f72c9957a60e880d6abcf51d41fa8d9f0b760caa3d1c8690f46307aaf1c6152bc541561fd801f20a9578e07b82aaa0ab0ac41fa83fb08f64152768ced1080d577eb258c0a99b7115406a4c7b823e365a08dc10d02361c82637c7f70d2a336a330cc7b09f231ba32dc6610ac6196a3bdc77b02ad3a36746902cabab074457155d3a796101a38ec10d0e39573e05095cb8542584aae2c4c9260d5706297899e92871cf44a155bf961e2c3458a85272cdd56e67c486d71f1956c60a083689b17362c89255ab827a0b4aad4c2d103ba3adaa7cccb703ba04e4268514d85ca4762835c0eb29f12de61f884108f6b2de43da8b8a8b9f136c2e747938b3616cc3c94e03947a380a80cd06b20323fe2633cc67015530d62d292a886b70d6c1c54a79986a30bc27c8a288fbb1f745be8a7906fe2e5263fc31906aa0832540ca8105f20b7c8f34a81a29a0b8c88c458f8b1e31fa3eec7dd17d20e0454047dd86f61f7250bd1dd227d283e50784f5142d143e0c7850eab4b1aac262970cab3f08ec5cf55838e361c343525579839e072410650898e2e42229eac57527a955be169960712b1346621b9656827b04f468c55659c5a239aab1d06d036e4412aafc6070b81554691f82e723a51f5e39f87d6aa9f1a043525523833a5a6aa8dd4cf1be93a0685d913105ca474a468c8d11d02110c22490d0a87f166ca1f8240aa231774216550dac52191c9bbc141027a4ddc1675505946230f427c8c4ea9f337241c654bd8e66497a735c951297917762ee8e6aa9df0fac00e54dd8e96235a3d5c7ab11ad536e1a19604a91352249df4a1b9436302aa6cc13b03f9534e09c95a8a99f)) (q (ReplayFast.packedGroup 6 0x47c09282ad0226099c3a9848d068e1a3c95580fb28ba57b44698acb173608ecb0a864b26ed2b2e1588ab7159e2b2c56e89c119865a74a074753868e1a3c95580fb15a22e6c11d961526ee1604325c5790c961d4cb8b4ceda64a38325cdcced262233942d8805500fe2e6c6ad48838812220abb3c48d27415d5627d936ea8fb130c727947cae2f5a6c1c855eb95222a2c27c89aea3fb57ac5804593a2ba4a9c94e8fc10b2647f2b01c5330a592a0e5588a8294070ac45014375ac060dd4ba056e1ab560cb2366c9010d9a1c62a8ed51d16095a2657c934f1639380e37593c11c05500627d8b4491a350042e543bb87764acc17d88d08d3f1bf434f54098b424fdca414a8394c22c4455f940915ed1bbe54193d10d821bba7bbca6116222bdc7bb8b08ac7b1ceca6a561f8b6e0feab07cded29d60ff27fec581299253aa6fdcdfb25663b0416f8ffc9bf73b046fd9445a88a5c5a8f8c5a123e1581e04b96bcab874a6c82f844b253d3a962ea8ea4a677493492d933b22795596379914c86bb2c445308af7157e4f445589408815302a41ae95812b555016323814095db04f457642a985521c62171c2e305be0be47be514da792501253eca6106f62bda53dd14d226d25ce4b98a7b14f925ce5ca89731721536622296569d073a0c1fa4e7383ba1332576d60f2c0e32da2becc3117ba15f461b4a17a3ba39cc50b437595da0dd452f4e3d921236ba28cce3d2d09145e28b85191caa1332a69cdf509994da69fd82ab2bc6587a959d2b326d150b6a16904320ce1114831542da85a49dc22392a2a85b112c2249272a613080c100813d2c514a6691b90bb036a40a28fdd3fb04dd19662cb865880e70c5c03951f1973645842ce91629737166c2cb859522c929f653e85331735232601788c8a2af4a648ab82e723e114b659c852d16391b1e07593a9051a1b1c28d5045a2b64a9417391fa9d975cd42c74c35848a597461a46598d2a196275ccfc71e6e0bf47a84bbf87220e24360969c94275344baa497d960e2c342958b1490ff2ca457f9689167d205e1cb8eca8e270e5c509821912f912ee40b86f2834f069c39c84d704ce0abc24086270b5612ec2c68013099a1bcc37581cd0e2a1aecab28712897712540d3873904ce004c25d881787121b0437544bb8b563ae4a039565166d069e26b84bb2586069c314862707165c6ca6944bb834e135c1368267080e1204314862707220e2c0e381cd073a133400884bb068e3ab42c444bb880e37b45df83fd0d124d120d3c013099a069c98d8c4903ba0c6c31486270e8e570c2d584ba834f58f4266848b0902125426b88172dd21cf42c495832bda517443f954f0c92411413682af09864ffc0d393091a0a5044a168a93206e2a0240bd63d099a122c24a84d7068e0e7c314862704ce19246f684c32e02205c6528a8115ea40dcb7083b6a08b53640729044ab875664bb3931a8e271c4cae184c2aecf4d1418d9700977f101c5df85bb07f95aae5918a6315f215f458d4a13872e3b2c50955db873e5444217842d063a03ba768c2192d552efe20395991da22efcaed5765a1ea11247ef5763a12611247e648e59f5623947d150e3888a10ec87157179f563e8c2218f12897b009425e94568d07374c34156d98b320efaa69d4d3196d2a0654096d8adf75bec1c4499fa7fa274a3ddc7bb0a62267a765c2211d9532deb8b8cb686bf035c024835eaec3071c0b1575f959e2b6c5698b8515c15d7606f80e712cd5cbe04e80f892b71a244ad54e1a6365382b7dce7706364d1249dc93b135931662d98c5893ff27fc5064c578a86151c2a48c569cf7147c3194bfba41644bc16f91d084cb16f41324bf98ae6133a572c69d25892ace38396fa955f2fe42958be2933f1eec2928bfa8e3f4c1caed46338e3e18cc54d8ab30a562aba081c10303d22b92289c5131cf524d649a899f2eba262a49ad72f12695d7629589a494f714c429b8a7a8d871c642e086c2a3b7476c92c924d071e460abadcb7d269e2e4253bca7715bd5cbe2988525134159c605784ecac73432489e82e523b557f603e9232a96b0bacb384f059aee36a49574cab886e32aa5ddc4371e0907be21f81ee96ab2d545dd46a784061a9a6eed4b51aed31deaa68ddc8e3f1c7c63b55918bee5642a0dc5f72c714b6e382941a8d0f1a1cb974d098c22342277fc73f146d03be07795fc9ac708ec6b1492780260ac4493490b80260ac44854e3b873a38ea71cc4371dfd380671c828a99570724655423984724b6a0bac1751c011a9e0fa86a6aeb30e7c4ba46e186fa1b82a0dc71128354d5e9ab94caaeaf0bcc902575596862ce42978a6aa6f3572c0ac44bb89764de25a4cb4913b12e866bb8bab255d2d561a18ba096a32d445aa40af83fe081c0575753a15e06e40db8fd0a6774cec7cc575195c2296429a8ada96932d2427d8b42ae9f099caf182b28957005c255574dab961c62ba5c16102be00aaba4cdc52be556c616895b1059d065e0eb8197033a130a857d0af241606d480e574794d60dec57f452d8a5a29aa459c597116505660ac8718ad5b0acc13396ac8ddf1cec377414185a20b3c0a093acae8b01d474a574384aa0acaba0d603159d5cfe15382b2a19f2b7c4e084fb15b5362e12a947493b7276c56f4d779b16433cb9f8d7720e55cfe17782ed2105362e6c58eb19d62) (q (ReplayFast.packedGroup 6 0x299446f8a630bfe224c4ba48df891229822c5c5ff0b1505ae0b58a609127038410c89f082d7237c5368893134e05ac23f8a650bfa122424b8a63129e08640708a5f13e30d0cac58931a7c61fac3ba881b2866041a46fc9a7092a05aa449c8e114de18145368a6f134e05ac24b894f04321c5c2bd832f0bfa1224b428a6314e217c49f18a5e90ab11fc532416b94d626d44f88a6f0c1e08745368a6f14c2224c4a784f714ce24c4531871714ae05ac9f0968529a2108425c935a82d71cc42fe88e311be2124427885526ba1dcc43e862302d6545a4f8c9b514de238430249b589f629aa4bac497129d24c62fe87171c6a5a145384893856229b410e85fd09f629bc53095ed0cd229c42468e3514c505ae2ca821d0a860e6c06f88a1270e47a408480530b66175401780950b96218c96787450132528c0b5878c90ff523424b8b368fb30b3416780252b011f06a50974c84fb175413e45d980761764a1d4785a2e24e0a3bdc77b17c6086c517477b84465122328cbe3145e0cf45c845e395d253f455c4593866e0cf45b6458f8e12416a2c2c16103aa012c2674557888a379228bc4b91d3e157438795b4893b1c6418d89b4882f00ccab543bb80ce526a154c0310ef5092660a80e716bd082e36b865b0f824bda0b8d3a908b504761e6804e821f0c7415440cd823a1bcc197810f091a082c248811d019a092411282ad07764eaca0894fb033a4af4133847d017605845ce83d7277e5a8439181708493043c08e83bb0de6453423e848d092210dc19782b1022604944ba804d1eee59bc58a86d72d6d047608e93c113ca082a08ec20b021e0eec08e80cd055a0d141978113119e1234248847d082e116c42c93bf2d420924382938c882f0e2c246849108fa0db426380eb277e19fcb5084eb0e460f5c0b8d66f02e22c542938b0c82e32ca457f8ac72c8e0e92066c10f019a0eea08dc1d10235043e0b886f30776082c1a2810f023e08941568171082e53cc19780fb03b21f649d5819d2da21c0ca08975f256a24c4540897d206e399c2419362882f05c408f810f04160eec263804d29e602ec11292bd1c8e099c5ce83ff277d05c61058753021e082c1dd94f328ba0e2c0b881c7023e0ab41a282670226233c20b88ab10b24e34328836a882f044c646945d2bda13340ee8e1310b2105c290840709ca51f220bc2b1093a286c684969727e505c608783bb023e0ab41058345065e5174b4e84c71b9253cc1b6822502be2b2c0b8848307fe5c345498517082e4d3c50c8a03142217c4b1690651f824a1c95392a3043a232228bc2b126de21fa20bc5310a4a2cf21fdc07f276238820b8c04d0b0a03a4263836d05620f542bc8bab271a216467684d91562105c1fd8170882f2ac46058c0f18124bcc2ab8ee887f74064220915682e3164c822410f8776082c1a2810f023a046c0b88e3d28ba45341fd95ed09060394255832f099a07740898125082e5c0425c878f0f0a145c45544178c6610bc63343fb8176039407d84c7009a0ffc6438d1d0c66163a0b8c68f056203ec24e845d28ba5a1c8a68171156240ec930924924ca3e742cb803b078a224c3f887f30016014c02a92e70e96461c92893a5176a159c959841724ad05c605d80e501f6131c02683d502c6321c68e857502e218cc1fd858f92624cea08ecbbf0415043e1588487092e1cfcb7a40cd80920334087811d12e9130e2c789f104362e02105c20b06bb123424893a085170a2c14385e3279d082e1a3835d0986047c1dd826702260494611820a98cf24c4633420b868e356c37990cf17061c0c1a3830701f64e84241820b28222294ac883191bf5356e18386f3229a082a611c4c717374c1c59b4a918bc60a2a1aec347060e130c08f82ad092e0eec1338a910de608a4568835d27562bd41054a91892e121c1148267022602ec263804d07aa5d6498392bd0aea4bc2261cb9b0776130c0898125038e08345488346973704941a381130776130c0e3820d02ee2e6a576c44720312a460bb8b3689870eec08981250e420d1c15682670956058c1c883890036013463f85ab1bda2a44715828b10b215fc2c3885b09861332548c3890d824f04afb4a838e320c746b347d9a57a4eac3ec435d85620d724f3d719226d252e7a8818120fd1bbe5488bd9184623b4616464b80de05e22c7c21d0446279a1ddc58f0c960eec19786ef068a252c24683ff28ba36bc8af975e92973b2c56846ef92964e822c7c64b0de60ab408f864b0922125c0ed86ef0b1d192e1dd864b12970ffc26b464b8c96047c9d088d50e6e5a849df48d59a620e423a9d3c113c9192e243849707760494156811304ce192c1a3873f2dce51744a5464b8ea637b41fa8d9f1ffa23522c7c2b115050eee09282ad0226192c1dd834515da0cbc2c7848d28ba36bc765975e8b1f2b442c78683277d2bb61588497090e1cfc576858f15a10eee3258125023e044c1a380231ab60eea054c3190151319e959975a815302a410643bb868e433c2c78319041a5884246848317060eecb908b36877702ec0278c670775356e24b83471ba65232325c125055a044c133864b068a008c6ad9417091a120c5c18e0d06320c6c10683550712567c1e68caa9c1b37b459b4d5b824a044c24387531bda2e6e24b948c8ea70ac418c87530e7632323a9c319027a55bc16592448c97) (ReplayFast.packedGroup 6 0x112421d8fe3191a43a26b5cfe31ab643a26b3d6f31021356e02196de83d7420c03fd09503d6356c7f18bf321b211641cc90e921f20ec42e98fe317e6436402585b300a600ccabb8797259e094c3cf87610b36079c6b5807f14ae03ec0b38ed126be026484d4d5ba12a07ac01995770f2e4b9c2cd90f917020eb486c4b81873243a420cc4430ba6025c45f9409083214bc87941eb8b66014c01995770f2e1ff403a90e1170207ac27c83e099f711148794ced85b217d2296c3f12e19036e0b5852d2c06036a66dc20103f20752661c177068d32360518cda984714d4ae040f58026092c0fc8207013a03d4ba59476977b08d46fe46ed897a1c3c38b85e727150e4e3f883930fe5092e961870d0e36308c3528715073a32343768bbd15be092c7308e68977b0e7457a8bbc93f727ec2574c238162308a64ec1172a1132366e1820303a249ba633c067011930e664e8ef49847132c09846d98db2484490586d7241d2ed69718e7c973b564ca1e4b819e7629ac8704acb83362b2a083c21f07461fac3ba810701c22e045ce8c330a56316a5cec8b10a4e30c25c0cc3718be14946314b6d88864c8c04b8d6e96cf09fc1594ae9853a09ba565d50d06d5247e09b9760920319fc48f970c86c324041b04ab980721eaa540cd7715bd29a6a6b88d68347068c9d640ef8b22243407746758e0e0c6c65b43398e660e5419c86752a1e411a0a9cf4109d501de006807702a5217e012801704fe31a21b2c36521120caa038c07127f50c0626d83008da3019c200808c8beb448c2fa91e70082480c2d0941f150118fe22e84a08beb448c90185a115021e6c439863f23da0e648f985d310be186436885f490bf18fc8f6839923e62a043cb8ab92036047c22c804b26be46c490183ff25ce128422e88cd0da310fc8ff463f95021e5c3fe863f16ce42b231fca6922e62a0402f879f0ec218fc7188f7c8c7f29a48b98a810f2e4b3c8f783af1572406c90085b308b2047c89192030b421e6c43992e7045e38a4712840523fe2b2c8f985d3087e4bdc99188570da21c9c30c861b0cee217c250863f08ba5732565c4592dc92ae689192030b422a043cd88730f3e1db43cb92e7259e1ff4534917300720f4c5748ab91efa1014aa591f3073247b4aba829116ce42b48ff81b51a522b2a5b3ca6922e6131c32f91f895d3480c1e991230b422a043cd88730f2e4b9c22991f323fe025c97b88bf0a5e5af2565c85923612ae68918a810f2e4b9c56580390f3e1db43cd887324061684aa591f307322ae2565d12307fe2ae68f68a6f24012a0690091230b36389c5b38e4b2aee3b3ca9d91e71efa00b480d90ad080a2994a8c4a7189b60154976942100fd29a6534826723ae09543558b6894df392c3cb87fd03d629ac27c95368a97166c2a58e4a94db166c2a5953a94d7166c02a841694d309a47be826723ae48048918e4b0f321d2c534861925a6448c9008e4b0f3e1d840c2808294d34804891859b2d7d1c7638e974894cf074438e93d894cb039403080150d4e072c44847afa9060f643cc85671c990de604a87af0ed221cc67180c306f20c42531c45501ad2986219922a94bf13242774a5d99f6411a4f1c46b080d276e4ed8d71067e0cf44f14a5b91ce4afa52cd0b5239e0b9489549e7abb212f49a948b7916e279a52bc053082d28462d08dd493e354b416949b5ae4e076a4d3d3690de925d612c82aa8c9b193487190d3087e43424a7c5470a8a30e212bc257056524260118346920b0acc151826e91c7243415948e1ace64c8246fd72d068d032e05d80cb257922fe01c95491d9d224e2ff889290ab462487f82e722d11ad6aa191fa8d23394434e869922c50dee1bd816a8d0f048c0664679abe20aca2c5c5370a662d0a1b0c36126ed15ee0ee80eb2939069e15881a684eb2294b70419f98fa1d04250416b934e09d40b58a6b033e13dc5338a5f28e64534a68942484eb09d4537816b14d629840cf88e114be5a44457857b14be067c538816b14d6298c8a689048af713dca688a67097210841e4868729a50e861eb84ea84eb05ac4da419f82d629ac27d84f714de09d4533416b94be1ad42c58a67033e13e4537821b02d6295c5308669091229645388a632a2a1fa443e869112e9067e0cf8a60861f1cfca6a419f892a05ac52b8a6d11be29bc39f954f28ba122452d8a6314be330c2f8969d14e105ae2c58a6709f229bc0b5945d2d3a162c5338a6f033e296445f834514b629841578a5f14da0e9c3f387cf2c222974a4282b50fca222c538914d07225c0453484891d66298a0b5ca6114de0abc45f8a5f14da0e9c3f187330b16299c0cf834514b619e41ca83a10a8e05ac72a86b110ba17fc42a419f94de1cfc2c58a670af61aac3eb93990cf619f452d8a5f04360e844708a5928e237d43348a71033e544c1408a5c833f296452d816b2b62067c1878a5c917f297c35ac32f06865a443eb8a6e8b1727c45368a6111be29bc0b5873f0cfe1ad41d08719121229c424b894f08fe299410c8a5f2bca5a442c5848914c51ad64f88a6d11be29bc5308497129e11fc53285ff01c2152410c867f11c6295c1cd8a5f0e6615ec19783450d6a52bc92f95a727c6296c3f5807700f216542ea8167103607cc5538099117d280eaf38dd293e3125453048df94c2237c4bac49514d9237e52f8a6108fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xae40588e492cad04c609882b9007602d42d98ae50162342a2d3c131016a0ae403a8247073e169c61c80fb1d661a3c6d5c34704dd30e615c8e9b0b4e2f1c05a85b3006a186472e85c9089221b43d08e4b1b55169e6d285a701f602c45e3861919ce3bd461c83d88b4f02d42d384471dc933be5a5824b19dd31b6636899a9d67014c01a859911a316cc4684e1180625c8a699ce112a691cce399940c817f34cc05f8091052d2fbe3418bee9d3f128c1e484a49cd734748668fe1037243c20d6c031030206b2734c1b51f8139860298e310d2a3982733c0530d2a5aec730d3b1183d394697481549c9b11ac9aa4e3d88864c8a714cc7d034e128a68ecd1d036e06cc8324d1da07606d492e4d1183b605aa664ccc9036e06d481c4cc9ad82496a105c59d0415290e22d84772b75085610a955a8ea7076c79a816a87f701541fd454d875e153237bcb2f2d022b2234fd3a10cfe4efa0e9c30305fe051c0e946938dee1a7a2f9cc0f0ea6303225fc8e70de10916039844b02360e6494240739fee344c08d8437073217cc7ef804d099641a412282e705e60be480b9029207208ec09c86830e2a131c34985870af2572452184bf0af634740ff820100e5290e09c823b08de10cc00f8163039a364418c8a428d2704e438a8bab299236a428f846f02c6073463f42458732413c34984cb20d21684263906320be1b5c3189663110e223c40f87a1096a0014122469389b6131c82f45f3807a046c1cc904f0b42332483482fd112e1e5c3ce879b0ffa21e443990630dae4b0432d856f0ad218bc31686990d2617cc8148399209e344468a92eb0bfe3a241368f1c999310dc2d484c520c6570cae4812f09b63c740c088f30a4a14cc259957d02a9046e08d843f087649cc2219063199238947df811b087e10dc21d9273199238a42219063023e00cc26592a50b42131c94d82410c621e7443c92752bd2496a664c11b087e43bc2219063087649cc21b8e3d254a16a4a8384c52b920ffc94d8fbf19924a1271ec11b087e43bc71e818103063efc13692369c7b046c21f90ef023610fc714844320c610dc2d082fd023e00f4122879f0efe5b740ab4e2baa660034a7a4e29823610fc8ad4e279d6e4c1c1684cc9806204bc26d818119921d646fc411b8236415c22592908237046c93584452521209e31384a6823710dc41390e522aa131c947929109964a5c08d8fb51c4b04642028bbd94ca526a08dcec30066046c92a93352a425bda413d155086e209c94881a9007a389494b85a92a0e1314ae483ff251e3ed493f812f03022ef2712c03d0dae0bf444b87970f3e1e743fe877f10f2056c0ab92c10cb600340c0856909f23ed41f081190da249fa5dec8f309b60554292957d0965209e08f94f687731e7443c879f007a0bf431888270771068e15894c481df02ec0d14027804e03ba0e1c3b3177903d62d081c281db03b407a4a6584962992548c59f25a9269e07b89a686bf092c1af44bd803212f2353c2010d4d228e54888a28b1b1cec2c646758e2e19d23c2c3bd0f09205e0fa93088e271c4c2a988168e2b1c5496d4e23ab26388a38ec24b0e3937f665896fc9bf702ecb174381870239aa6eac0492ca1370e7f49657203d25161088213042a25126cfcae9056535c6ba990af204e06cc85c4d6f8cd61aaa6aac5a117cb060452b47278e4e1ccc3958c508e4f2f943938be899af4e64aee85e6993b43e403f90d92106335c64e90f900fe436487b8d551e76045c021826d04d242fc84a85b31ade2b926aad0f7210635546b5c7fb0f42392a6aad0f700fe229c86c4c9d80fe436402090828833047c64641eb897e33d203fc1eb1e7601fc7f1841908b232725c0c1190da3011c368441983d635ac79d407f83d63cec84190f70b3601fc20290f929061e5c3fe92e708322e0487490e108a6048c250845d1c3e367a20cd08321f2520c3cb92e721ee166c20c41c38886025ca4181c30ba6110c45f852f28111e0e6aa881083d743e487b878303d642fa3c1d0f70f063f8c8418595005e392c3cb92e71702438467dc69d030a4eca3c1d0f72106012c03f811f191a365c874909b1c961e5c9708783113107ae13381ea80ff43e46b890d9210601fc66bc3ad1fc501fe6b88cd721ee3cec841807f04ce42fc86c82af21f233ec84d88592a7243a421d8de51aee0b641a985f499f735c466b8f3b2106436487c86190baa33ec1394d719b863f8c6b8909b21f21864157885921d2110c2e983d92105370e6b8909b0562365a6b8d0f721f2175466b8f3b0c3235c47f1908304e6152c2218dc321c135c684182b10096323487490f90baa335c79d861904e610fc8794cd79ad6375484190f719ae019484a806721c216c4028859b0c3243e46b88fe300720f640f385d50ba60a446fe4d7199ae019c8708d71056211646824cd79ad6335c8708d7121f2011c1588dd52106186415786270c5237ec7f183d90baa174c6fed09b10b243a26fdc45901aa035c8a993dd18f9335e1588cd71fc635acb1f4cd79ad6420c30c8dd51bf643641cc90e919ae43e26fdd08321ee18649b08d9e9bab43e46ea8fe3089643ca6eac437056254226b8d08321b243dc2cd86191ae22e926e1c39921d136be0c284169b3f09a484a4d6b9ad6101486c4d7190d61fe4a954d6ba1f2048c8419657075a10dc21d8d6a9adf) (ReplayFast.packedGroup 6 0x11fc5e94da3a81e2b726c8c8a51959360e8938449226535b68239609154d307610f9402950759840404a5980220fda331c4a90a210c962d093f704810a2612e825b11ce2a0a131d44f0b8212fa087c48f0dd60f3c24880132b261cec192855d08f207d40fb81f904c61b9c087866311c62f1a087c26307121b9c08793970bf5043e1a38389021e08e4159426380261bc42c786bd0d821aec47385fb051a0a240128669068e256413194ea8bf7004c159890d19a90c96244845906490c9e15282b2864b0c9c19285fb0dd60f3c24895930e76157423c81f503ee1b9c0099471098a199c1c4826f0b7a5acc159974309da243471d45fb8dd60f3c24880132b261cec023808d25961574032845303ea49bc1b29628864b1bac19395930e76124421b86cf1ada011c368855d0bf6122422981f70996023426292cb28e201942768551064a2da45688c0114b2174c60e94091ffe4094810838f201d35b62488d9e864f1bac1e784910026564c39d8d6d289e1bc42c786bd0d82239c9a48a3f051a005c26592a104b20c9c5b48d7f9ae205aa6b6cd6d0e7612441598d790e220aac0fc855c9af31cec3784d6d879e1244009873b0566096425f4d5d9db632da61ac24318691d5630982b285d30ba43aa8c9d1aab0b942fa475585ce1d526a2c5a11a8921be437887725c21e846f091b71ec6392c8864d4f9e7239a478f46eb8e761bac36086f32b260e22193d469064e00944ac46138c2625d26a2c59d226934ce916913101ea48f205ac0b52b65348e05a936a94cf02d45334ad9816a2b6213ac0b504e9054e05a81528f8302d43e040cb816a032a24ec0b50939344e05a961e815302d40544361816a0d8263fc0b518fd043e05a810e950702d454146cd816a1b32685c0b52a3533be05a971a99cf02d473646c3816a1b0a668c0b526f1056605a8158999702d46ea4cc5816a5a62656c0b52b55327e05a94f8827b02d409e4c93816a533a647c0b52af1177605a85dc991302d4a88413f816a04fa088c0b5022125de05a897689ab02d426a4c39816a36425e3c0b51ca92ed605a8d6c972702d46a743f9816a0fe2008c0b5002116de05a85b68f1f02d43c74959816a25624a6c0b51299192605a86488c8302d43204949816a2522477c0b511dd233e05a88ce913702d444d48ad816a22b2448c0b511211e5605a879491d702d44754721816a1c8238cc0b50e31083605a820c971b0e3405f4b55a94a12e4b3b4b4b816a0ac400993330f2a5922572d5392cd129f616c82f1215129c61798c9c82e328fc0b84931843e17fc0708931208d0dc60b583712a391b1638786c48d0f02d43434a3b93d60cc44fe45938b261e9250fd3dd0945281e33f94a48ecb1cdc33480b50cfe1a1c354445796fa2e4c5c694bd12f107b6aac9307279502fe86590730eca430405f90cd03da3cb486484571fa6520c07a8797143e43143fe84530732281c86186190c7e3a3a22bd0c920e607b47968033219a16843b290c108b255dc3cb879b143e1ff443992fb2a0e15dc64e86d725ee43141cc84571b46430a50fc7990e961e7c3b087970ffa41cc0f68f2d006643342d0876521820ffc4a890c2940f07b479690730eca43041cc854b218517ce0258c8c83db07b483987652182433422c84531fa6431407a90c883db1d9486084052b9215dc2d48c9d140e1a5464e8765218202fc86690c90de61b5c2f98c2d089610fc7e990c503da4d4484f94f3056e0652503c765218202fc36849ff8d2a32723b2cbf320e502fe05f90cd023e3f4c22590c8817f047c7e980bf218243341d69072817f03ec0918f2d017e0ffc86590c300aa57bc83940bf823e3f4c0918f2d005e03ec86689ff0eca272c57c907304364fc4a4187e3055a1e7c9ae8ac10eda180405f4765823e3f4c0918f2d005e03ec8668453218a43242e995270eca1dbc9738877118a416486384c5193927fe1588b10934700cc5384951aa6e37e427c8e20819b02d40664939867a2bda430cfd31fd60bc480e477794fa2b4238dc04d190d1c3623e893885af0bac16b82ed20dd1a5e0d4833d029e07043bb460b873621821cfc6272cd90e762d98bb48573046c8b04209816a012c22c96308407182cb0541fb89361e7443c82f10d2e04c636b865a816b268c4a882b9026202d41238209073a1c340fd8203073e1c6c2ae90e7299613bc13784c5098e1b444f481172d360e246ee49a3aa4a25464a881310572132c104870d03f61c6c262955d0aba13bca65866905720e740fd82030716504472c81d711b125461cf9583068d251626d8a1e92772d544ff8a3a8b4f136c69942b98572169c38d839f2d0a0d1a15cc2b9073a0e2a2d3c131080a3a8215cc131080a0ffc1ce81fb0406169cac184cb1346075c15c8d791b06348c17097408b4f1c6c09883ff041213c443f8b37092a2f1a15cc0b505723bd46628d551ab90ae650380b50b6655dca1f87970f3e1ff43b082b909f24cfc6568a991a890ae650380b50b6650fc34a859b14ae323c66889a31a02327a125c94512a224ea098c13105722d2c1258d128573169c0988cc51b4a0ae40588ae51aba4b0c1368e1b1c8a0b646738de495cb0ae405881311b4a339ca358efb1346386c1728de4826304c41368ae50b4e0ae464983ad19952b9609885a71696092c1368c88826304c467781311afe)) (q (ReplayFast.packedGroup 6 0xe6467e8ce11a2915c62b5882f0b4601fc67088430ae235646b28d47133a0e646a6457180fe20fc41a87a1105a4b9c2b59571108e0e646ca8dad0ae23682423c07f107e20d43d0957119c2363a421c07f105e338434a85a3108e210c6a348478ad601fc1cc8847198232d44ce8ccc908f2e042b548438ad6116403f85450a8632bc7518eaf02321b5c4ce8d8f1d2e0bf463b865b0352347c446482f8b4615ac22c807f1dee357c773899d1d8a0e6475486db2dca331a36dc5470a86060442381908b47047c2b584591c4a01fc2d186db105e3bdc6d396db10521e849c095d51cc520be2d1807f2db62084417883f8a8e150c41f46db80fe18c46638ccd0d2a5b6c40f8887164a33022d1c56b0b461ff426386da832315242a381908db715ac712807f0a8e32ec76e8ed92a6e3a741cc8ebb133a3b4a2d1c56b1c4a01fc3cb85a319763b746cd938127b2395a2d1c4c70ad515c621f96ce8ad7261c470807f133200d443a85710ad6210c36d8ec90872168a36dc049191915ae4cc8987006a21d4470857100923bb42b58c8d1d7d168e03f85a326421fdc42085450a86210c29c86db27b239922b8c999130e00d403f857100fe35644218d649333103c67b807f1d1639fc4ce8e750dae23842a28543133214f40d48a62933301fc7458e7f133a39d42078cf7130e238442287a109ae5a2c0e88998930f2384207807f130e33dc7458e7f195226746d28e74933b10fcb614987930e2384009899d1dda33044f78d591b4201042b58ebf01465a2c0e281cb02be226a4f7ceed11c200fc2b58da51d7d267603f899d1b5a0104637499d80fe11144218dd50082369a4c3c40f10ea010466f48e191c2047c2078de291c3103c470898693335b8c6c448438b46210a470c03511c1261e08f8cf691c3047c43ac07f0b46103c68d8d0d1087111447096d69013028c0508de48f0700d401f8c908ae3151c2a19585030256ba2b5c56b10125632207c07f13de1674207803b08924ebc99087f71082375c769840f00fe27bc01d859d08924c843fb88411bae1fec3d087f125c236849ef857105ce396c70b931b18ea0d246718df2881f27bc03f8e5d197a103c2298783028e261a3c1ce5d197a103c2298783098e35323edc7db0cb1103e3c18cbd13de01fc26389991a4a356436b8dd7108a210442187a110ea22342b88c99081e02fc6978c751a69266603f89ef1cba32f43c184c7130e26641cc899c933327bc03f85470dae112c6eb884510821e8443a8897193235d4ab08e450b1a39a24c3cd951d7e35346eb8cd3112d20fe34a84fc8f0739744f7807f0f063aecb6d8823107e375c75f4783997a27bc3c185470a86114c1cc8b31130e2ab461d844b1d46266403f4aad89da13ac0ff948a930f0e644c38aaba9861c1c28b49878b1a114c1cc89ef00fe15242a38987185e112c4cecea313333384773498788a6151c24284871d222aac4c3899d0be22662555c5471556310436b8e6c955702e455685f115553a461138dc90e0a1572598c5450a8e2cc41cc8e9b1d2139b67698e6d1b413a6e276964309d53a462a285431841391625c8c40997b27bc03f8d891c8a32f2736d6db2de620a265ece6d1cf232f473f4e6d9cfe1b5cb6b88451082210c3d08875111a15c464c840f1ca637a463a8e069cbb01fc4f784430a92385440788412dae397473f4e698a8a151c2a196f91875397622185491c2a203c42096d7104a5b6c7698da10a92385440887a1112e131c6ac4e598a92151cacb4d99812e15242a284412d8a36624f7c07f13de396474583991d92025c72c8e8b00fe15242a28e69082a203c41288412db63b742638e5d1ac939a62208eec9cbb36647764e5980fe00ec637cc6f1ded395625c8c129baf112cb6b47839bae01fc3c18e8b07fe27be7578ce11ded1e0e6eb807f0a92151c3c18e3b1d0a10147548cc700aa0f744018801104a203470a8ec508a65b6c76c89ef08963b9a724cecf1b1138ee1ff8e848f0738ec1ff807f1bae1a542a385430f0613f4416881f2db639e44f78e45889639fa71dc07f1bae1a542a485470a86338473784fd105a4b9c40f8e152db63a5c74e845313de112c7514ce18d2a151c2a18ce08827355c20947838a9215142a1848908ee1e0c62d49ef8a8e150c70d847f13de12e461d4e1b8a9215142a396f1185d375e03f803b1bae386c3fb8ef710821124b6b8ee69c3701fc01d8c6e9bef12e462b4ce199c255126f2cde92dde39d26f1c123191537562a385430d2a13f4ad696d898df151c2a18c6e9b675b2c2208e7e9b3315142a184412d912c9e2a485450a862c9c2428b389acf4e2ca614d57a65a5512637cc6f1bad0ee62d283b89a3f210c29e4cd38f4221125cec5450a862e7203fc07f1e0527be2a2854316711e0ea548c5680ff01fc6d944138b3e366203fc4131d22355c03f456b88765b3a03fcdf700fd104e03f80330b42561c77e85490ffa4b9c7478eb507323b34b67843f1de101fe77e8cd300fe347c20989ef1d21104e03f8d1f0072168477e84131d9a0e6475a856b04d2378a2b5c5b10a92151c02f82410ad60f8a209c07f1a3e15246b38e1480ff104c7488e251dfa01fc01e8be31d9a3bc421f87832d9d36960218c8c8827104c7668be380862f4608c8c8c882715242a285d30876104c5e8881097bb15245ee854317c6) (q (ReplayFast.packedGroup 6 0x2d44c58bdd07521fac3ba8c0b07ca53fa28fc5450a86152462d8c5703be06441de84b9099d077e446851f03be01fc2a38543099210f428d851d0e1e07fca5294511875223628f81df00fe15142a1843d28a2310a43ad2d90ae1147e0ef8545087a147c23f84791812151c15b8c068a3f077c21e85490a8e147c15b8923185d147e0ef843d0a921514618807f03be514221ec1910ad610f42238ebe83bf210c03f85450a861324446851703be11ac27584ed0e1e07fc28f8c4308ee30820efc84300fe13244468517260e15242a2854318662ee462d892b01d610845e6887502a6150c2a4884300fe132444685170a8a316c0758bcd1866108449593071772261c1f58df52c92077a4c3c84300fe132444685170a92150c60a45178a92151474d846b056e30c42448c12856f145c38382b6911b15242a3888d124630bc23f8c06924715242a3848908f23042446c5450a8e150c62b8c3b083a3192443c47b0916305243ac07f0a92150c335866d03bf2e5c63081df18c5210e0c8856b0892111c776483f80fe15242a285470a861324075930718ca315423f8c188a7b01fc70587a90a9215142a38543099203ac9838c6508f23152209c56b032200ec20943799b4236646ca42b78e0a2d520c8c1910a7a0adc43a83e508ee210c2b58379107e39fc6a484ed1d16112c7344875908615ac1bc8191056e20fc6a0854903ca07c437d854310ea26540ed836d14722fac5e487eb0eea060408448758ad60de40c882b7107e15142a188430a92548c62d48438ad60de40c882b7107e15242a2847f09121254ac98e8b0a72317461885f118bd20fe6a08549107e11fc244849710ea210c54a487582d6152405c8966907f15242a1883f10862a9241fc54308ee20fc54d8843836a39fa41fc4830a865a8a29ec2b70ad6151c2a1853d107e2aa462b8477090630ec05c8996907f15242a38489092e11fc5518c2f0172264a29ec2b703220de473f853d03b615242a3848908fe089c6178cab03a914e60ce8916856f0de40c88d410ad60adc73f81b5107e14e454342b7832215ac2a485431cfe0adc4218c1508d639d4220845b1815210e0c88e7f06f215ac2a48545044e07540ce8c1308f211ac60484411ce914e62258e8a856f064473788430ad506461bc807f0a9215142a385430b5214e40c882b710ea221c6108c151836248cb81819d19ea24640ea83f12955221e6a4807f07fe349c29ecc5708ee14f243ac5391a9215242a28547044e07540ce887507fe11fc9ee950118a921d603f85450a8e30642628b7327b90ade29c8d4900fe15142a3845307320adc11381d526c6067423f8d2718310ade1cc85391a9215142a3854310ea308415b8c1a90eb0e642298d4900fe349c29ec1db06da15ac38085470a8630ec62b844b0902120c635899728622fc20c8c3790a7206a42b58d591b4200dc43a81910a7a3afc2218eec8a7b01fc2d495c919820e6436d8ea2832321d403f85a92b92330429e8ebf07323a8c0c888070f42392c7734875886e114c75f853dad964bf4a9f45398ad614e429e483f8a92150c41f848908ee2a9229cc453086e01fc2d485450a8e150c43a8d591a9a1314b658d53101e20944188841096213f429c862b111921d6229843700fe13141e4883f036a3b4c75f96ff2d8d14f603f85a90ad6572443a83ff110e131429e8c91195e32ecb69882e8a7b14f436d88e1adaa3a7229ec07f0b5215142a385431a8e357c6ac8d5303223814401862b1062210427e853d111b1a3c367866e910f15ac43a807f0b5257242b583ff00fe15242a285470a8613144438c911ab2354c6a3888d1a7234d409395b70d0603ac632847f18a921d603f85a92b9215142a383d5098a006400d8875110e32446ac8d53111a34d432395b705a203ac9838c18911b15242a2813314fe34e44118d47101a0e646a684412d95221e0da8cc12daa3b4a43ac07f0b5215242a285470a862a245478a8b151a2aac1f88399180520fe2a48543151211e4547437986f201fc2b584cb0a92150c73f8e8b08962c3c5848479160d0de603f856b107e132c2018e3b19520de47258d8886f301fc2658d8900fe132c3cb92e71b6639d423585490a860de42448b2886f301fc265879725ce36cc73a95471bd2025471d84031952166c3cf876d25c21e6c0178e7f1d16112c2ea827d064a0de469483490d9e547c729483f80fe20fc423c4cb1cdd20fe41f88439d163a14aa288070f421654724483f899601fa417d5450322331a2b5c07f0ad6336441784cb19ed20be41f8cfd105e341c1de856b19b201fc2a485450a8e337ca9587f125ce207c53f84b1096633ac2b7800f1c165a4c20d80eb260e340c2358c54907f20fc3fe87f1100620942b58cd900fe15142a384c91a0e12c42598563000a0f1241fd5451a2920be2b58cd90b47132403f45718c7a04cc998456b9a3615ac67b803f0ae210dc2a38543078e1fdc41884ff0302060c645826d19e115c62b58cf703e21bec68685a30fe2207cb638d071a3615c422286dd1cd2386c243847f17ba502c4c045a38ad633dc01f8d0d1972346a2b5c07f0a9213146868d072d8e208c406856b1a06573468d456b80fe16a422983992b9215aa2b8c5450a8600fc2cf84452ce915ae64586db19f9103e6ab8ec680ff103c2b88d1b0ad601fc686899d1a06) (ReplayFast.packedGroup 6 0x324b498085199602fc4e4818115a25a947a241b3981e26046058bd316ae1ca47714191a8220edc6078c091816149c97940b5899e0ac4388873d268a12e428a80b501ae4f74a0883b7143502d624793be810b19a438886a10e7a0ac400980b5032235f40f281b3040e36740428dc503be10420d9cd7d099e2fbc15881b3091e099c388873d0562004c36194e3162a2c3c5868aef15a2149c1bb963883cb1a846498d0b10a617020efc71104ce1b0a0d9c4cf0e22035ca96909f033e0214b548474832319a432187110e7a1a84197868f0562004c058848b0902125406b952d04da178420395fb1b2e1314b5a81071b62538c4ac4107a66e50449a58935020e1eec5578a18816b132c05a826d080d02d638e873d27ba1324b8693be813f0ac40508d05263a3584137407f80fe027c01f80b50a8e150c0c084ff10621fdc1e2859f032236b205ac191016a32520c8c191016a331c04f807f03020eea0c8c09f0322060405a807f007e155464a87fb0f421664a9d4191813e01fc01f85470a8656bc2aa40b5816a04640c881b3195e027c03f8d8f0776060c1368e368367064404f807f03020eec6c7407f813e064405a807f036639bc2d484592b9232bc26288e0836706cc05a81df1952046608c841a83bf06cc74281b31b12392c04f81810a8e150c3cf883309fd06ce05a81df00fd027e0c880b500fe06cc04f8d411a8e077e2d480c787fe35f204fc1b3016a02c403f854503ca077c051809f014212ac06385a30192147426588091cea37a440887b3164e2c6c5ce8969167a2cec35c889883bf01fc0ef84cb016a012403f84c9190e2b8c73c8e0710ea0f720efc1df016a074405d8cca83bf0644423807e836701fc0d984c903be07c46b2847f091206cc6ac84451c3507c60ef8d650322351cb7681b31bee06446a385470a8611ac23b83e51a9a10ec61d41df83e215142a385431836077c61041f18322351c0d984a90a92151c1f18c1108d611e46a681f1180d0f8e0d985490a8a39540c88d47036612a42a2846b08f235340ef8c0903e310e41f141df897206ce0c880b50366351c21e841b0366357c0d98c910f06354c0ef81f1030a34ea20dc40306f3019cb1f41f180fe15142a388a70fe24b3c40f84b30ae2049c69a9629060e0c5c1bc41b383e206cc05a804900fe15242a285471db254ac35387f125ce207c25984b10ae2003c093856f1c3a3a1caf9841b1c164c3429e96a71d8901be0378021009207140e58cc4881f048c63343bb8a8e150cad7952a83bf151c2a181df09fd07c61dd8c95006a07c44128dad0fee32e46d041df8a8a151c4168831103e1fdc2588563078906ce0d981df0777064405a81191b1e100c1dd41df836602d40248a65032202d42a3854302320234201952b0fee20c413684fd0d3a38da0d9c07f036632ec64a952b0fe2207c2b881df194106ce2cc8035078a1fc440f81b303e301fc2a285471b3612cc2b881271af6382c41f96288367166401a8d6b078906460c881f1036620bc3fe87f1081e32ec4538ed8881f168c0d981f10f0620bc3fe87f1078a16646af86db198d06ce0c8807f0366103c76c84c91abd103e0f895450ffa1fc40c8840f2a56366a207c1f12a8a1ff43f881b300fe1324a958d24836707c42078da703e2103ca9587f10ffa39640d941f183e201fc0c88e79083a07c47429545016a2004406880907ba4c7221ec11f0169107665484c90db635021f1cd5900fe132476943dd816a10dc22a8e8b2d9e39d20f8c1f100fe16a46be80b483e3101403f8191099613146a986db197506460c881f110421ffc1ee81f110421ffc05a807f0b521164ae4882e87bb551474241f1832215242a285472d8e15c425984b1001a049c2b4862b07c6201c4018757106202d403f85470a8613f40f88d411a6a16a422c8d5f2b921a746488d3b2c5236c418383799cfa34aa0f8c07f0996381c0efc7a9107e382a0c8c5490a8a151c0ef84b3096200140c841df8a92151c41088250ffe1fdc1ed83dd0abe30a20d9c2691bb5064600685631d4e0f7205ac1f10ad606440ef81b31ab2111c21e80b50a9215146048479182507c60ef81b31abe15ac0c881df03663564223843d06f202d42a48547083a351c15b846b182106ce05a81f1056e02d40d98479087a15242a38c1083e302d40d98479087a15242a28c12836715ac0c881f1089202d428b8485090e06ca28bc1df03220ef470d84ce836715ac0c8843d03e2112405a8379094211ac28b856b032207c422480b517ba077c2a3894f187a14e40d98a968a2f151415b8c08887b0de405a85490a8e11fc24488431c36145c61741f18ad6064401d85450a86210c7768ef703e25c1c2aa441d832216642b5803b1aae4c821bcc56b087a1074b6592e70fe2077c0c88d4306f2349220ec43d03be06442b585450a863afc6a681b50a7621043fb8d431b2902d62a28543167210742b580b50562147c20e85490a86221a20ec41d0a86210c58e441d883a15242a1847d165110760c883bd0df61c04252841d08b51c062a4854308ee2ca237dc0b50ad6147e2a18413ad462c720d9c56b0e0206d40d98ea308264f920f8c1df0ad635940da8eec816b147c05a847703220ef42a2854308b6107461040b58a3e077c0c883bd0a8a07940f886fb0a8e150c0ed8d4906da210c6218c3b033a)))) (q (q (ReplayFast.packedGroup 6 0x135424a81b30562004c2ba857f0cfa0fac2b79439099e065ca96838b268a10420cbc573032e07d415788f528220edc5494379add606ce245847b2d66168c24582b106f2122c23d8459086e1cf415880130b7619a415e82af0c4e2f1c46e866b2d2606cc1c881cf03920fe406780c907e629622ddc48b08f64c622d1d58f17fa09ba2b8c5dd0adf115472645638e1e19fc689455f9a920e422a4c4e5099d0fce2dd83f3097a00aa2a1c06108e912fe0c18ede893b00ccb2f43f98562004c1c586c51c250cd601e833486cb255c61189a10a52269219ac8970f3e1dfc3cb881f05fa0cd4982852f2615045699c80432c7e511c08a889085a3018464742a785e229c20b9c4452171050605094a681df009c00b801f004a2b6407795b6827b02a4a8640e9823e009c33480e9027a56dc3608d792ece0d1c18c8027170622aca0d848308d60eea074c0270c8e05cc39b86a101d20b440a0802519a105ce1a384c5260e58f459b40e981d219a426293070a8503a618b85a9004e08ec2c783ff04c5009e323823b0dce1ba4a6483f90cd20a9c0b98027068e0c645c9817b079a132cb4d8389059203a40928c7e82f7101c2db817a804f05cc33686e90c8e08ec01396932c7612746774173854e0d94b498173097e0fda0b9c1730cda191c11d849c897f0c84137417386ca5a4c1fc8647299205cc344817a82e70d941fc96930c8e532425f82a707ee05cc9ce44bf82ee4ef40bd4365898a0d9498380270cd221fa1b2c647097e009a153c3f90246009cb49963b05920d4c33682a7054a1ba4373864706ca0b041fb8321011231a21b2c123047609b415982690112022c02c836511fe51d46ae842b0821151e86990d708963f520bdc123080e04940898483002205ec10643f98dce4dc432383f905a2008498194c90dd21b9cb498027068e151c15682648a8f044413743f987f252322a1d4d529950fe632386e90dce374c2db868b07ee08eca64866d121e2d2c48c83f9024a0aca25fc2d1027b0494089813c893b243c2a144258882112c7db433f9f12488c91988f321710cae91a92251f1a23cc85e42cf937626b419f89aa804f009c1528388804f009c1648669068e009c16482cf0dd21b9c0108323080a4b2a191c26f055e0992167c2cf07ee191c01382c906a616a415386e90dce08ec33480190646043c2298ca31d3e1bb44d3870c86470064ae483d507fe4ab434685bd1b550b3e32385a90476238a013c5a90c8e08ec01388e3004e191c16883530b52532437486e704760fdc76d84c50642422497a845308de249415940278c8e0b4401383530b525324152823b11fe0fdc262832321124bd4229846f085e0834242822a804f16a4013831706420c7c2a440278b521ba437386470476009c16785b70d12150c2e042cf8476191c2d485910dce1ba4013801706a60acc47f8a5319de10941ea840504dd009e4ad8026854f0a9c32382a51b8a0b44167835305661ba4373895b047659244878a630bcd0b3e15386e904760b3c1fb87470c0e5922167c2a5054e371411d864705a2035c1a984550add0a9e32382a51b8a0b4a152c647097e0e1c16982a5054e1154a9642a7897e0e1c15293a90c8e0b4c01282cf2636382c77794c90dd21b9c4da81f9207e0fdc24e832105560acc1538a4904de122c96542a7897e0e1c7058647136a07e477782d3004a0a9481f93a9059e0fdc19082ab05661ba4373849d0902158a152c4bf0c8e0e1c16982cf0042009437486e7054a0c6c24e87c1054e0cac33685fa8657191c11d9458854f0a9c2a3973e854b191c25f8387059e0b4c0b78021004a157ca968c8f0ae20fdc19582a52e7e11ec07c4571897e0e1c32382d3004a0b3c0b7855f191e15ac11d856f8cda42222b5c29f050d157e25f8647070e0b4c167816f0abe116c2d4854919460c842b1d2cb04dd157e25f83871c16191c4da81f905a608ec167816f004a4c6cac9866d0a921c5c8448287055e361426745498c8e08ec1fb832b11fe0c9a25fc66d097d151e30480f8897f151c39c84bf0e92382c0ed44bf8a8e1ce43a48db70a8e1ce43a48e0b213e191c11d944f097e19a4ac9931b05a65874a96848b26d9151e3348647289e151c0ed87a91c1613240b09455260e157c0b981db02c251542af92b10b1e513c11d826704da1524a2a959305660a042c883ef2995157e5b38d628a9308ec48485c11a4216422a3c54708b2151c15980cf0192513c11d84550a920a7c14e855f03961ea409c81c51136332c9c7455f8a8e0acc22a8549053a163c323823b0abe0a042c895930ac6129437a83f117f1158e7168bf88abf4c6c26745498566163c323823b28aa382c6ce861314b5151eac986470476151ca2a874905660a7414085911566280425345478c8e27c22a2c0111d59150e47f82b285830a44160890c8a7b596428fca0f09ee13ec5fa407f80fe182a19cc07f0671145e03f8ed08a2b01fc99744fd80fe4baa258c07f178507ce03f81f2887b01fc3c6441d80fe221220dc07f10b90fde37486e70e310f8e062864d05ee0eda1c9c5b307250f76031949a877752dc9d041f1a47644bc17391d083cb13ec49e41df961e05ac29a8b1483670ac400980b10cca19ac47f8bc70366524406b871d08f6133c04283f709724e520d9c66b0562004c33288ff178e5a3c05894f30366) (ReplayFast.packedGroup 6 0x42cca4187970ffa42ec0e08f2b2b123a3c07d863e82e741c41918f2b02e642c485d859b07fe42ec49490b286f342e41bc90b1217a11141ddd65720e10de685c84592176028c85a83792a0e327485e843f0d561a545904379814642d485d8459217210141ff8f2b21660eec1f88c9d0d561a541bc953709b242f421f86d726ae163462943f1a172028c85a83ff2166101479590bb098a42dc3e1837986f242f21ddd0bd21760ffc85985b1080a3cac1d88459009616542e9811f26be425c11983790f8654dc85b84d92b32131484e8c9d0d2a20aa1bcc459087e047c025935f212e42ec2ca83ff216620043fe880d10c6550428390b7098a27fc71040a3814611641b0c04b0d5d0c8e20290b102e742f483881732cad070685e81c108a642d485c80f520e1070685d90712b9216a464e856d080a1654abb87970f3e1e6c973876d10e6552c85a81c10ca61aac34a85970732114c8598c0d080a3cac02a90b90dae388496e88670ffa21cc4328c9908ba17dc84b41c1889642e20b7c353147e028497285870ad60b4ca648cad003205bc5c988fa82030e446f393d101ae40e41918075055e09b4134901d20023fac34e88d70b3621b43d08921017e0d841bc81c10e562d5c080898086f32e2c6168331057a2eca1b0d039203a1a745ec8b7b057a1aac16c87a92021070639581c112a629d4080c0df0201070629b81c11c850c8e06b8de707224f4478890390c320c8c81e8c970d2a40bc2e6886d1fd61e84019819119d202fc38d90108647035c6f3839127a23c4481c861906c240c42d8832307761722191c05510c621ac3fe87610f860c8c81a436181ae379c1c893d11e221864157836106f20eee2ca903a86f30de418393672002099c9fd901d28e61a74377437997620d1c80e43619e22186434782bd0b9a556443590010ec21fe40298e31017e132c453902e864738c405f84c9098e40f464b902e807700ec01a80411e110b4616882a72c4d0b467a18dc11e4509ae59689cd06862bea10cc21f0432271a042c26b010a271c145c3311385021627b833d010909ae57889ec84bf1cd4394872c84b7510c3348737065e4f0435441ed96a227745a741b3963a14d4591419f879634b20cbc5b10b4d064634a803d05fa225c502879d0ad221e4a9e410787ee0d6c5e3409f88a611d2042c333174501be08d8fc480d30ac4042809f00de1cf4009862704ce234c03486690d420e2c335915080d3021403482b12a5a57a415e873d0d4a517433d93c1271a365c26b4063aa9a018c168409f810a0af4034873d0562563c9cc867f1a0a0c8c0218ce6810b0abc03482b1010a34145da826f00d20ac404282bd2b1e19f404f86ab0026356c0c8408584da067c24a8197065e0af4034806f0e7a1a3c15880130162101c025890103664d7c68280d72a5a32345cf8cb7010a51743798521020d02165e385a9010906ce15880130c09067e0cb80692d2a31f20cbc06900de0ac42408609090a454c06a80d70092427c1dd4069832e01a40cf41978c4e0abc0cb866908b201bc39e8bc704ce0d1446e88d30cd65a4c1fc808480d306cc1358068836709b422c806f0916065c31381b311a611541588013032106ce39e82b101420abc7798ae5114658fc3a380210cfe2ef4208419f80d209ba0cbc45908aa189c2d582af0e7a1a94b7496050142228c26686492e29064666b8df480d3189c314845505620abc3558069176901b65688939139101a6009801f004201b412d806904be524465b8df5191e0a2c66b415180d20a8cb9740f98e5e307203bc2b10916035c31480770562122c68284810ade028c9b185710afe0ff42718a4880ef0abc1ff82b10322189c2458d0502a21204037819701f201dc64784e90a920ff42ba819e80ef01bc20183ff091612540a881a917522e0c32680c5076e2fcc17b88e51c22060403b8e2a832f1254037819707d62cda0cfc1a707ee32120cbc19107fe0ac42458d0502a21254240806f07fa0d1c04e8177191e2e0c1f190ce832312041ff840304de4f2c24a848b00de18a415781ed09c615c45c1944314a90546240848b08060ac4024815104de035415880d72796072c4a684e5055e07b20a8c49507fe01bc0d384c9016b2e6c1a3406f856206cc05a804900de52fc0b1406f80de125424082b10e7a06cc05a81510026072c0e285450ae21624ac7860500921cf40e5819109925ad4103832f0cd2194c0e882b126be0d8499b9411076e065a0c8c2b106bd01be39e82b1036602d4037857102a20124352958f0cd2592c0e581d129e6209c63e847326be0d8499b84c92d6a0642037c0130cfa01ba0a8c01307fe35f426585750d4a01be2b1806f2a9902d60d98151016a35f4a8385752dd2415205ac1510c4e06cc39e82b100260de42d183f10d4a5a1405a866b0716035ca969151268a2de40cf43f18d42135a05ad40702a21cf431381b3056234142b18719016a1cf40a882b1036634142b186a50cd615c406b819f27ba54b4a0386270026064420883f122a10de60a893fb0cfe099cac741518e7a12040a893cb04ce28da0cbd75f16362be458e95a1164505460cb873d0c4e0ffc26a84950902100c0d982b1002609bc71486a10cd219ac8a8838b04de0cbc34782b10c3254b4169975f2822271450b80bf1bd65c4c0a88c58832f0de439e862707fe)) (q (ReplayFast.packedGroup 6 0x8460a8840307fe12240cfc2b708fe0a0c06e40b38166314461b8d0f1321054674d9503092e374caeb92ad091212540a482b708fe131426484e70aba53943828283029a57ec03a835102d6352484f804326be4e3206ec14908fe067c3a0822729e64f7471184970e0e1c1425e81e9098a191420383d709ca08440a887d10e4e099c13a8ded01ba36744da836d01622be460e898f278630743f5898d130a206c5274151a62a51d44da81511b2108463e88347080e09bcaac82a315d222949a3938d2c3107a698b8e9a833f12540a487270fba05ac32982b708fe067c24b94e50cfe07dc27884ef07ae12a477f832f03562a742be81e90fd61ccc5f48be107022df20f4c5ff02d61e2440d8469154e07a44aa949f12f1067e0a487dd02d6194c15b87d10356067c1c880be8357282c51a85ed1459067e39384d9029e0d3c5be80b317290526a1481f7277a08540a484950cd206ac142847f0912125c108819f2b2605ac1a88075080d0d463e88457029e282c5198947123628a2142c2150356133ca1481f7277a052424b80130cda239c6bc80272c9207d439d959309c61c642ef926e833f08540d5942903ee4ef40a48497002619b44738d79004e19a424482b708fe067c141cb69068e58ac9b28a54835750a40fb93bd042a05241ff81aa842b1224a1481f7277a125c00984952b260adc23f84ab085e0854141866d099259244738e9b09de100c38b85e70cd20d1c6cf4283a85207dc9de849700261cec69683cb0b550856a1481f7277a125c009873b260e5c8426485ab1a590846a1481f7277a125c00981490cd219b44738d79004e05340cfd3150d165cb20a6cb69068e05ca0a4c49700261cec0cf84d681670d0c10a87e511161fac3f087890e5e084426c837f0166063c29785110ce64e449fc88ed0dca12a43298655028e05240a684090162134c25a882910461dbc4068e15050603eca93428388ba1f8c3ea87eb002612841ff83cb079a13b40a9967119f205941388285050622f41a88b5281670dfc1a182150fd221f43f5881b0eea1cbc10882b709b23114604847f186217fc24b93e30c4626242e188e9264e4f9c55380b32a6a4b7cb5e434f83522f9c6298a9f1c861fac3f287890fc2222c623834f0a5e4e4428886730d660524318930f19e511ce69881da88bf0bf415381c0883b00f4780808086af017c2568e30821b046c95140d38e320d5c4ac409d821a027406943f385ee0be464e4379807a0bdc76b4335815a1b1cab042c5846251e2121c0cd04dd04466a4804700ce2e7c08886d084030bcc67641af8b6e101a0d5c4c51d35052e3b6877f036a112c728412b8402599a031c0df02124f1ca7e405b858a4c7a02bc05700b63fa402d8405008e1164a8386ab0d222a0409180632a3104a626d84b480b7101402d812908b2541c268412980b605cc02b8405205634dc8139025066a07042d495c9086e114c81181290f2e54ea094c50707e5016e0b9803d00ae13140e085a505fa016c095879d10f204a481386d71d1a196a094c4c5007a169417e805b02561164355812882570bf401e8c3482530bf42d28123008e1e6c4398129246e40a436b935f236e3b54646811a82531e643a5879d10f21a54a9e865b0ad21b3c2e394c71641016e262902b247a090c3cc874b29ae38845c0922480af05cc02d84c50382052c17e85a50162048c13481ab112e1e5c3cf879d0f324b3c3bf88790e9604ac1bc81b5035e4a6472091792e6216cca9e87b90cb6171c094862f0c5a1b4c30d8515083a015c3e9831304a50de65e0844b246e5cc43688e21244506ae0c8923c829744cc0d5805b098a070489786d708a644ac04b805b098a07040b980370d221aac229912b0762101413490fd046244c4023951900a2289496e8c2d0e8a043c0a589e88357016c1bc8405098a0704058912f19661b5c0b586ab0d22314cac995de80b7048c0b9805b086e57242d481c103560de6899844b225d06ae0d58379246906ae21b95c90aee101422584732465016e0b98037016209a422f84d10b525724229849f196633fc0da81ab035e4a6411785a1076604bc7209179245616cca9d85d3012e1e5c1ec874510ae187430d805700b618e431a8514893f16a4ae48453008e101401b812304d254643688051093e0ec42e98097099a44b489790fd025e2314118874c899b168445f449fa25648a48bb92210b4254ec26d949488e718c4097859d006e0bf444b92bb0f2e1e7c3cd81b525ce207c3b688732672447caa5850514c1117e0b9923508be0de40e0445f82e648d4097826922f648f401b85a92b9248e422981b5245e141c22f8779107a218c0aa853b226613ec46b43f3a5ce2dfcae684d909b61174aca902087e344cc89584431fd10eee34a8e2086f348e419a913286471a5408d94d68383070436c86f31aee2b820e0c1c11f1e05cc91d9135007a49046a28047024609a48be953b0f2e1e7c967876d064648c41cc8c8d244e40b49d39575036a0a44694885923750c8e9208d45226a10140918115205a06d422088be801b54cc3cf800d093d07060b98181139205cc1ff923f244e0604535913482e742e41bc8fd102e642c422383ba82e70de47e89071217242f407a90b5073242cc0e0845302e5070630c90bb0382152c7954173a17a41c41bc8fd1217205cc07a90b50732) (q (ReplayFast.packedGroup 6 0xcfc1b681b51d260a0a0b2c16505621aac95084cb08e605ac3ee8391076e368c735416584760ffc202816525421aac26593990d1e004c11681f100020c549c287350e563132116c23b0d56132c1ff840502ca4a8413780010d1e1c9c18a825504ea08b41b28651067a2f7a116c7270ef628c45178a35128e282c4f0837d045a0ea218ac77b04de091c078938507561f9c3e7827506ca28ac18a89fc86cb05cc03581811b7a0d9c7c5427593d62e4427b8b8e84771aac2d484cb098a541c6ec83d5002e006c11d86ab0cd2194c9cc83650e0e09d40789307143509d60b98a1b1c8e2d545cc863302d61f7413a8f8886cb1ab433f8a1a84771aac265950729e61f5c0b580f128e235c20f5c6751c25065e0509616827700940508c68826f05cc17b920e8253010c6408a6506e104462cc8c6c81e31e942c98a3a80ff26ec19e8a8480770b747f34009867a2c12003c1eb0821001633e955e80070004003802d0996001c01d80031ff600cc790400380760024019807f1fe618c496b803308ba00140cb8fef08d63fc47fc8ff5087e000a03fc001000e0442004c0070002117401d8f1d000a044478c807f1e2a00246df80f080ff11742358f171e3e3c6c21f807e8223131c016403b80021174003802d000a00bc01c8f551ea200ec1ff8f490012200c41280f1098e3d32078c631025100ee003800108ba00b401780391eaa3d3c7a986d70896131ca2e8f4d26e200ec7a58453181d01fe7908f171e363c6401dc631000700140018507096e4b6420a402d807635a47a3802f1fd9001e003847f0246000401694f32901001e091826d000201fc09b813b2596101423b939902be4a8473d800680ff048c1368001005a01fc00980f102c6348c046802b08061aacaee8d6f08ea132433284292e1a5cf461c407f805a048c00980f104da00040b1826927321aacaee84cb099219ac33280071b9201fc2018477011611d41a784291b9501fe35595dd2d0e004c046806705da0d3c6fa841f12f9001e00390410072451a003c0410f2100063c284572556101400084ad0f0a115c9558075000a000c016868f27321aac23785a9098a19a41ea849f086e100401b8ff51a6e12d4229851b1fe2141cb5e8811101e202c3ab88250e9634f42e284b31fce15a431a863909b2136c11d8469024609a408880672b2a344c7f284790e46001c2e38365223601fa200c001096a00043c28457255612b4355907d1f9600b42d483d5098a127c002845320f2174c28388c5101e2094259812309b6319c2344001800212b401e80390f0a115c9558003005a1a3c3558fdf0b5213142cd83d51fb610dc7ee84531fc23f6428396bd10161d2c710840f1fad0006256803d00721e1422b92ab00021a3c2008fd70d563f7c2d8859b0b96218c3fe83e109b613147ed44bdabda18343088df4897712ec1c8409f8026129404f84a6896b3fe401b9080895b09b4955449fa0f600dc7f9446fa0fe00dc7fb44699fde00dc83b4457a2e23fb401b907483e318144a141ab835607c21c0c6810ebd0c2e58f82b112c9054e067804e80cb09b409181530d56132c02b80bf030610140238381011a019426286d10fae4b2cb1491db0b5235f40ed830b05de06d44d543818702054c35584c5273216a4ae484530a36132c2028d7d03b6015c05f8669094a563c5fe868104d2060c26292cb137a58a48ed4153880a115c05d804702a6131c033801f19f252320a9c04702a61004207415382a6011c20283d50b520d420a9c45903b60d442d484c50792054c05f95eb215e332434e80bf03060f245124457824654ba0a9c0bb09d6054ca278a148703101422b8dd90b520e042638dd90b52048c13686d107ba1aac276948c88af114c22b82ed08fa54ba22bc6150c12048c15943ed8b421eba1dbc0bf15e60bc4857438184da0d421b8c0bb276e02840e281cb1ac600ac6ff829f0e410d9e2d8943e86a338243558a80869f5774469430ba07240747f5859b0616132c26280bf10c240d40c18db8861740e480e869d207a1aac61f42ef817e590417882db222d0bb60338542813f03c404f41a183424c02151d555114d0a1605c816a8497009442f82d283d336a442f8d6283570cbc10091c882cb5694203415185de0bb464e40dd80ee101a062c4cb02e502ce0e381cd041902aea72815107fe122420180ab018a02cc264864d01b9036608d90f481674c1c1a3847f02921254244849701b24c1c2ae87230e0e13bc5b48165018a02ac0a883ff0ca60adc26c8a5503d2092c0b581ab069e02cc5f0830b17d107a6244815107fe031424a849701b24c1c0f4855d0e0e13bc5b48a5503fe100c0098585050a367c0574285abaa5862062c48902920adc23f8a15085902ae0a88489056e11fc0a380c5015611bc10684e503d10316142815108060ffc0cf80d9175205242a984d9076e0314151818117e62392151c4ff106a20c43c087630fee0f1447283911c6206a46c3428589120544201814701b90a0e5058a31128e23a45144275830206aa10ac0412e11067e01f803d2831036606c836d02924c1c264819f03ae08460cd9410833f05248a640d982a2100c24b801307fe0fb4244814904224f7438280d903325d2c0cf40d986da07640eb80491996028406c941084230db40a4821109921ea42ae87070e0a13bc0ff836706e1) (ReplayFast.packedGroup 6 0x6c00e866907fe05e41a3401d80361b9c374801507fe048c156826f2ca616f41c492a1079a1314075801d02f3374c43f401d824a047c00a83ff09062524aa9887f06b259c200dc01b0722006c265801507fe048c00e914d17aa0864274401d89960054262822900360ffc0918267229a02fc00e897302f20d5e0a7816a82f353044e9401da4b249347cc83572305006e08f84cb08e50056248849709fe541c26285a9099619a41ea80150032006c239822918fa12f43518bc70d6219a435086530246126c0ff81792e1a14b400e826708d6148c3648633093e504492d8f99227a11e48c14179868a05e224dc229136e0cbc723914d0452126c50d84af032a12a4b9444ff8d0e1242254c229056217c43e68c26892f124409180cd092e131498382292995125e1a3849182460ab4137822909225c1426286ab2741124611493bf2b4a4e82243c9db2d0209aa187c0972d050b4e08f962a84530c3c169811f092e121c248812304de5acc4e4942f045203ec254942909fd12a691e8f8d244a40ac899859b005e533427c83fa85a7125c16984a88a2b32242ee84311c9e22b2254c22929ca5232169c30f092e048c066832f023e08a42438491068e374c98392f902ee1a2c2548645098a03a40a28cb105a635cc08994a511562294b5542c7823655ca094c133058d045e08b812887530be4b3c42cd8272292c1a981cd075202a416643df8b660f7a288c4c702e514360b989cb030201ac74984bf05a2520c3cf8bc1036a3e22283c6290e8513fe1588ab089d3068c4e544e7a2ba110c7fa44e5ad2e1394a3d44e39ffe45ec22491748683448489942cf85e20b6485541598542056203fca77059e0d0403f43b5825a0ed226acd831fd1134e0ed89cb0ea605ac0c28d70899b076c6bf40d5809603520cfc19f20e912de79782e51ee112d6a278794893f0fdc1c6449b895e227c0ca4465804a19d2210c0490e39102e2d992c487d70e4411381d483cb07944b743a186ea1b048a643718cd2517499940a5814a02b423a435f83be59ba0eac91503a90bb65878b151392542c5864141822e0502130c9c7127a37444e6400d8b420604006965c803f005400f82610ebd0ba60298b77049907f6965949b1a4607f216ec5b30b624672046c08d05da129216ad16525520b5493d80410e0609b49208a210b6609a48d442d584da490409186d129ae4a2c954828d1c42218c43687fd0f42126c64e82692352197c489428d8b4259aa10ccdcf1b6901ce0399066841b4f54b9941d183a227541468b0083a30b540e8896d092e2c420e8c2dd041a06a410c81d1162211fc5808b2b01c23074397851916890b765888219163e08345a385370352275424b896d03a22b748a6869716010b5616a8b3e841b05ac4ea82e9168a083459a94f305b90ba61068b3509f2275210cc20d166a275410c82dd89ee2cfa16ac20d166a13dc4ea421989122c42106c9d504322cfca008b110cfe083451b86a505aa09b4afd42d58cfe08343528add0ca628dc1979685168e086459f890b07d600745808b852b422c7c2108b3a841b19fcb428b4704322cfc10687051b9a2c0459d8527115e0a3619e8adc84330834580821b29e62d141a1955b0fd61f8440d8b112b262d1c15b8b3b0d664f74383847f092e1224595896d163e102c070852b0a1a119425483a0841b05ac1068b47160247f410c8aeb066e1f3459f828d1c861f9444587eb0fc21e2429786730a224e4432984a9136108661068b4702d62c0472187eb0fc205dc16a8b45140e086216ac20d168e05ac58084fb06862cfc15b93072e4a2cea146c2b71675086698386631675083656e820d167e05ac580833d115e14a459d8219280108360a48b1083a30a1458f41cb85d20a3417982dc834b13140d241c58a822c820d3c43f0ded065e721883927f103b6450946f052d0346025819701a20daa05ac2d5093d0126133826d0091028659b89e72741012608f81d1017607140e58049014253cc2ae87410e120acc00b820c8143047c0e880bb038a072c05a82b30142578c25a96ac816b189c05a804900d2047c646847b090203b423a835f299613949b640b580d20d1c08f81d1017602d426384c9034e38a41b89620816b01a405a420d868e22ec10644b5896a0dc60648cca8143012464680a106e20a7cae5801108ea12d625184a508b2101a106cbcf041912b65668346893f3c6cb3e8fc0893b491c8bf8f9108f316cc338446f88d6116a234c5d92c45115e42c9056883f1b5c8c1441586da52ec57a440f888613320a8c2310a99032e0fb80ca827705447584017802e04ea200c78508ad0ede1139496875302942b54367804e32c21b2c04109390cfe8f184a6862b51c45df430bacf6576a081c0b90205032e10380ca85eb32dc19080d285bb0b7417a906e851b32742fa82db05d100ee44e820100763fea141d06700e650b213ac2a1051a1af438c423b8a624dca116c72924d9086633f91e082cb06040b940f181e205945c141f191e640820b2c485055e186407889cb16422c5c1858af91582086407083432ab6180c3f587e30eea4d7414c824704de01d499340f18476101407886ab0cca012c034811f26be004c35585a92bba17cc159890512ea335c2c840f1847605943eb849708fe125420286ab09960ffc262855329e605ac07881731ae2))))) (q (q (q (ReplayFast.packedGroup 6 0x13ec4dc401585620574004800f0452293463c84f918d6047c00a962a810702f40bd822913a62d0427c8b330452274c241815d029a0024007811f055a0054041417b82ba032c457853302d603a60ae80e9017a120c0a68009001e048c1129363023e0764b158bbb0dd205ec1a3415d84b600220a6c48d001208a49df87652741032e1148aff0196271a092c3152d0d032e27d8b03001213dc3b28afc815f13ec581400981960cbc0048125029a272c4e08331015e270a0a6c0cb024a0cbc00495a3067a02bc569412580122be4246806c81f72b6c19e89d2819708a406580fb091a0d7a07dc0cb229a08a4004816b03665a22065c12501f600241148b8316462c74b448a930a4e032c58d4125824a047c0ea848d04520534a7d819d2b7d0536246822911ee071c0b093bf28da56fa07dc125023e0db49d59410817708448a640098452002426182b103a22b6c5708e350c020ab455b4009886e08a415881d101f6002405d8653022605344e389d3133e4f4a0a6c437067a2bfca13821d0dbe1bfc71a4113960a0cf44ec4009856207440d185f1001102ee07d944301761aaa07dc14d0177047c007812301f602ec05a40fb823e003ca1640bb81f6048c007811f02ba2ea4455868f005a0fec05d805311a102ee21b815d0226047c1148123019a0ab41338345034a06b405d86a10d46177409282b1001e0784241840729de14520f0cc7d156211ac8cd41ad84520ac41b6838b1c2639dc0f0848315620bb20d2c00f2d3d068613f87c0822704940898123068a543406640cb8cfe529425c80cb01d60e2a0aec32f086e08a415881d103425d7c5a4815d16822e14581415d82ba2bfc27d89c682bb1b841be815c834310dc1148242832b00d41e2414d801e0b4a09ed64f0c3d03a600791f4815f08a4246847d2bce505a041caff158e2ca458e83a71106567200dd15d1fea11248a340158d0e0d1c07482671bd9003e00a801b08b2048c00780bb019a132c09e851911a9003e0418015024611640078f1b015e04f4246801b065e08a428c814d030206547ee414d944e26bc50487cd1445003e0578083027a1a3c00a83cf001e1164229814d098a19a40d2862518060684a08838d0b5a40cc81c9011206a0ec42e98595046a18f428041a5802a123411488d8815f006c09180af0036048c066801508b208940d2813c8107005421b8229010652220d2c66903a9065600d8123015d020e00d8123010602be26580cc810704f400a801b024602bc22c8d490106391a057c13d002a0f44246801b08a608a40a684cb0d42131433480af032a515c0d28a12832b5ca446c81b9036a18945c640af827a05343348665098a006c35186a1002a1234265865307a20cbc007845908a611f41148195015e12bcb9483950e560dfcab687cd0fc61f9444586e30dfa1bfc03d40af81f602ba0cac13d029a19a433284c500361a8c3508015091a132c1e8800f08b2114c23e822901f60654057d3932e1a578471380af0b6e0d6c1d0913d2c72153c929414d8d0e006a09ec35d002902f611493a081071314066401b802a123421b82292912006c9d0407b8962106c5e286b30c4a571a00dc01b002a1164229848d07a223dc0578e47098a1aaa00dc015091a2bdc03d827100360054111873501060ab423e83ab0fc64d744e69441137d020e156801b00f613dc27d8735044609c400a848d07561fac3f1885126ba020c5b08b5b254219fc5b1939929d22d545ae408388fa1234a208b0880f708a400a847d00360ab424682710562288c5eb8b5f184e3054a5983a68037006c5b481230036005423e848d045209bcb5995a513f5006e00a848d08fa280c00a843704525222007c01508fa1234114800f065e006c5b495e72c41006e007832f002a116424686ab0996006c2398015091a003c19786ab0996048c23e801b1d7a4e642298229098a2dac28d95e71ba626f494389452539006e19795dd27322fdc5b5400f801e1a3c00a845908a6123421b82290246006c03d84c526d9006e0078123019a535a007c01508b2114c21b8123003601ec00a84cb08b2048c07d800f1ff23f8469b8f1f030255a2007c01508b2132c09192ab08a610dc07d800f1f8a3d4c6a78f391f6e559c04b8f69017a044c092876d027a1e7c5db8f7a801f005422c848d0996048c955845308fa10dc07d800f21ea42042cd83fb21be392cb59879929ba424a007c0830016003c04b9293036a06b2041c0fb0302020c3ae8769017a06a468e83910cd2289203dc4cb01f63e34917902b247205cc04b802f036a02f43b587670efa1d6c25f8d8700f5006e0918015019a3e3422c902b248211f424680fb247a00bc2cb8e6707f645ecb599224802b048c07d801507fe006c0a680cd29ae07b491e8f8d244a49042cb830107f648d4018851083db005400d814d02460334355848304520ac4156887f2e4224ec478833b03da039c3988e950c4105361ab8229029a090e15884e92eaa07120a6c01507fe0d6400d93c109e207fcb908123019a0ab40928243129215d4275811f2ca60d5c24183cd1906131caa9814d16d214340e083f10322046a1acc87f06af006c10cc6870d5505e65228c730cc100761ab89ca8037006c08f84cb002a0ffc114801d0cd235246938b36803b007400a801b289e0ffc11481232d0e57ec59b401d802a) (ReplayFast.packedGroup 6 0x367a066cf7f03263e640668f9c8327132c5f98f9083130a440bdc0090565059e0028b108203166c7258ecf1e21033607380bf05e200f4b2e87990e9616840fd85571f3e3e442d48d7d07fe039c7c9869d1c41024e92082e723a900a601480930de61ce42c782b1002601a406b9593019a09b413381010b52031c131410181ba4e82066c2b1012600a425a9435055e01a435f93510de602c4057826f04b6091c0668a5512ca2b042898af8819b035cac98013099616a4a83909f11ce4ef459b402981261ce415882af00d20334af480d72a5a00a4057953904de040407885f304b6059c37385a90b7a199c52941678e724f0451e81c101a60c8c0e58ade8203033404982b101ae02bcac98101029f1204002410181ba31f2066c0cd01ab001413680dc819b0abc04982b101ae00a4a9c8267019a1b9c009804b0be616a44978667018e294c1fb937b0d12339a066c73901260ac40098a3d2bd2035c1339593039e033406a80f900ee0f2c70140f9929a4bec63e84d10aea5a5c8a940cd81260ac499980d70d76564ca9695e90d7e004c39c85ab1a5a380c03b8c7d1a12523a049c48b00d2123c9d0407b84da02ba02ec59b0b2a4502002c00516262bdca1782b112c6272427d8b0f090a123c1578b0700ba1d04142405d92c62c4c06680f8800b040400281b3065e0dc4612400582020784157847b06e22bdc0d9832f068a053c15887130736186449388c7115e01a44c18249182a30ac5d78a2327da180c395951506fa059c03c8c1d0fce1fac3f187e51a2e1f3c40d81f326ba222c123817b29fa50540c48093052e10242ed83d708b600141e7807b10b61bf4610930f03260172080c48f06e253cc158810083671aac33481b30562123ca798100829f0dc40ef832f06e256fc034850503520ac43898345065e2bdc1b8847b086e0784157814f1856260c5b28c1517122ebc511853b0e564fb460e951502ce211401787eb117a1dbc04980c2829f4d343f5814f103653f420493ff08b65ad4262945c83c30abc55f41ada76a0e1c15286f283470024253417f8336245a0bdc1670cee106c31d831282db05ec9bf4131a28205b40bf84cb0b5235f4098417fa28644f436b81a302da1bcc89d863101ce301432c8c2d11121aac3a58c1f02fd068e0d184c7017d068e0a384c5034505b61ff913901ce16540328f4502da132c2638c05060244ea0b6d13d01ce01947a280bf006206040b69143098a44ec09784db0f8623cc40388030f0220940aa8529096505b6073859500ca3d1405f803119f644943298e6102da134487f8c49222d068e8a180e700ca3d1405f83511cc205fe13390fe8263076c579816a81cf04c40d680e6826302fc07380b119923442073c0092072039c2f99039001204c490680e708aa05fc05f9247227e068c7cd818108c2099c8c241a3801240e46d280e682ff012446d40e78262483400480e7248e11640bf80bf0092592a0bfc0e7248e019422c926102363e6c0c089ca81cf039c0d1913e81cf039c05f813108424832073d25b237a498408d92551cbe00fc1e387f10fea4b9c43988cd2a82142c28492e10136167c2e98ef90f7e09f444c85ff0daa039c96884fd110221ec40d935d0faa505414c94ed0c6e0542098c17f24c204c4923844524b505fe09892470242087405f4131a4c204c409080bf00ca3e6c0bf8031065e44fc1a882f10b5259746be925b0f3e052c81c4131a4c201947cd83ff249e015409080bf1bde44fa090c32f03c23e6c89f803324c21684120879d10f2496c09092470996498c70482f302610486090913e83c30194923804524b607840f2421d857e44fa10cc181017d0796b2b913e83c301949238447087240e45e89254837b40e40d6c147227e4984a4187970f361ff443981ad03c246f40de806507321a6c7cd924f08ba132c74492630ace416492d41e1a9061e6c43983ad248e132c9318c9924b506f61d69246835b520c3cd88730f3e1db43cb92e70b4200e492a811b01ea025c2e995272a7e385471e85f92d7a084c0c785ff037a1e1c96841a3a4c200246cb92470243536492d40af834607840ec81ad010e02bc347873d146e4e6403482af057a10141328a9309c61354b1a87ab157255ea057c1a303ca02bc09041e583b21204158807503ca0484596821112dd079615781d9090206b4158871300ea556c3f587751586079409041a3a88618a40d68a37057a02141024121835a2d0457f872f056201d40ec81210902068a108c22128c24c9a057c0af138d07b659684fb1399078624581d9835a4e840d681b38f164efa0d6c495091e12140d695c9265616a435581b3098e3a6ca4641b3891e06b4ae485a90d56510c02b41ad892a06b4a1782bd16d506b624a848f090a0ac41579509035a567458341ad8562102457b896316122afc10f81a580c65d14b4041a395fe25ac92f8b2882f70a3c43b415d8b520d9a0a7c91d143a305427d88fd182e05360ce8a0728da07dca1141238172516a03fc0b900fd047e09c82f481d3160412e8baa819b037c0708b5881970bbc16b817305ee0b8488a40bd88be05ca041c5a5051900565a689df029e29ca007c3192a1900260ae8229029a003c5c180090431003e004800f0246047c066962a801300243348015045205345c1401582ba032c1588083002a22bc0748533156a)) (q (ReplayFast.packedGroup 6 0x35c1348057018a06348989135225e43f489582310b6607bc9ed418d8032015c0628e2501ae09a4117818d20523ffc8169023204e16cc0f784c72049063600c8057018a38940d980d723e2520c3cb879925ce1d2c0c8923703f648ac1f68e21081e2dbc0c68e148323520c3cd88730f3a21e407a8d3324621b5c3ed40c5803248f4134917b0b66015c26594d7226638948158039287d00667c68f431f1616841fc8f8100323d8c0628f0f0322132c2d48173018e1314a9d8f831f0e29b43cb83af0b62136c30e92e10ffa19741f0933f07b618e431a800b1b8e377a0c8cf8907f23e040628f0f009611647c585a11f1e56e434a83a9019a5754168841904163e12062cf8b00323d8ca41879f0f361db44398f890baa0fe47c0844b20b210f40628f8e82db112c21e401980320eec78783e7019a06440b643e787f23e04229849283233c3c1fc8f811f12112c1f3416d8b423e3c0c882f91f0a174c221816c87770fe463d8f8080330fe47c0801907763c3c22c8df087770eec249cf8501ea3e221ddc3f91f02114c0c884c5066906461fc8f8107323e0ca4187990e9616841dd8f8e80330fe47c0804d003206420d8c4432c0d06460b981911f1d006600c85511eda0fe47c0804d02e60b940258f0f0b4206c47c4443d836a00dc69443f99f1a0ef47a18f8129b23e221f3c4cb09a50f7e22581b309960e6426281732bfa488a0c6c2131151062e9408441250d043608d8073021a110494a40ed8cfa1ab206fc0df031a062c076439b84ce423a1b8d2ef16e9048e109812286cb009ca02434f8d2a307a1a0c04915c50b5616a8fc8820f1a84083414b806e052a144c25505110cce4988d0e862f02a418b82aa850f089c4524275a9e60392131c34f062507eeb98869d0d324a92071c34101c60cf419981fa846b04c489b421584ea0a1a106d59b080a0b1a0f5c39b01be10f20d6c619243a46cc8939601203d067e1e5823482b7056c64d87792202449c8a49119259e0f7a09fc2f705e2482a07cc58f04c503de10a8365033d034616f90a0800f2eb4068814d2b2606b407c817b04ce12640e4804903ca10d4af88c7b147e0f9c1f28577000d03465d6804903d6135c0f581ad06e209b45d681cf01a206b413681eb080e03e40bd8bad0092073c0f2843501ee0f944f1849327fe04fa0f5c0f902f6099c5d6804b06c237c400b84350e12120a0d6c0f902f612645d681c9009207cc21a80f7092631ec64781ad08d6148427284ce835b2eb407c817b03e610d40d182672be20d4ca7984ad291903e606a8627175a01240e783610e8206b4a8380f8835b12640d687150e1e31ec314802904ce01dcaaf83cb07f106b663d86270c5200a424c81eb0e31034605594f30419002600480d0829b00240d640138026053224bc0090ea90e5e004839681c700240714261801209820fec00903f9028600980a0811b002404640078026001a04fc009013d04ae009812a892300245de411580120452247c0091d3d0a9600482a487bb00241ee432780120c9a131c01304c512360098d66890b00242fd44138012104a144c0130511080e00482028907002450f42098012082223ec013259911ee0048e2888e70024ba144618012526a22fc0091209117600996cc84af002412b4447801219e221cc00919a910d6004974e87f7002438943f180125d721f4c01329c50f56009974a87a300246c2433f80120cfa1e7c013271d0f1e0098dfc8743004c1f44395801237121c3c0092ca90dfe009964886e300246824363801252421afc01319f10d760098eda86b70024a314359802610d21abc01312ed050e004814286a300242eb43418012250219dc0130d090c8e00487c48217004c0854313802637d2177c013179d0bb600996ae85c3004c5cf42d780262aea169c00912fd0b3e00995d8857f004c48c42b380262442158c013121d0ab600988ee8533004ca364297802623aa147c01311cd0a3600988ba84ff0024252422b801208aa015c013005509f6004897084e300244af4265801225aa12ec009127909260048960848700244b7423580261642114c00912b908960048966844700244b1421f801225a210ec009127d07ee004897a83e7002425041e58012128a0f1c00912c9078600489908027002400941dfa29a03320e0c24b04e906ce74c844b13ed044660082cf0681035e26580568083039c0329249230e0104088826d241d03367ce80cd1e223e6407380d71f221d4c2658f9f0d2a131c7cb86311e8a2c94b79888e81af3d1406680e702021e7c3fc8f1103c63e62066c1c1036600140738f450b3600240ef86190c52189c014848b090201dc06b8f930b6203342e4886d0f421f2a066cf45019a3e7c17e82f3017e01247bf40cd9f3a3d1406680e70c82285433793550b523e547c8843b008236020efc1b3038310dc22c8f911e8a350c3fd87a1008255dc07341b38012035c0d480e71e8a166c0d981c104b60a947bf8f6f00920d8c05f41c18366002406b8f991f3a033407381c50d3a3dfc024909f03823e447ce94d91e8907067ce80cd001217cc2d480c7098a3e54276843f163106ce7ce80cd01ce3e7c3798695038903367a281b3017e002406680492d163e547ce81c11f221164b2541c18876595a0d9c0e7019a1a3c7a2803d0f56099c7ac40cd8d5603347a241938012) (q (ReplayFast.packedGroup 6 0xfc46a84063835218640b38495072e122c0a782af000a2b0c3b9884f0fd2390c031873527d201dc5918559036e040a031c2af029e2b0c3b8935d0c32059c2458bad00f612540028b29158e2c742098063277634dc78f840d10e232fa03bc7e903524fa49a6836d06f61a74b438ade80bf09940f1825d125a504c27d836d04fa5a1c121405b8722077a014c0110055001630c80050916059a002c00500b6035402f400580b6001402f8077080a00a202dc0c500fe02bc0d480050902017c30c8b1704da0abc5d480c1005a2b0406c927716da016cb4140d98bb2025418740c580fe001402f826d092a0ffc5c18a930cfe57ecb7440c184da0abc062409983020ed203fc283000a120403f85f7018101fe002807f07fe50b203fc00500fe125422184490896017c06183af285a471420285d51f7e456c06c802f00aa1684a41841701fe03f43cb817d25c21ff404c82671bc207ac8d08295103a119c70f40c3848a499a03fc0c1000a017ca16840507323f14944916104ce469406d90f500fe01f406140db8996020c76787970ffa197c263929e81b3099412e84f72e21031630c90671e3a3fdc13985d50ba6115c80640af815e03140f1800509022c5c0708495163a05ac02f832f15f21cd43e688af183a2c8c0dc80db1c66039a062c005092a120402f832f08122c5c58e80c529fa0abc56040c5903a1fb49a68af8815f017c062826d015d0316002811b041a0b1c83383ff050a4584944805525da268c04180c3898a4a7a057c2af000a12042048495015e0a0c0b583230172104c11482250e6a14cca4c94fc815f001424085f702d612541c390671e3a01cc80690430baa00d48338005090218647fb824915f62bfca568a10812f5a1c8a6407f83024584954808305fa225c715879f0efe055c0d480b92dd6419a02fc61900be059a034c07f05a5017e04b806900be01cc24080c3092a0314034811b0bee110c22580af04de091c15780d909961aac243923681b3110c06b844b00d60dc4a41879725c23784671968106922ca457d80d904b622ba06ccafb0dee0dcc45840d7939a5a044df40c5815e48f47e2928900aa06148b08ee12552132c87a82f10839030e1ff809680bf01a403b805e812f025c05780dc818304341634097a85a01a6057806901e2030404b8ff72cae410a060d2772cae458204bcaf9055e001424a8069090203c430c809722920f645608b1703c60e5c2e981a4812f00b45d48619075a4c847a887f524d221cc889885915224552048d21b00df44c491e83ad205101a600280f101b9017e30c8167015e2eb40d484070146046c15c9289247a3f1402a81851dc24aa426580d905e20aa2014c0b1080e122c00380e7014600a4037848b000e039c203849500d2028c3ad879900520ae402f803305ee08f2014c48b000e2eb41b0819918f600a49a383690e1e1c14388826707960fa2034c09700d2028c1338090812f413c02a8e3104ce18a43138fdf200e132c263905f0b9e0e3c1838c9f202d024604881810062272c08d8a8281232e0c02fc073175a028c02480d880a3115422984371b8500e602b91270032486c3928051012200e480f80c504d245d40608173012e00f414881e700be046490940c1818a045c8d988c30181025e057817a8073024400c8057256e487490a85d300a2449c392921b04d23b3c20783d916de45d43cb82130b664b3c9738e1511524c9c01c941d2ae9024602b801917c602448d98097018606b40bd40c397c658aa01cc3af007209a476791750f2e017c0a892e1259e0b0c129862b273e049c183945e812f48742ea8be3203e02548938291107609ea048c05700322f8c80f80512afe481490c962b03720242028c0570032487489387252436472c04b8be3203e00e4028804502e60b949ef879f0eda030c8d98c4b10b245d414885b303ce002c90c962b2625030e8938be3203e48748e58051008a05cc17293df0f3e1db4085405197c6407c8e5921d224e1c9490d80c30f2e1e7c3cd887301ae03143b692cf17c6407c084817300a246cc085c16d243101465f1901f0072312c42c80ad22ea0a440f3957500a2484c01584031b2504263de8be3203e042414888592366175408583b3148d042e90b84c9243e416490c410980724df48d98c4b275202b48ba834903ce04a4028810b242d035e5f1901f01861e5c967921b018a472c90e912705be0b94b11920502e6132490b83b30c7a19748d98c4b10b245d414881fd2aea100c90940c381ae487204bc057239600648938725242a025c80f80c323660424120803d02e608fc16f8a67240904263cb8019015e4b840c488988187472c8938725022e05040b981a9015e05ec01e812d05ca0a4414e815a812f015c90e92150ba60ec48e591270e4a486c1178e2f00724adc04b80d70f2e1e7c3cd92e70eda21cc70a81b10186549c99185f901c21acc10981090c3a186c4548771083616c431b885681af520c89340c58b6609a48ba40c1a40a487490c86dd224e485452a83b106f24bdc653932902e621dc1a4862b1c161e8478287ca8123015c90e86dd224e00e4392921b1d9e03043cf879d0f361db43ef887301861584048861d29e20e141c182f7296a0b7c1a481731c16472a02bc019080a015c13480c508a60e646dd95c9098e15dc219843103b203ac22340c58032) (ReplayFast.packedGroup 6 0x50a40fa848908fe19b4ac9855307fe131497a8015000e163c14480f8802b13141ff840509960c1c00a8031006e3f6c7eb85cf04ce3f3201bc44b21b643ac2e7839a8063420487a90df14de3ce200ac4c507fe101433680150062414483088f31e3d00c618380311f823ec47de84250b9e322418e8f5e80630604031803100fa29ac94f4031a512062c6808a49191211948f5401587fe10141de8015006e110c2258031016e030c93e92830b2a2924644842d076604bc04780250cea0c742e883d3233218f416240b78302112c2218037060e01f46fc929b251a1d643ad8c89259e1e6418e8e7d1c96440a018c3071f5e3eec7d985cf19120c747ae4015860e1b3c03980151e363c6478a843f0b9e3c5c785846d051100560188015209641341d9843f20922924644869b011e009433a831d2016405480280b6802b00c40c08595060e37e42d888f30eb21d8c82e87fd259e21b421f8e892a6a39f45d290532d02137c185801513520ccc10e410f8dd600742a981410032043c26583ff098a05cc195815b07be07c4812415b803a1224ac98bac821f00742449593175a58aa06ec07b1eca595c79f407b80f62fcc8e1847922cd01ee87d91130546443a00ec01d0dd60384159810f0e76564ca1481f503f2056c03d8d7928961af40b8407b8cda19a4373838905020d5ca46401d8dd619b433386690e76564c06e82bf0aba07d40fb81f901c2056c14e801d068e01ec070829d0dd6199c334873b289e512c0e088de803b038437586670cda037415f873b0aba07d40fc815b053a07dcac98bad0cd20074a27944b228a08545b484ab1afd007639d855d03f21bac333866d057e564c5d686690dce009c1c4973705022da41bf83570b6e11d419a84c9098a05ccb15801d2e3d056e375866d2b26184ca5c828f06ca49bc6bc414f84b2038206bd55b2cb6035a007c207001d01be03a806f007105060a0807517e600e20a0c075007205040b9803f2266167c1e287f10fe61ff43a5826921fa44c42d993a5080644a499f84f909ea44bc22289cb0912274a0a0c07500722fcc03a80390282167c2019129226216c4b2283bf0e9e1fc434887fd099244b432f826921f9050603a8039226654ac3f887fd028209a4264917b246a197c2019224828344cc03a80392a561fcc3a5826922f629a491e40a3ab2612240a04051ab26014422a80db17c6028c4f1405181c20acc0ad80e105220534a2a959304b604ac28c814f021a0aaca5c82690226433c0b4816d01b604b421b8051175205d401394e082eb1b3c0e5811106fe21bc2e885f882db3524ac9825b219e11dc2358b832c562cdc3418d27039505a6ac981a907aa02cc61c9493011e05a4235842913c6575c0cf416981b604b40ba843700a22ea41fb846882b75a1cac986f3289e076c95e8a5f166d05360a693a882af0a44070415188de036206acc5315f2272c0f080d5068611fc61b8d6d07ae101a002c0050325053e0028496828300140e2408d800a023209fc00503a1027e002809e825b00142474129800a0c9a091c0050909046e0028482823300142394117800a117a089c00504ad043600284388217001421a4109800a0f42081c005067d03fe002950481fb00144f940fb800a2902078c0050c2d0386002817a81bf001413f40dd800a07ca06dc00503c9036600281a281af001462740d5800a3142062c0052ac210d4b3d843881830dec58140b9844e521a05bc233013102be16f85f4813714bc69440978f2e159cb5c407f8d161b346f6407b84720e2203cc36d012d01de17180cc80c7453c03e915880bf0a7c709400d803200c4897813f0019010e0218dbb02320b3a002c14f055e18640b3848b092a017c57d8abd04922bfc57c8221138e0014427822d09f62c1428c8b0280bf18640b38495072e122c0a782af00be2ca41328ac7163a00143f480fb072e0eacaad83a30e562d041b696871685001630c80050ee62064a2d932729fa505405884410a96139a02fc05f02d601ec30c81670916053c15780770f6e20640318229044a4eec123826f065e078ca7e84091d56087ca158b8504f9018e03b8773029e0abc0318eea80ef1cd430c8167092a0e5c03d848b029e0abc002884f0fd215649f4934d0d3a0cbc12d826f0b9a4ff4123886d10ce0cf40c287a110e61f2c7a985610dba069a031c73500be05ac30c8167092a0e5c03d814f055e018c05b807700f20cbc137824700fe110c220855910924d7404d89db277609aa04dc07b065e09bc30c814f000a1a3c3c585cd279621ac43687610f4255dc707914e80ff01ec197826f048e053c157848701ae0cdca7382bd0bc501e639a8397075622bc5c287eb0a4a110440d80790a3207b459b94fd27d62b1203ccac929fa2cba03bc063016e1cd430c8167092a0e5c03d814f055e00145618773109e1fa41168559269a1104225825b02261bdc3c98f5280c7017c03d861902ce122c0a782af000a2c5c56089cb0c0613ec2e6886b0eda018c1088583065e3a52031c02f29ce54fca7e405f8c32059c24a848b029e0abc002805f00c601fc03c80770ee63bac05c8519170501e60d48b2912062b1c4838b1d0826274c301812300f21dc49ae881527765104a7e941502d2176c04d80df0a2d01fe0d4807f158e2d0c20993f506dd01fe0d4873528262c8c56482850b16)))) (q (q (ReplayFast.packedGroup 6 0x3a4cb8580688187000407b8ba904821e7c3fc879725c2030c3eb8db716d60d245f991b3243a338c80f40c38002030ca95806881872824a128a22814700048218f1308f2400a046c00104de009c1c881170232030a045d62b05e2151a043c917072101f612e813f2c26271a034d3750032060c797406582ce088c58488e915ed01667898fab1bc23d92022c2fd1aa901062fa869523c900f686b9277232a00f43d5403f87d64e82000c26d000201d403494430026000403a8069007e043c02080e104d20bac03295dd008a068c68c81b08083000403a8069002600fc08782eb024209a403282d905e61a74043808b008201f403a806900b21ea44eb80a328ea536c29e408b80ca01d481e82d5075a492a043c001002601d403482eb007e0194087826905b20104022807d83620eb480840458d56577404380451ac6191c033c24b01c100fe0008405007d018603a944300d100fe000807500d2510c000803f2bba4a849cc826900bf021c02280e107220e2c42f808b1ac6017c467403f80025774950801300ea01a41758269011200fc00bc0b1002603841c8801729e60e041fd80e301fa04143b987e927e205f201fc0010d1e004c03a806905e200fa023d1e520262ae48b5403f88022ea412087990e9600fc0d29656807f3f5486a8ab921150006009807504da0004248803f00ae16bc153403f80021244136801300ea00fc087817300720bdc5f192092cad00fe08a8001800200fc02283dd04da004c6dd951903fa019ca468dd32bfe0d7c2648ba0807f0004022826904da546404695dd00c20aac070400184da004c03a807d008e09a402b82d905e20a9c087934100020574088803f1f9e03d422990a480030004347801300ea015c15382f105b2011c6c98dbb070258a40d687ab210d01f603e944300ea00e4b32965680fb004c03e810f099901f613481a70cd203841c58391024a27d499e807d16d60682092d5e3024906c6009807500720bac16c91d8833f4ae4189408d88c2019c02286ab2bba09d4335866511a64ee4046407d975201d420082410f3e1fe403e819f007101f603e87d716d5068603a81a0834f004c03a82a7034e599401c41a7802601d40d3410f85d6043a0d6ca7d1d01069eb2b82a700710696bb2899b2ec5068e00b931c8343595c01c419f8aaa58d20c9c193017d034606882f714f5034606880be83270b948b4400986c62eb4070826d068e12b41c4895b00124e6a0c8c33b08b9061639f94f3097505960c28164813f013404f418faba24fbc12f8bfe806f452c01b91608037006c0318aed22950636041824083171ed4a588bd6825704ac07041898b5a0fd20c3c2d51e720bf47a940bd854e02f20bfc015068e033e18c800707160e4407082c9019e0c34647417d91f2271a0bdc01107f905d601389f482e31164003416d833a0a620b4c1a105020b5a0adc2a1020d054695780128293054406f412582fe037a049c2010125043e17880be81ff038414885b304a1032e065801281f3335c18940d7819e032401540c3839e543205dc015072102de00f89ca807f00fc16d82f1223900fe85382d920f900c66bb8012803f04fc00f89d3002a27642f88013002a27644e3837d04c211fc4e4401f84ba088400f89d91c6a1bfc11d89d9138e0df4009401f803e096c2a9843701b202dc4e88525115e271a00fc55304ba10dc06d801f006217c44ec816b13a213744df92c713ae00fc213846b166e530c246866d278100c621b855304ba2eb414280d901b60c240b589bf0a664b24425881308a2113c1de84090dea100c16394450b3206543fd87a11c963b0200fc16b04ba26cc425881326b20a142928b870e62063c0dd81bf06da007c2f888b913b222d44df968713ae00fc2048031089900fe21b855301b2036c37a83e5139d00c62f585ef031e26cc4248837109a22542928731087600fc1e282170a1e1fc435b93d710ae061c17d85c30d25007e12e82850a4a10dc0614013959e2b44009847f15aa004c138801f027e2b4c4e0889312622b7c19787d72b45007e568848900272b3c867801f00260494ba84013803e433c4e08adb15a213dc28c8ad709c2373400986cb0715007e13890cf13822b6c73888af02ae01e4197825b2b462adca088681003e095499e82cb00620584aee81e880632b6c4e08271219e055c55b88af2b461a04197914503ee39c403c825b01760db40eb40138cfe004ca5284b916aa00c495e95f50bc1030e5d69064816f0144a15407d886e0362034c141003100c625c8a0703fe147200ec86900a62e9a00ad5930dd619a4336801d091211fca14820f03ee005419787d116d20b4c034826b00621b9c0139737046e0ca412382550e2e276c14d877128b500c63758669002a2da4197942903ee19b46bc944f2c3a0a3a00ac01d2852083c0a4847f09121bac33495930d9e00540b58af901ae1fac3ba89cb14f20d6c07f932702fa0cca00ac01d285207d43758489029211fcac9810f002a00c4264807d1a96001cb26407d8dd600740a495930e76122423f942903ea00c42648669068e07dc33688ab00fa009420886bf069a10ac013837f06ba16e423e407d803a11fc39d84890dd622ac2fb95930cd20d1c217961b2df60d32031c01b0896537a01bc2a3221100c62678ae3095638e200ac6eb0cd20074087873b068e) (q (ReplayFast.packedGroup 6 0xfc010800d04ce016422c834080b3004c00083f3019a039c05f803d00660bf48c48157003900fe010800d002600fc46180bc807f0034070802102de012c1338421007e033c51e8c69028a134201fc00d08425cd2006c03f0042000426592ab00260164087807b00ae05cc09b816505ee168480e82410f3e052c006407b80b200fc01084cb0026076c03d80e705ee43bc7ef970f02d501ee01f80210b520164133808719620d14b1481270042132c0ed800100b6453401e807a810f0164010803f0996076c2628001002a19a4a27808706324db4115811d011703bc050408799ba00fa03dc001255655dc3cf876d0efe166c0098479082e002c03d82f702aa460c0da900080f702fc7e6908f212606e4385405980b20084009803f0996191c013808701160594262815d1c4e01ea045c00100320bc479b407b87d601ea043c021007e05d402c815d0c8e000413784c51c4e1a3c08c80010042132c95580132aee1e643a5879725c2166c6db83491c42021c00c8dbd05e255647838f2705224e8a043d5770f3e20cc0b285030aa601ee00f948880b300fc010815d068a108c5e3860f01c100fe01f802100b2020c000826700f6013409c84c728ca022c1838345260e058c0d480870152039c7e392a520d2469c95486dd0066112c7678097064902a60418001018602a406682d51e423f0c36e8ecf089605e43cf85530a7d02a6041892908f20e648ce40878042016401f826700f6131c04583070026000417c80cd01ce04043cb92cf1cfa460431880868117008403d80010af62eaca4985870af2193c1a4808b0152039c7e392a520d24aa40dc8033089603d470c9297238e114cab040a980f6519405483c90186363421940c3818611e480491a9234603d48cf40c380020b547908fc301ea3ee2054c07b268602a423c8b15231246a436e91a28153000416a8f211f8603d42298fb88117000400982f9019a00cc073862b031a021e3cc874b0f3a21e41a78659083e461a03dc01300020fcc05f80cd01ce0bf423c9188807f0164010826701c200fc0268139059a0c3463487092bda28f425d838b039a31fc1a3403f81c20a4402c82670106004c0008087007e0c1c03d8eb901160bf45f291a681173f7c84882e91d9d01ee02c826701c20a44043803f060e008403d80012556020c0c687970f3e1e643fe92cf0ec21d2c1ff80e305ba093c7b0407b80b2099c0708291010e00fc183801305fa00049558021031a1e5c3cc92e1259e1d2c03d80c31bc21a5404587ab18ea421201fc0012556008400981dd01d206343cb879f25c21d8401f80d305fa3f7c87a8de1213100fe00092ab010606343cc874b0f3e1d843cb92cf0ffa4b8400980a901f20ffc071972b1bc200fa07cc001030e21a48d4408780b2021c1a280f12741021e02c961501d2042c06f8015010d02a63cc874b0f2e4b3c970801300020bf406180a91bc25cac4348fcc81e300541f540e986a61f62071c47912a24672069cc9d00023ae454c91a681170004955818d0f2e1ff417e83ff011643b4848865f21b9030e17e834f212502a68428479007d01ee000807b2e55022e3d5943f0b62423203dce7d1f9901660108013017a0134355800104de038408c811305222ba45d5949316d2358c315834900ae023c019818d0f2e1e74970887904ee46ec8da91b9236e1a54592403f80023dac79383b91ecd00f610c80cc804300fc009803d04ce008403d87a917e6016417c806880f7008401e80e1007e0d1cb43801304ce01ec3238db7102e1a8c350815925fe1c4415581f904ce2fcc0eb914d00b1019614f80a8807f00f41a282670632004c0108bf300b20be417b8065084201a4705808b002a00fc9e4408bab8a2cda01fd2b1050d00f60708021000209bc12a8013007a1ea401f407b97e622da034c00124f23eb423c919680cb000484590d508f23cba02cc001093900fe5f994b52eae492a01ec013021e05cc17b960c8043008401e87a91ce500f6070803d0632008401f80e1007a099c01082cd2bc60a441838ba9000210846b4838907220d2400a802708f610dc1208bf301ba1e5ca3380a2807f0bbc059403d807e0084000826f01d200f420393cd00b2009c3d48a1504aa0c7c190839f099213bc08f97330a0d016602c8e72807b00840328001007a09ba032c03f17e601645d8921f24361a54589405980020464137403f8042000413786ab007b04643d4402180d2135c0138021019e5a4a010cbf309ae5a4c00080f709ae01a45d4817504821e5c970803f04ce028c203804f004e008450a93d506ce191ca6483072c760d2416483a100ca00f40788291274601ec02c40658a0e156c055817a807f135c0138021007d00f618d8cef01a61c641c684c127110086034826709ae05d4323836d00021a3c1a286a32c5236dc0ee84232b5200841a48bc7273a344c5f9803d0162042c032403d800203dc5d482410f2e4b84051803d19c646fc8e08f650602470a034c4d7011a135c0098001004e09bc061840701c628545f980692d2658ec04582550592272c1cf84890a0e0bd2071c4d7000209bc06184070b7e05d432380e301fa036c4f180f881fb101c2df93cd27360464ad440e39dfe574a061c4d702ea000407b8ba904821e7c3b6836d018650bcb9c8bf302e658ac8d9843d203d030e06189c90002) (ReplayFast.packedGroup 6 0x44a58181003e41b43d18c9c8043000411a914108923faa00fc001129606044ff401d8002039c066801d21fd00365ed80f32c1d002e550816680030084009800d003e00c40098021003e00ec005800d00020384533826f15d204640198b69012100ee00681ac803f002c0108013001a00042cd801f0076392c070879705222ba4970804105d60b646d791df1d4a46b2020c04105be5cea020c00d23964754b2b844517f500ee00080cd05d6006200fc021000209bc2cd800b001a007c070811905222ba45338d692aee1e5c3cf92e10ff200cc5b4962b1b8600ec1e18018807746cc6f0921c80674a849cc8e12803f0084000826f0b36002c009800d01ee0104abb879f0ff200cc08c8165003e271c4e183c30662472a019c041001a000400c82f11e5100c607382eb05be474a005c013001a008400581ad09960034100955080170084009800d00164abc26580ca80170084009800d0002002c00c962505b20bc42658f2880170084000826f002600340198e4b0f3e1db4005804d01c2044c08b811915d2299c48f926f0352073461c82970996023c01d80930e1606aa005c021000209bc72587990e961e7c3b087970ffa4b84019859b00260034088804102ca2544040803100160a4457482551bbe271c4e183312355010616c82e502e500c6006801300620ffc0384031801a428c17891cc8043099c00980310042011c020842100890106009800d0082108450b404197521084009800d01a201ec0204047804200c40098421000e10dc023965700e5011e0108007086e1084018804700260034b2b9110808f008400384372cae004c133803100421084006847916e10086018802104ce000403480b52cae3ea400080b5008e35a45d48013001a08bc12096570f2e028c7b88fab1eb63e9c2d980f51f46021c7d0846b00ee13247d24077903e0ecc31e8a7f0cba1414add8f6480d3099c010803100ee50b402380011ad22ea4009800d045e0904b2b8797014647948c9927324ee014c07a926b010e499c03484c924e20ecc09982c30106470a043d2cf0ffa0ebcaba8e1f23de16d4b4182bb1181020e4f18cce80f70e4ca954077806200046b48ba904821e7c3fc88a700622ea40008d6904821e6c439879f0eda1e5c40f82670042011c23c8929001a08bc051916b232a46448c580f508964634235807700f612242fb8af90106459c76a81971a5101ee133918b232a464407a918d08d600348b58ba9000235a4120879b10e61e7c3b68797103e036c03d8083899229fc8c7407ba32a464422580011ad21414521916701363b5203bd195103e059c0a48015162a13242f4918f076618f4a94885709b20622034c00d23ca207c0008d6924e603d4935846b099249c40e1952914fe023c26c85051d05011e009800d0002011c0348073075a01ea039c00d000212da023c013000235a45d4800d04821e7c3b0804700a611e471891112eca595a023c0011ad209043cf87f9001a2dc4b2b967f2ec500c60108267008e05c401082670062011e2658013001a477402284790083003402082f7052501060068192806300842658021098a099c009800d000200c4039804700d201dc020948300f73c1c1728f0c80831e5c3fe865f07fe010203bc00d00023ccc1728f7480d300340009556808f004c133803100e601a400092ab00421eac347804680e700340008f571e49011e26285a926da00542af83c6806300841338047098a01dc1ff803101c20a8408380f100e500c6009800d235e01ec172818123ee45bc097803080f70004955800d21523f7c87690f52122437404a863d02661684a3f407387f60db4009800d068e58dc6f6853d26ae03ec09e844b00e501de00092ab0026166c23c95770f2e1e7c3cc87fd0ec21d2c4a883ff001a4234172916c808f008403b8021008e015a03bc0e1008e056c9d04069801a00047bc4057821604b2023c4cb01e101160068001019a0bdc16f8f28808300340008f3105ca3dca018c0012556004c006805308f20d2c52b91af0eb215941618d368043099c01080310842020c009800d008a000407b8d3f2622339464e8751000e0b9c21b908707264c82018c02104ce2fcc009800d00d20b9c02080468043004c133802101060034022800108424c446728c9d05ce1a5407f90868043004c02b8267001a00040108031037a01dc23c885480af003417c80ae8063099c01084c7009a00340708025039a00c41c5805700b206142ae803f068d016607080d901b60ffc08583350de9015e0068267004200c41c5804d004a0734070805728ba57b41a281851c26217c14f82810166233c700864b0792027a02bc437071600840e6804d001a12b41a3803f0aba4d5a01fc7070e12217c22e4031809a009407080150a324f0451e84ad068e237c10394b9029a0f04084402582c60e4409a85192782237a010c013001a0114000931119ca32741738479210d0036010800d0062132c2d48013007e0094087805702e6059417b80e714d6031c90340258042003401885a9004a0c641a28cb1002a0a941158208804b0084018800d098a191c0259629004a0d1c713893306a253cc9df403f804200c42d48647001a009c0ae808d019e1a8c35080e108460b0438c4031800200fc02c826f023200c4010800d002637745d085870c9e214ca5d871a80b3))) (q (ReplayFast.packedGroup 6 0x4c00380e104de0a44574825500020e2c1a4811707220db400d93990d5600cc56587a903ba089c035906b13a6271c4ec893713a1006e00089f9003244c4899910d0b2a175413c87b10f5a20143fc874b0036449c52883c48037000489883ff225238843e18691098a44b2008c001226244cc2ca83ff001f000400c913122520c04896400d800200648988fe9226a23248944009816e11dc03e400784da0024003800f00260034073805d0035003628c968c8013004c0038009001e099c9d0801101ce01740064011802a2c542a9837d0f6a062c02480b8801f003c19780070a32004458a93bf161e0e2cb3785272a622c32008c00f29e60022007c0072742001c00980090002089c00a8167068e0cbc07089c915ee2c4cb58838b09f20e9c0cd8b0b0fce2b343e382b502fe074a004c001001e0044b4380070011006e133800c8023001c0078267068e0c1c3bb800101ce033411a82a321fd003e18a800701764e82006c001046a033401a800e80134f440988235019a2ea401a8267001d001e13680010012004c00d804904ce00745d48007001a0044afc84551b3a008434783452d26285c023944c8043012484f8013175203dc0078021289e0a9446f4021868e0384a0885070c4a0084ae7807f166d008601494b88023004c004801b0092099c00e8007001a101c06d89e307ca00045d484cf07c615cc50b944d1796011a006d4f3044e4f741a39453213e02e43838c710659001e000801d080e002400d804901ee099c058836d039e001c0e480e1086e133c0a980c908ee004415680d7040e0bb414f8145273600342d683470d1e01f40208031258a3d1a00ec3ff00360f240258df10012015c003804929e6089c1a381d7013a008c170401b804a002400e92b10036116c23b84070042099c0b0815f00262ea4016800f006e290c05685e5033a00ac1f783590b5613241898dc9261a0d1c387871e806f014408680298e22105200ec0010036101c00e80db13c60f947608a92804b002400d8407003a008413381c7039a00441ea802508ee116c05380ad01660384155860f198658ca012c001080e004406d89e30df20f94760878f068a3292010c01d0036101c1eb80090026047401081db2bf211dc22d8cdb06da194c20480e100a207541c581f5004a290c150810702da2cda012c00101c20cbc08685fd0e22183c1b5818f056a0bfc3e487c710361f9c23183a517da2fac27d8a0c8043006c00e84070012036c4f186f907ca11c40ed80011d82135c086810719490076000801b0012004c197801529e612241a38267060e00dc03189cb15f2035410d951506fa1f9c3e3801f028e0c1432b86d70039007e1db822709ae14e405584108037000400483c9079a099c00d813103b6131ca32815f2562007c070941101d603141018102803f089c1ff8dfa8037099c1e683c90012006c0e684c701c204ac02c801529e64f741c583470e120c5c01f401b84ce0f2c004801f19b6038400d80210cd21994351838b02d2048a010c3c919b635241e583c700a20ac4084401f84ce0f341e583c90012004c07080b700360a4402b829f054200841a280e9003e4c42010c34701b60ffc08480a50bca55fc0c8401b879a53cc113891727ba0d1c1ff8cdb03321c1c1e7400f8002039c01e8234801300242108001003600240a38013065e008415a81390cea009400a96870de626dc11586532b6e003c18186c10f8e1bc43f384c90e460eac277853c80430004010801b0012099c01280152d0e1bcca2788df068e1324333866d03fe081c0bb830725ea048c01b8a4300c63292012c021005a2ea400d82670002453402d80e7005208d2010c01b0012004ca328001279204c200dc00904ce0e4400d871b0002009c09c867513ca292c3678347060e00dc031803a80370e440048267004a03940008407002a1b3c28c8347060e37b401b801b00c61b9c37481af0fde329200dc001005a2ea4009801b00420f143f892cf01c20a44022824f049a16cc0298f50808b00040229106807700b45d48021078a1fd443980370622037201bc001006e3d4a012c009009a132c012402180023d1c8a491011c7e0e7200ec00122b6451cb8e91048013099c009832f0076002401080b1003a0054b43822b068e013c070839500ca1bcc2c795b7286e0432027c001060e285ca268ded028603ec29e8a5d05460dec87f4047800203dc1f1840b1e7a43fc8369563119500f60668029a1fe0e4c1e24021801200ec133804f0042007400a968704560d1c706800f0636022a00ec00904ce453401e80e1229a0a4400e40218012099c00980210de64f22004c0290722001c28c83890d8257e43748027001100a61338029072219a401383471bda19a400a8b36805300ec027840704ce0e441c480e1002a08ac28c8a3d278212ec1a3885f06aa00fc1648028808b22cc885403b8002004c01d84c5008a04c403c837b229a0d1c00a93070a3e5d1a022c03b01c20e4400a8669004e12b459b403b800200ec1ff8391002a08ac1c480e104ce146451e93c1068e217c022829f079a0f3a022d5e302590106000894a80775594098401d800208d406680350039008600080210262039c11a90ff180a00b42054031800203841488181210241b42ca85b310d21e9c96787f910c6172c27c81952b7a41d41ff9076803f) (q (ReplayFast.packedGroup 4 0x53c000801508fe122400693c90e0a046a000d443002e0004007866d06ca4f14147837f06ea01442f3400fa88605045a483770035000609d800102a25b44060400ba91a04fca2180210032004430d801c8007004c35592a12bba4e6400180090016008c006c141002e001420a93c88017046499e84f304de191c03380890519000e950868f00da0064008859500061cfc77f80ed001e1ad400f800b0b621d3a001c06d2732577435593bf01be036434f8437000609bc002814f033d000e347804300060032011c17d2b460a2a00ec13f2742523457b8ae704462c4c00a82b706722c543598b0c801f1cfc076868f003a00e403a86ab0d6a1314007400d84d201d401c806f08160032000c0010d2100866c580e0803f0004894401d8002449a00cc0012261005e000912480230004899400d800243f2004c00706da002403a814101c209a4044801125421aac9cc95dd07220e2c02f801710be0e04006801f040a006432395a901090066950838b0d5600cc140840304c50046004800700c1003620280098002001c13780e104aa2ba400e836d25422da400680b114ce01ac004400d80021b3c00c9133221a3fa411985d5012a00bc921912707fe003426584c70d220042006c001003244a402a83af1fd200bc0358173001a02640139114803b) (ReplayFast.packedGroup 0 0xe000c009800b0012055ca218141002e09bc00281190252)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36092 : (runProg 6 (evenMask 217) (s36092,get4 s36092 0) p36092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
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
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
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
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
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
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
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
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h84 h86 h88 h90 h96 h104 h106 h110 h116 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36092 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,Z6921,(R u1 Z3 1)⟩,⟨(R u79 Z748 79),(R Z4987 u76 76),(R Z7631 u116 116),(R u79 Z748 79)⟩,⟨Z1848,(R Z5749 u96 96),Z1848,Z1848⟩,⟨(R u63 Z2815 63),Z6406,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3831,(R (R Z7051 u82 82) u118 118),(R (R Z165 u20 20) u36 36)⟩,⟨Z1064,(R Z5139 u96 96),(R Z7774 u118 118),Z1064⟩,⟨(R u104 Z2062 104),Z5890,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z3051 127),(R Z6556 u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4294 u22 22) u86 86),(R Z7178 u82 82),(R Z374 u24 24)⟩,⟨Z1311,(R (R (R Z5370 u22 22) u86 86) u96 96),Z1311,Z1311⟩,⟨(R u44 (R (R Z2266 u36 36) u42 42) 44),Z6070,(R u44 (R (R Z2266 u36 36) u42 42) 44),(R u44 (R (R Z2266 u36 36) u42 42) 44)⟩,⟨(R u63 Z3244 63),(R Z6710 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4859 u36 36),Z7347,(R u44 Z580 44)⟩,⟨Z1519,(R (R Z5538 u90 90) u96 96),Z1519,Z1519⟩,⟨(R u113 Z2531 113),(R Z6188 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3420,Z6819,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3699,Z6973,(R u65 Z25 65)⟩,⟨(R u15 Z767 15),(R (R Z5016 u36 36) u76 76),Z7652,(R u15 Z767 15)⟩,⟨Z1905,(R Z5779 u36 36),Z1905,Z1905⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6442 u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z226 65),Z3875,Z7097,(R u65 Z226 65)⟩,⟨(R u88 Z1159 88),Z5164,(R Z7842 u118 118),(R u88 Z1159 88)⟩,⟨(R u104 Z2079 104),Z5979,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3101,(R Z6586 u110 110),Z3101,Z3101⟩⟩,⟨⟨(R u104 Z397 104),(R Z4568 u36 36),(R (R Z7225 u82 82) u118 118),(R u104 Z397 104)⟩,⟨Z1382,(R (R Z5388 u22 22) u86 86),Z1382,Z1382⟩,⟨(R Z2345 u110 110),Z6100,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3263 127),Z6730,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4897,(R (R Z7392 u110 110) u116 116),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5600 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2548 49),(R (R Z6219 u82 82) u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3496,Z6839,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3746,(R Z6997 u110 110),(R u1 Z45 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z5044 u76 76),(R Z7687 u118 118),(R (R Z887 u20 20) u22 22)⟩,⟨Z1933,Z5806,Z1933,Z1933⟩,⟨(R u113 Z2940 113),(R Z6477 u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4069 u76 76),Z7118,(R Z271 u22 22)⟩,⟨Z1247,(R (R Z5318 u22 22) u86 86),Z1247,Z1247⟩,⟨(R u106 Z2116 106),(R Z6015 u110 110),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3154 127),(R Z6616 u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4737 u76 76) u90 90),(R (R Z7246 u82 82) u118 118),(R u65 Z449 65)⟩,⟨Z1410,(R (R Z5413 u22 22) u86 86),Z1410,Z1410⟩,⟨Z2401,Z6131,Z2401,Z2401⟩,⟨(R u127 Z3298 127),(R Z6751 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z696,(R (R (R (R Z4938 u22 22) u76 76) u86 86) u90 90),Z7447,Z696⟩,⟨(R (R Z1734 u36 36) u42 42),Z5650,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R Z2645 u116 116),Z6248,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3561,(R (R Z6879 u110 110) u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,(R Z7025 u118 118),(R u65 Z115 65)⟩,⟨Z960,(R (R (R Z5078 u22 22) u36 36) u86 86),(R (R Z7730 u116 116) u118 118),Z960⟩,⟨Z1990,Z5833,Z1990,Z1990⟩,⟨(R Z2991 u42 42),(R Z6522 u116 116),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4126 u22 22) u86 86),Z7144,(R u15 Z309 15)⟩,⟨Z1294,(R (R (R Z5339 u22 22) u86 86) u90 90),Z1294,Z1294⟩,⟨Z2215,(R Z6036 u82 82),Z2215,Z2215⟩,⟨Z3199,Z6670,Z3199,Z3199⟩⟩,⟨⟨(R u106 Z503 106),(R (R (R Z4788 u22 22) u86 86) u96 96),(R (R (R Z7290 u82 82) u116 116) u118 118),(R u106 Z503 106)⟩,⟨Z1492,(R Z5471 u36 36),Z1492,Z1492⟩,⟨(R u49 Z2510 49),(R Z6160 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3357,Z6778,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z727 15),(R Z4957 u76 76),Z7587,(R u15 Z727 15)⟩,⟨(R Z1789 u36 36),(R Z5720 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2743 113),Z6290,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3613,(R Z6899 u118 118),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3661,Z6931,(R u1 Z7 1)⟩,⟨(R u79 Z752 79),(R (R (R Z5002 u36 36) u76 76) u96 96),Z7635,(R u79 Z752 79)⟩,⟨Z1871,(R Z5756 u36 36),Z1871,Z1871⟩,⟨(R u127 Z2840 127),Z6412,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u84 Z183 84),Z3843,Z7057,(R u84 Z183 84)⟩,⟨(R Z1071 u86 86),(R Z5149 u36 36),(R (R Z7794 u116 116) u118 118),(R Z1071 u86 86)⟩,⟨(R u104 Z2067 104),Z5954,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u127 Z3062 127),(R Z6562 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4300 u22 22) u86 86),(R (R Z7186 u82 82) u118 118),(R (R Z378 u24 24) u40 40)⟩,⟨Z1343,(R (R (R Z5374 u22 22) u36 36) u86 86),Z1343,Z1343⟩,⟨Z2303,Z6080,Z2303,Z2303⟩,⟨(R u127 Z3250 127),(R Z6714 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z618,Z4871,Z7352,Z618⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R Z5547 u36 36) u90 90),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2535 113),(R Z6195 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3456,(R Z6825 u110 110),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3706,(R Z6979 u116 116),(R u65 Z32 65)⟩,⟨(R u79 Z793 79),(R Z5021 u76 76),Z7661,(R u79 Z793 79)⟩,⟨Z1913,(R Z5784 u36 36),Z1913,Z1913⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6447,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z237 65),Z3883,(R Z7104 u116 116),(R u65 Z237 65)⟩,⟨Z1168,Z5179,(R (R Z7852 u116 116) u118 118),Z1168⟩,⟨Z2083,Z5991,Z2083,Z2083⟩,⟨(R Z3120 u108 108),(R Z6591 u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4581 u36 36),(R Z7229 u82 82),(R u1 Z408 1)⟩,⟨Z1390,(R (R Z5393 u22 22) u86 86),Z1390,Z1390⟩,⟨Z2352,Z6106,Z2352,Z2352⟩,⟨(R u63 Z3267 63),Z6735,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z671,(R Z4906 u76 76),(R Z7397 u118 118),Z671⟩,⟨(R Z1630 u24 24),(R Z5605 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2575 113),(R (R Z6224 u82 82) u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3506,(R Z6845 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,Z7001,(R u65 Z66 65)⟩,⟨Z934,(R Z5049 u76 76),(R Z7695 u118 118),Z934⟩,⟨Z1943,Z5810,Z1943,Z1943⟩,⟨(R u113 Z2952 113),(R Z6486 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z282,(R Z4075 u76 76),(R Z7124 u110 110),Z282⟩,⟨Z1273,(R (R Z5326 u22 22) u86 86),Z1273,Z1273⟩,⟨(R u106 Z2172 106),(R Z6020 u116 116),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3165 127),(R Z6623 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z460,(R Z4745 u76 76),(R (R Z7254 u82 82) u116 116),Z460⟩,⟨Z1447,(R (R Z5417 u22 22) u86 86),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6136,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3319,(R Z6755 u82 82),Z3319,Z3319⟩⟩,⟨⟨Z705,(R (R (R (R Z4942 u22 22) u36 36) u76 76) u86 86),Z7567,Z705⟩,⟨(R u106 Z1749 106),(R Z5671 u36 36),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6256,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3569,(R Z6883 u118 118),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3797,(R Z7035 u116 116),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5083 u22 22) u86 86),(R Z7744 u110 110),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2002 u40 40),Z5856,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u106 Z3003 106),Z6530,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4259 u22 22) u86 86) u90 90),Z7151,(R u79 Z328 79)⟩,⟨Z1298,(R (R Z5344 u22 22) u86 86),Z1298,Z1298⟩,⟨Z2235,Z6050,Z2235,Z2235⟩,⟨Z3216,(R (R Z6692 u110 110) u116 116),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4794 u22 22) u86 86),Z7321,(R u15 Z519 15)⟩,⟨Z1497,(R (R Z5510 u90 90) u96 96),Z1497,Z1497⟩,⟨(R u49 Z2515 49),Z6166,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3375,(R Z6791 u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4969 u36 36) u76 76) u90 90),(R Z7601 u110 110),(R u15 Z732 15)⟩,⟨Z1798,(R Z5724 u96 96),Z1798,Z1798⟩,⟨Z2755,Z6311,Z2755,Z2755⟩,⟨Z3617,(R Z6905 u82 82),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3670,Z6960,(R u1 Z15 1)⟩,⟨(R u15 Z759 15),(R (R Z5007 u76 76) u96 96),Z7642,(R u15 Z759 15)⟩,⟨Z1886,(R Z5762 u36 36),Z1886,Z1886⟩,⟨(R u127 Z2849 127),Z6426,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z195 1),Z3854,(R Z7065 u116 116),(R u1 Z195 1)⟩,⟨Z1129,(R Z5155 u36 36),(R (R Z7812 u110 110) u116 116),Z1129⟩,⟨(R u104 Z2071 104),Z5959,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u44 Z3079 44),Z6567,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4310 u22 22) u86 86),(R Z7194 u82 82),(R u88 Z385 88)⟩,⟨Z1363,(R (R (R Z5379 u22 22) u36 36) u86 86),Z1363,Z1363⟩,⟨Z2318,(R Z6089 u116 116),Z2318,Z2318⟩,⟨(R u127 Z3254 127),Z6720,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4875,(R Z7358 u110 110),(R u15 Z630 15)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z5555 u90 90),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2540 113),(R Z6200 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3464,Z6829,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3729,Z6983,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5026 u76 76),Z7666,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1920,Z5791,Z1920,Z1920⟩,⟨(R u49 Z2920 49),Z6454,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z247,(R (R Z3911 u22 22) u86 86),Z7108,Z247⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5186,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2104 u42 42),Z5996,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3124,(R Z6596 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z423 1),Z4688,(R (R Z7235 u82 82) u116 116),(R u1 Z423 1)⟩,⟨Z1395,(R (R Z5403 u22 22) u86 86),Z1395,Z1395⟩,⟨Z2362,Z6112,Z2362,Z2362⟩,⟨(R u63 Z3272 63),Z6739,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z684,(R Z4912 u76 76),Z7422,Z684⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5615 u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),(R Z6230 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3524,(R Z6854 u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3762,(R Z7007 u118 118),Z88⟩,⟨(R Z940 u20 20),(R Z5053 u76 76),(R Z7703 u118 118),(R Z940 u20 20)⟩,⟨(R Z1950 u40 40),Z5815,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2958 113),Z6494,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4097 u76 76),Z7129,(R Z294 u86 86)⟩,⟨(R Z1285 u90 90),(R (R (R (R Z5330 u22 22) u36 36) u86 86) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z6026,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨Z3185,(R Z6658 u110 110),Z3185,Z3185⟩⟩,⟨⟨Z473,(R Z4757 u96 96),(R Z7264 u82 82),Z473⟩,⟨Z1471,Z5441,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6146,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3325,(R (R Z6761 u82 82) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z714,(R (R (R Z4947 u22 22) u76 76) u86 86),(R Z7574 u110 110),Z714⟩,⟨(R u106 Z1756 106),Z5704,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2700,Z6264,Z2700,Z2700⟩,⟨Z3578,Z6889,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3811,(R Z7041 u82 82),(R u65 Z130 65)⟩,⟨Z1023,(R (R Z5087 u22 22) u86 86),(R Z7756 u116 116),Z1023⟩,⟨(R u104 Z2009 104),Z5860,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3018,Z6536,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4267 u22 22) u86 86),(R (R Z7168 u110 110) u118 118),(R u79 Z341 79)⟩,⟨Z1302,(R (R Z5354 u22 22) u86 86),Z1302,Z1302⟩,⟨(R Z2240 u108 108),Z6055,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3227 u110 110) u118 118),(R Z6699 u110 110),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4798 u22 22) u86 86),(R Z7330 u118 118),(R u79 Z551 79)⟩,⟨Z1503,(R Z5517 u90 90),Z1503,Z1503⟩,⟨(R u49 Z2522 49),(R Z6172 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3392,Z6808,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4975 u76 76) u90 90),(R Z7610 u118 118),(R u15 Z739 15)⟩,⟨Z1808,(R Z5739 u96 96),Z1808,Z1808⟩,⟨Z2767,Z6328,Z2767,Z2767⟩,⟨Z3632,(R Z6909 u82 82),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R Z6969 u118 118),(R u65 Z21 65)⟩,⟨(R u15 Z763 15),(R (R Z5011 u76 76) u96 96),(R Z7648 u110 110),(R u15 Z763 15)⟩,⟨Z1896,(R Z5774 u36 36),Z1896,Z1896⟩,⟨Z2859,(R Z6436 u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z211 1),Z3866,(R Z7079 u116 116),(R u1 Z211 1)⟩,⟨(R Z1154 u24 24),Z5160,(R Z7817 u118 118),(R Z1154 u24 24)⟩,⟨(R u104 Z2075 104),Z5966,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u44 Z3087 44),Z6572,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4470 u96 96),(R Z7217 u82 82),(R u104 Z392 104)⟩,⟨Z1370,(R (R Z5384 u22 22) u86 86),Z1370,Z1370⟩,⟨Z2341,(R Z6094 u118 118),Z2341,Z2341⟩,⟨(R u127 Z3258 127),Z6725,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4891,(R Z7366 u110 110),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5573 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6210 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3489,(R Z6835 u110 110),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R Z6989 u116 116),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5032 u76 76),(R (R Z7683 u110 110) u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1929,Z5802,Z1929,Z1929⟩,⟨(R u49 Z2929 49),Z6460,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z262,(R (R (R Z4059 u22 22) u76 76) u86 86),(R Z7114 u110 110),Z262⟩,⟨Z1238,(R (R Z5314 u22 22) u86 86),Z1238,Z1238⟩,⟨(R u106 Z2110 106),Z6006,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3140 63),Z6606,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4720,(R Z7239 u82 82),(R u65 Z440 65)⟩,⟨Z1401,(R (R Z5408 u22 22) u86 86),Z1401,Z1401⟩,⟨(R Z2369 u42 42),Z6122,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3292 127),(R Z6746 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z691,(R Z4918 u76 76),(R Z7432 u118 118),Z691⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5628,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),Z6236,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3542,Z6862,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3767,(R Z7014 u118 118),(R u1 Z101 1)⟩,⟨(R u84 Z950 84),(R (R (R Z5074 u22 22) u86 86) u90 90),(R Z7719 u110 110),(R u84 Z950 84)⟩,⟨(R u104 Z1963 104),Z5826,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2986 u42 42),(R Z6518 u110 110),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4108 u76 76),Z7136,(R Z298 u86 86)⟩,⟨Z1290,(R (R (R Z5335 u22 22) u86 86) u90 90),Z1290,Z1290⟩,⟨Z2189,Z6031,Z2189,Z2189⟩,⟨Z3195,(R Z6663 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R Z483 u42 42),Z4764,(R (R Z7281 u82 82) u118 118),(R Z483 u42 42)⟩,⟨Z1481,(R Z5465 u36 36),Z1481,Z1481⟩,⟨(R Z2478 u40 40),(R Z6155 u110 110),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3351,Z6768,Z3351,Z3351⟩⟩,⟨⟨(R Z721 u110 110),(R (R (R Z4951 u22 22) u76 76) u86 86),Z7578,(R Z721 u110 110)⟩,⟨Z1783,(R (R Z5715 u36 36) u96 96),Z1783,Z1783⟩,⟨(R u49 Z2717 49),(R Z6282 u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3593,Z6893,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z152,Z3823,(R Z7045 u82 82),Z152⟩,⟨(R Z1045 u22 22),(R Z5106 u90 90),(R Z7767 u116 116),(R Z1045 u22 22)⟩,⟨(R u104 Z2058 104),Z5869,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u63 Z3037 63),Z6547,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z349,(R (R (R Z4276 u22 22) u36 36) u86 86),(R Z7172 u118 118),Z349⟩,⟨Z1306,(R (R (R Z5364 u22 22) u86 86) u96 96),Z1306,Z1306⟩,⟨(R u44 Z2252 44),Z6064,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3234 63),(R (R Z6704 u116 116) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4817 u90 90),(R Z7339 u110 110),(R Z562 u76 76)⟩,⟨Z1510,(R (R Z5522 u36 36) u90 90),Z1510,Z1510⟩,⟨(R u113 Z2527 113),(R Z6182 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3412,(R Z6815 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4980 u76 76) u96 96),Z7622,(R u79 Z744 79)⟩,⟨Z1814,(R Z5743 u96 96),Z1814,Z1814⟩,⟨(R Z2778 u22 22),Z6346,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3639,(R (R Z6915 u82 82) u118 118),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,Z6922,(R u1 Z4 1)⟩,⟨(R u79 Z749 79),(R Z4988 u76 76),(R Z7632 u118 118),(R u79 Z749 79)⟩,⟨(R u104 Z1851 104),(R Z5750 u96 96),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u63 Z2826 63),Z6408,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3832,(R Z7052 u82 82),(R (R Z166 u20 20) u36 36)⟩,⟨Z1065,(R Z5144 u96 96),(R Z7783 u110 110),Z1065⟩,⟨(R u104 Z2063 104),Z5930,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z3056 127),(R Z6558 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4297 u22 22) u86 86),(R Z7182 u82 82),(R Z375 u40 40)⟩,⟨Z1312,(R (R (R Z5371 u22 22) u86 86) u96 96),Z1312,Z1312⟩,⟨(R u44 (R (R Z2268 u36 36) u42 42) 44),Z6071,(R u44 (R (R Z2268 u36 36) u42 42) 44),(R u44 (R (R Z2268 u36 36) u42 42) 44)⟩,⟨(R u63 Z3247 63),(R Z6711 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4864 u36 36),(R Z7349 u110 110),(R u44 Z581 44)⟩,⟨(R Z1524 u22 22),(R (R Z5539 u90 90) u96 96),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u113 Z2532 113),(R Z6190 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3434,Z6820,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3701,Z6974,(R u65 Z26 65)⟩,⟨(R u15 Z768 15),(R (R Z5017 u36 36) u76 76),(R Z7656 u110 110),(R u15 Z768 15)⟩,⟨Z1906,(R Z5781 u36 36),Z1906,Z1906⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6444 u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z227 65),Z3879,Z7098,(R u65 Z227 65)⟩,⟨(R u88 Z1161 88),Z5166,(R (R (R Z7849 u110 110) u116 116) u118 118),(R u88 Z1161 88)⟩,⟨(R u104 Z2080 104),Z5980,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3110,(R Z6587 u110 110),Z3110,Z3110⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4574 u36 36),(R Z7226 u82 82),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1383,(R (R Z5389 u22 22) u86 86),Z1383,Z1383⟩,⟨Z2347,(R Z6102 u82 82),Z2347,Z2347⟩,⟨Z3264,(R Z6731 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z658 79),Z4899,(R Z7394 u110 110),(R u79 Z658 79)⟩,⟨(R Z1627 u24 24),(R Z5602 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2549 49),(R (R Z6220 u82 82) u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3498,Z6840,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3747,(R Z6998 u116 116),(R u65 Z62 65)⟩,⟨(R Z888 u20 20),(R Z5045 u76 76),Z7689,(R Z888 u20 20)⟩,⟨Z1934,Z5807,Z1934,Z1934⟩,⟨(R u113 Z2943 113),(R Z6480 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4070 u76 76),Z7119,(R Z272 u22 22)⟩,⟨Z1248,(R (R Z5319 u22 22) u86 86),Z1248,Z1248⟩,⟨Z2135,(R Z6016 u110 110),Z2135,Z2135⟩,⟨(R u127 Z3162 127),(R Z6618 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4738 u76 76),(R Z7247 u82 82),(R u65 Z450 65)⟩,⟨Z1413,(R (R Z5414 u22 22) u86 86),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6132,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3316 u96 96),(R Z6752 u82 82),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z697,(R (R (R Z4939 u22 22) u76 76) u86 86),(R Z7450 u116 116),Z697⟩,⟨(R Z1735 u36 36),(R (R Z5653 u36 36) u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2652,Z6250,Z2652,Z2652⟩,⟨Z3563,(R Z6880 u110 110),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3793,(R (R Z7031 u110 110) u116 116),(R u65 Z116 65)⟩,⟨Z961,(R (R Z5079 u22 22) u86 86),(R Z7731 u116 116),Z961⟩,⟨(R Z1998 u40 40),Z5834,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2992,(R Z6523 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4127 u22 22) u86 86),(R Z7148 u110 110),(R u15 Z315 15)⟩,⟨Z1295,(R (R Z5340 u22 22) u86 86),Z1295,Z1295⟩,⟨Z2229,Z6038,Z2229,Z2229⟩,⟨Z3200,Z6672,Z3200,Z3200⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z4789 u22 22) u36 36) u86 86),(R (R Z7291 u82 82) u116 116),(R (R Z506 u76 76) u90 90)⟩,⟨Z1494,(R Z5472 u36 36),Z1494,Z1494⟩,⟨(R u49 Z2511 49),(R Z6162 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3359,Z6781,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z728 15),(R Z4964 u76 76),(R Z7593 u110 110),(R u15 Z728 15)⟩,⟨Z1791,(R Z5721 u96 96),Z1791,Z1791⟩,⟨(R u113 Z2744 113),Z6291,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3614,Z6900,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3663,Z6937,(R u1 Z8 1)⟩,⟨(R u79 Z753 79),(R (R Z5003 u76 76) u96 96),(R Z7639 u110 110),(R u79 Z753 79)⟩,⟨Z1873,(R Z5757 u36 36),Z1873,Z1873⟩,⟨(R u127 Z2841 127),Z6414,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u84 Z186 84),Z3847,Z7058,(R u84 Z186 84)⟩,⟨(R Z1072 u86 86),(R Z5151 u36 36),(R Z7796 u118 118),(R Z1072 u86 86)⟩,⟨(R u104 Z2068 104),Z5955,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u127 Z3063 127),(R Z6563 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4302 u22 22) u86 86),(R Z7187 u82 82),(R (R Z379 u24 24) u40 40)⟩,⟨Z1355,(R (R (R Z5376 u22 22) u36 36) u86 86),Z1355,Z1355⟩,⟨Z2304,(R Z6086 u110 110),Z2304,Z2304⟩,⟨(R u127 Z3251 127),Z6715,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4872,Z7353,(R u15 Z619 15)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R Z5550 u36 36) u90 90),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2536 113),(R Z6196 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3458,(R Z6826 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3724,(R Z6980 u118 118),(R u65 Z34 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z5023 u76 76),(R Z7663 u110 110),(R (R Z810 u76 76) u96 96)⟩,⟨Z1917,(R Z5785 u36 36),Z1917,Z1917⟩,⟨Z2912,Z6448,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z238 65),Z3884,(R Z7105 u118 118),(R u65 Z238 65)⟩,⟨Z1181,Z5180,Z1181,Z1181⟩,⟨Z2095,Z5992,Z2095,Z2095⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6592 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z411 1),Z4634,(R Z7230 u82 82),(R u1 Z411 1)⟩,⟨Z1392,(R (R Z5394 u22 22) u86 86),Z1392,Z1392⟩,⟨Z2356,Z6107,Z2356,Z2356⟩,⟨(R u63 Z3268 63),Z6736,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z676,(R (R Z4907 u76 76) u90 90),Z7411,Z676⟩,⟨(R Z1631 u24 24),(R Z5606 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R Z6226 u82 82) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3517,(R Z6846 u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,Z7003,(R u65 Z68 65)⟩,⟨Z935,(R Z5050 u76 76),Z7696,Z935⟩,⟨Z1944,Z5812,Z1944,Z1944⟩,⟨(R u113 Z2953 113),(R Z6488 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z284,(R Z4076 u76 76),(R Z7125 u116 116),Z284⟩,⟨Z1274,(R (R (R Z5327 u22 22) u86 86) u90 90),Z1274,Z1274⟩,⟨(R u106 Z2182 106),(R Z6022 u118 118),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3166 127),(R Z6624 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z462,(R Z4747 u76 76),(R (R Z7255 u82 82) u118 118),Z462⟩,⟨Z1452,(R Z5419 u90 90),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6138,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3320,(R Z6756 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z708,(R (R (R Z4943 u22 22) u76 76) u86 86),Z7568,Z708⟩,⟨(R u106 Z1752 106),Z5674,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6258,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3572,(R Z6884 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,(R Z7036 u118 118),(R u65 Z127 65)⟩,⟨(R u84 Z1004 84),(R (R Z5084 u22 22) u86 86),(R Z7745 u116 116),(R u84 Z1004 84)⟩,⟨(R u104 Z2004 104),Z5857,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u106 Z3005 106),Z6532,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4262 u22 22) u86 86),(R Z7159 u110 110),(R u79 Z331 79)⟩,⟨Z1299,(R (R Z5349 u22 22) u86 86),Z1299,Z1299⟩,⟨(R Z2236 u108 108),Z6051,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3224 u110 110) u118 118),(R (R Z6694 u110 110) u118 118),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4795 u22 22) u86 86),Z7322,(R u15 Z524 15)⟩,⟨Z1499,(R (R Z5511 u36 36) u90 90),Z1499,Z1499⟩,⟨(R u49 Z2516 49),Z6167,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3376,Z6792,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4970 u76 76) u90 90),(R Z7603 u118 118),(R u15 Z734 15)⟩,⟨Z1799,(R Z5728 u96 96),Z1799,Z1799⟩,⟨Z2756,Z6312,Z2756,Z2756⟩,⟨Z3618,(R Z6906 u82 82),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3672,Z6961,(R u1 Z18 1)⟩,⟨(R u15 Z760 15),(R (R Z5008 u76 76) u96 96),Z7643,(R u15 Z760 15)⟩,⟨Z1892,(R Z5763 u36 36),Z1892,Z1892⟩,⟨(R u127 Z2850 127),Z6428,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3858,(R Z7066 u118 118),(R u1 Z199 1)⟩,⟨Z1141,(R Z5156 u36 36),(R (R Z7813 u110 110) u118 118),Z1141⟩,⟨(R u104 Z2072 104),(R Z5962 u82 82),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u44 Z3083 44),Z6568,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4400 u90 90),(R (R Z7199 u82 82) u116 116),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1364,(R (R (R Z5380 u22 22) u36 36) u86 86),Z1364,Z1364⟩,⟨Z2319,(R Z6090 u116 116),Z2319,Z2319⟩,⟨(R u127 Z3255 127),Z6721,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4877,(R Z7359 u116 116),(R u15 Z631 15)⟩,⟨Z1553,(R Z5556 u90 90),Z1553,Z1553⟩,⟨Z2541,(R Z6202 u82 82),Z2541,Z2541⟩,⟨Z3465,Z6830,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3730,Z6984,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5027 u76 76),(R Z7674 u110 110),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1922,Z5792,Z1922,Z1922⟩,⟨(R u49 Z2921 49),Z6456,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z249,(R (R Z3986 u22 22) u86 86),Z7109,Z249⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z5189,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z2105 u42 42),Z5998,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3127 63),Z6598,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4692,(R (R Z7236 u82 82) u118 118),(R u1 Z426 1)⟩,⟨Z1397,(R (R Z5404 u22 22) u86 86),Z1397,Z1397⟩,⟨Z2363,Z6118,Z2363,Z2363⟩,⟨(R u63 Z3273 63),Z6742,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z688,(R Z4915 u76 76),Z7424,Z688⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5616 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6231 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3525,(R Z6859 u110 110),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,Z7010,(R u1 Z91 1)⟩,⟨(R Z941 u20 20),(R Z5054 u76 76),(R Z7708 u110 110),(R Z941 u20 20)⟩,⟨(R u104 Z1951 104),Z5816,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2965,Z6495,Z2965,Z2965⟩⟩,⟨⟨Z295,(R Z4098 u76 76),(R Z7133 u110 110),Z295⟩,⟨(R Z1286 u90 90),(R (R (R Z5331 u22 22) u86 86) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6027,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3188,(R Z6659 u110 110),Z3188,Z3188⟩⟩,⟨⟨Z480,(R Z4758 u36 36),(R (R Z7268 u82 82) u110 110),Z480⟩,⟨Z1478,Z5445,Z1478,Z1478⟩,⟨Z2454,Z6147,Z2454,Z2454⟩,⟨Z3326,(R (R Z6762 u82 82) u118 118),Z3326,Z3326⟩⟩,⟨⟨Z718,(R (R (R Z4948 u22 22) u76 76) u86 86),(R Z7575 u116 116),Z718⟩,⟨(R u106 Z1758 106),(R (R Z5708 u36 36) u96 96),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2706 49),Z6272,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3579,Z6890,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z139,Z3813,(R Z7042 u82 82),Z139⟩,⟨Z1037,(R Z5091 u96 96),(R (R Z7763 u110 110) u116 116),Z1037⟩,⟨(R u104 Z2010 104),Z5862,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3024 63),Z6538,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4270 u22 22) u86 86) u96 96),(R Z7169 u110 110),(R u79 Z343 79)⟩,⟨Z1303,(R (R Z5355 u22 22) u86 86),Z1303,Z1303⟩,⟨Z2241,Z6056,Z2241,Z2241⟩,⟨(R (R Z3228 u110 110) u118 118),(R Z6700 u110 110),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4813 u90 90),Z7331,(R u79 Z555 79)⟩,⟨Z1504,(R Z5518 u90 90),Z1504,Z1504⟩,⟨(R u49 Z2524 49),(R Z6174 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3395,Z6809,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4976 u76 76) u90 90),Z7611,(R u15 Z741 15)⟩,⟨Z1811,(R Z5740 u96 96),Z1811,Z1811⟩,⟨(R Z2775 u22 22),(R Z6335 u110 110),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3633,(R Z6911 u82 82),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3686,Z6970,(R u65 Z22 65)⟩,⟨(R u15 Z764 15),(R (R Z5012 u36 36) u76 76),(R Z7649 u116 116),(R u15 Z764 15)⟩,⟨Z1897,(R Z5775 u36 36),Z1897,Z1897⟩,⟨Z2860,(R Z6438 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z213 1),Z3868,Z7081,(R u1 Z213 1)⟩,⟨Z1155,Z5161,(R (R Z7837 u110 110) u116 116),Z1155⟩,⟨(R u104 Z2076 104),Z5968,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u44 Z3088 44),Z6578,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u88 Z393 88),Z4508,(R Z7218 u82 82),(R u88 Z393 88)⟩,⟨Z1371,(R (R Z5385 u22 22) u86 86),Z1371,Z1371⟩,⟨(R Z2342 u110 110),(R Z6095 u118 118),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3259 127),(R Z6727 u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4892,(R Z7368 u118 118),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5583 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2545 49),(R Z6211 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3491,(R Z6836 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R Z6990 u118 118),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5034 u76 76),(R Z7684 u110 110),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1930,Z5803,Z1930,Z1930⟩,⟨(R u49 Z2930 49),Z6464,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z265,(R (R (R Z4060 u22 22) u76 76) u86 86),(R Z7115 u116 116),Z265⟩,⟨Z1239,(R (R Z5315 u22 22) u86 86),Z1239,Z1239⟩,⟨(R u106 Z2112 106),Z6007,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3151 127),Z6607,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4733 u76 76),(R Z7242 u82 82),(R u65 Z441 65)⟩,⟨Z1404,(R (R Z5409 u22 22) u86 86),Z1404,Z1404⟩,⟨(R Z2370 u42 42),Z6123,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3293 127),Z6747,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z693,(R Z4919 u76 76),Z7433,Z693⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5630,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z6242,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3543,(R Z6870 u110 110),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3769,Z7015,(R u1 Z102 1)⟩,⟨(R u84 Z951 84),(R (R Z5075 u22 22) u86 86),(R (R Z7727 u110 110) u116 116),(R u84 Z951 84)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5828,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R Z2988 u42 42),(R Z6519 u110 110),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4116 u76 76),(R Z7141 u110 110),(R Z299 u86 86)⟩,⟨Z1291,(R (R (R Z5336 u22 22) u86 86) u90 90),Z1291,Z1291⟩,⟨(R u44 Z2191 44),Z6032,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3196,(R Z6664 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R Z484 u42 42),Z4767,(R (R (R Z7287 u82 82) u110 110) u116 116),(R Z484 u42 42)⟩,⟨Z1482,(R Z5467 u36 36),Z1482,Z1482⟩,⟨(R u104 Z2500 104),(R Z6156 u110 110),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3352,Z6769,Z3352,Z3352⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z4952 u76 76) u90 90),(R Z7584 u110 110),(R Z722 u110 110)⟩,⟨(R Z1786 u36 36),(R (R Z5716 u36 36) u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2719 49),(R Z6283 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3595,Z6895,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3826,(R Z7047 u82 82),(R Z162 u20 20)⟩,⟨(R Z1046 u22 22),(R Z5111 u90 90),(R Z7768 u118 118),(R Z1046 u22 22)⟩,⟨(R u104 Z2059 104),Z5871,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u127 Z3045 127),Z6548,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z353,(R (R Z4278 u22 22) u86 86),(R Z7173 u82 82),Z353⟩,⟨Z1307,(R (R (R Z5365 u22 22) u86 86) u96 96),Z1307,Z1307⟩,⟨(R u44 Z2261 44),Z6066,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3235 63),(R Z6706 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4827 u96 96),(R Z7341 u118 118),(R u44 Z569 44)⟩,⟨Z1512,(R (R (R Z5532 u36 36) u90 90) u96 96),Z1512,Z1512⟩,⟨(R u113 Z2528 113),(R Z6183 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3413,(R Z6816 u118 118),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4981 u36 36) u76 76),(R (R Z7627 u110 110) u116 116),(R u79 Z745 79)⟩,⟨Z1815,(R Z5746 u96 96),Z1815,Z1815⟩,⟨(R Z2779 u22 22),Z6348,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3641,(R Z6916 u82 82),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,Z6923,(R u1 Z5 1)⟩,⟨(R u79 Z750 79),(R Z4989 u76 76),Z7633,(R u79 Z750 79)⟩,⟨(R u104 Z1857 104),(R Z5752 u96 96),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u127 Z2834 127),Z6410,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3837,Z7053,(R (R Z167 u20 20) u36 36)⟩,⟨Z1069,(R Z5146 u96 96),(R (R Z7791 u110 110) u116 116),Z1069⟩,⟨(R u104 Z2064 104),(R Z5938 u110 110),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z3057 127),(R Z6559 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4298 u22 22) u86 86),(R (R Z7184 u82 82) u110 110),(R (R Z376 u24 24) u40 40)⟩,⟨Z1314,(R (R (R Z5372 u22 22) u86 86) u96 96),Z1314,Z1314⟩,⟨Z2295,Z6072,Z2295,Z2295⟩,⟨(R u127 Z3248 127),(R Z6712 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4868,(R Z7350 u116 116),(R u44 Z585 44)⟩,⟨(R Z1526 u22 22),(R (R Z5540 u90 90) u96 96),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2533 113),(R Z6192 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3452,Z6821,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3703,Z6976,(R u65 Z28 65)⟩,⟨(R u79 Z786 79),(R (R Z5019 u36 36) u76 76),(R Z7658 u118 118),(R u79 Z786 79)⟩,⟨Z1907,(R Z5782 u36 36),Z1907,Z1907⟩,⟨(R (R Z2885 u24 24) u40 40),Z6445,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z232 65),Z3880,Z7099,(R u65 Z232 65)⟩,⟨(R u88 Z1162 88),Z5168,(R (R Z7850 u110 110) u116 116),(R u88 Z1162 88)⟩,⟨(R u104 Z2081 104),Z5982,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6588 u110 110),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4576 u36 36),(R Z7227 u82 82),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1388,(R (R Z5391 u22 22) u86 86),Z1388,Z1388⟩,⟨Z2350,(R Z6103 u82 82),Z2350,Z2350⟩,⟨(R u63 Z3265 63),Z6732,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4900,(R (R Z7395 u116 116) u118 118),(R u79 Z659 79)⟩,⟨(R Z1628 u24 24),(R Z5603 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2550 49),(R (R Z6222 u82 82) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3500,Z6842,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3749,(R Z6999 u118 118),(R u65 Z63 65)⟩,⟨(R Z889 u22 22),(R Z5046 u76 76),(R Z7693 u110 110),(R Z889 u22 22)⟩,⟨Z1941,Z5808,Z1941,Z1941⟩,⟨(R u113 Z2946 113),(R Z6482 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4071 u76 76),Z7120,(R Z273 u22 22)⟩,⟨Z1259,(R (R Z5322 u22 22) u86 86),Z1259,Z1259⟩,⟨(R u106 Z2170 106),(R Z6018 u116 116),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3163 127),(R Z6619 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4740 u76 76) u96 96),(R Z7249 u82 82),(R u65 Z452 65)⟩,⟨(R u84 Z1429 84),(R (R Z5415 u22 22) u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6134,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,(R Z6753 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z702,(R (R (R Z4940 u22 22) u76 76) u86 86),(R (R Z7483 u110 110) u116 116),Z702⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5668 u36 36),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2668 u36 36),Z6252,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3564,(R (R Z6881 u116 116) u118 118),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,(R (R Z7032 u110 110) u118 118),(R u65 Z117 65)⟩,⟨Z969,(R (R Z5080 u22 22) u86 86),(R Z7732 u118 118),Z969⟩,⟨(R Z1999 u40 40),Z5853,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u106 Z2994 106),(R Z6527 u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4254 u22 22) u86 86),(R Z7149 u116 116),(R u15 Z318 15)⟩,⟨Z1296,(R (R (R Z5341 u22 22) u86 86) u96 96),Z1296,Z1296⟩,⟨Z2230,Z6040,Z2230,Z2230⟩,⟨Z3201,(R (R Z6690 u110 110) u116 116),Z3201,Z3201⟩⟩,⟨⟨Z512,(R (R Z4790 u22 22) u86 86),(R (R Z7292 u82 82) u118 118),Z512⟩,⟨Z1495,Z5484,Z1495,Z1495⟩,⟨(R u49 Z2512 49),(R Z6163 u118 118),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3372,Z6783,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4966 u76 76) u90 90),(R Z7594 u116 116),(R u15 Z730 15)⟩,⟨Z1796,(R Z5722 u96 96),Z1796,Z1796⟩,⟨(R u113 Z2745 113),Z6292,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3615,(R Z6901 u82 82),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3665,(R Z6943 u116 116),(R u1 Z9 1)⟩,⟨(R u79 Z757 79),(R (R Z5004 u76 76) u96 96),(R Z7640 u116 116),(R u79 Z757 79)⟩,⟨Z1874,(R Z5759 u36 36),Z1874,Z1874⟩,⟨(R u127 Z2846 127),Z6416,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z189 u76 76),Z3848,Z7059,(R Z189 u76 76)⟩,⟨(R Z1074 u86 86),(R Z5152 u36 36),(R Z7804 u110 110),(R Z1074 u86 86)⟩,⟨(R u104 Z2069 104),Z5956,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3068,(R Z6564 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4306 u22 22) u86 86),(R Z7190 u82 82),(R u88 Z382 88)⟩,⟨Z1356,(R (R (R Z5377 u22 22) u36 36) u86 86),Z1356,Z1356⟩,⟨Z2316,(R Z6087 u110 110),Z2316,Z2316⟩,⟨(R u127 Z3252 127),Z6718,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4873,Z7354,(R u15 Z621 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5551 u90 90),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2537 113),(R Z6198 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3460,(R Z6827 u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3725,Z6981,Z35⟩,⟨Z811,(R Z5024 u76 76),(R Z7664 u116 116),Z811⟩,⟨Z1918,(R Z5788 u36 36),Z1918,Z1918⟩,⟨(R u49 Z2914 49),Z6452,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3885,Z7106,(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5182,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2096,Z5994,Z2096,Z2096⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6594 u118 118),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z414 1),Z4676,(R Z7232 u82 82),(R u1 Z414 1)⟩,⟨Z1393,(R (R Z5395 u22 22) u86 86),Z1393,Z1393⟩,⟨Z2357,Z6108,Z2357,Z2357⟩,⟨(R u63 Z3270 63),Z6737,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z678,(R (R Z4910 u76 76) u96 96),Z7412,Z678⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5607 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,(R (R Z6227 u82 82) u118 118),Z2594,Z2594⟩,⟨Z3519,Z6847,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R Z7005 u110 110),(R u65 Z70 65)⟩,⟨(R Z938 u20 20),(R Z5051 u76 76),(R Z7701 u110 110),(R Z938 u20 20)⟩,⟨(R Z1946 u40 40),Z5813,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2955 113),Z6490,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z288,(R (R Z4077 u76 76) u96 96),(R Z7126 u118 118),Z288⟩,⟨(R Z1282 u90 90),(R (R (R Z5328 u22 22) u86 86) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z6023 u118 118),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨Z3175,Z6627,Z3175,Z3175⟩⟩,⟨⟨Z470,(R Z4749 u76 76),(R Z7256 u82 82),Z470⟩,⟨Z1465,(R (R Z5420 u90 90) u96 96),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6139,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3321,(R Z6758 u82 82),Z3321,Z3321⟩⟩,⟨⟨Z709,(R (R (R Z4944 u22 22) u76 76) u86 86),Z7569,Z709⟩,⟨(R u106 Z1753 106),Z5683,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6260,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3574,Z6885,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,(R Z7037 u82 82),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z5085 u22 22) u86 86),(R Z7746 u118 118),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u104 Z2006 104),Z5858,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u106 Z3008 106),Z6534,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4263 u22 22) u86 86),(R Z7160 u116 116),(R u79 Z335 79)⟩,⟨Z1300,(R (R (R Z5352 u22 22) u86 86) u96 96),Z1300,Z1300⟩,⟨(R Z2237 u108 108),Z6052,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3225 u118 118),(R (R Z6695 u110 110) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4796 u22 22) u86 86),Z7323,(R u15 Z531 15)⟩,⟨Z1500,(R Z5512 u90 90),Z1500,Z1500⟩,⟨(R u49 Z2517 49),Z6168,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3378,Z6806,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4973 u76 76) u90 90),Z7604,(R u15 Z735 15)⟩,⟨Z1800,(R Z5730 u96 96),Z1800,Z1800⟩,⟨Z2764,Z6316,Z2764,Z2764⟩,⟨Z3619,(R Z6907 u82 82),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3680,Z6962,(R u65 Z19 65)⟩,⟨(R u15 Z761 15),(R (R Z5009 u76 76) u96 96),Z7644,(R u15 Z761 15)⟩,⟨Z1893,(R Z5764 u36 36),Z1893,Z1893⟩,⟨(R u127 Z2852 127),(R Z6434 u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3860,Z7067,(R u1 Z200 1)⟩,⟨Z1142,Z5157,(R (R Z7815 u116 116) u118 118),Z1142⟩,⟨(R u104 Z2073 104),(R Z5963 u82 82),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u44 Z3085 44),Z6570,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z390,(R Z4408 u90 90),(R Z7215 u82 82),Z390⟩,⟨Z1366,(R (R (R Z5381 u22 22) u36 36) u86 86),Z1366,Z1366⟩,⟨Z2338,(R Z6091 u116 116),Z2338,Z2338⟩,⟨(R u127 Z3256 127),Z6722,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4879,(R Z7360 u118 118),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5558 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6203 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3467,Z6831,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3732,Z6986,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5028 u76 76),(R Z7676 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,Z5794,Z1923,Z1923⟩,⟨(R u49 Z2926 49),Z6458,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z256,(R (R (R Z4057 u22 22) u76 76) u86 86),Z7110,Z256⟩,⟨Z1235,Z5190,Z1235,Z1235⟩,⟨(R Z2107 u42 42),Z5999,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3128 63),Z6599,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4696,(R Z7237 u82 82),(R u65 Z434 65)⟩,⟨Z1398,(R (R Z5405 u22 22) u86 86),Z1398,Z1398⟩,⟨Z2364,Z6119,Z2364,Z2364⟩,⟨(R u63 Z3274 63),(R Z6744 u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z689,(R Z4916 u76 76),(R Z7430 u110 110),Z689⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5619,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6232 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3536,(R Z6860 u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R Z7012 u110 110),(R u1 Z92 1)⟩,⟨(R u84 Z948 84),(R Z5056 u76 76),(R Z7709 u116 116),(R u84 Z948 84)⟩,⟨(R u104 Z1954 104),Z5823,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2966,Z6496,Z2966,Z2966⟩⟩,⟨⟨(R Z296 u86 86),(R Z4100 u76 76),(R Z7134 u116 116),(R Z296 u86 86)⟩,⟨Z1287,(R (R (R Z5332 u22 22) u86 86) u90 90),Z1287,Z1287⟩,⟨(R (R u106 Z2187 106) u110 110),Z6028,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3191,(R Z6660 u110 110),Z3191,Z3191⟩⟩,⟨⟨(R Z481 u42 42),Z4759,(R (R Z7269 u82 82) u116 116),(R Z481 u42 42)⟩,⟨Z1479,(R Z5462 u96 96),Z1479,Z1479⟩,⟨(R u44 Z2466 44),Z6148,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3327,(R Z6763 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R Z719 u110 110),(R (R (R Z4949 u22 22) u76 76) u86 86),(R Z7576 u118 118),(R Z719 u110 110)⟩,⟨Z1761,(R (R Z5711 u36 36) u96 96),Z1761,Z1761⟩,⟨(R u49 Z2707 49),(R Z6278 u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3589,Z6891,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3814,(R Z7043 u82 82),Z141⟩,⟨Z1038,(R Z5092 u36 36),(R (R Z7764 u110 110) u118 118),Z1038⟩,⟨Z2029,Z5864,Z2029,Z2029⟩,⟨(R u63 Z3025 63),Z6539,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4272 u22 22) u86 86) u96 96),(R (R Z7170 u116 116) u118 118),(R u79 Z344 79)⟩,⟨Z1304,(R (R Z5362 u22 22) u86 86),Z1304,Z1304⟩,⟨(R u44 Z2248 44),Z6062,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R Z3229 u110 110) u118 118),(R (R Z6702 u116 116) u118 118),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4814 u90 90),Z7333,(R u79 Z556 79)⟩,⟨Z1506,(R Z5519 u90 90),Z1506,Z1506⟩,⟨(R u113 Z2525 113),(R Z6175 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3397,Z6812,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4977 u76 76) u90 90),(R Z7619 u110 110),(R u79 Z742 79)⟩,⟨Z1812,(R Z5741 u96 96),Z1812,Z1812⟩,⟨(R Z2776 u22 22),(R Z6336 u110 110),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3635,(R (R Z6913 u82 82) u110 110),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3688,Z6971,(R u65 Z23 65)⟩,⟨(R u15 Z765 15),(R (R Z5013 u36 36) u76 76),(R Z7650 u118 118),(R u15 Z765 15)⟩,⟨Z1899,(R Z5777 u36 36),Z1899,Z1899⟩,⟨Z2870,(R Z6439 u116 116),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z221 65),Z3873,Z7095,(R u65 Z221 65)⟩,⟨(R u88 Z1156 88),Z5162,(R (R Z7838 u110 110) u118 118),(R u88 Z1156 88)⟩,⟨(R u104 Z2077 104),Z5970,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u44 Z3091 44),Z6579,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4558 u36 36),(R (R Z7223 u82 82) u110 110),(R u104 Z394 104)⟩,⟨Z1376,(R (R Z5386 u22 22) u86 86),Z1376,Z1376⟩,⟨(R Z2343 u110 110),(R Z6096 u118 118),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3260 127),(R Z6728 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4893,Z7369,(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5598 u36 36) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),(R Z6212 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3493,(R Z6837 u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3742,Z6991,(R u1 Z43 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z5042 u76 76),(R (R Z7685 u116 116) u118 118),(R (R Z885 u20 20) u22 22)⟩,⟨Z1931,Z5804,Z1931,Z1931⟩,⟨(R u49 Z2932 49),Z6470,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z269,(R Z4061 u76 76),(R Z7116 u118 118),Z269⟩,⟨Z1241,(R (R (R Z5316 u22 22) u86 86) u96 96),Z1241,Z1241⟩,⟨(R u106 Z2113 106),Z6008,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3152 127),Z6608,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4735 u22 22) u76 76) u86 86),(R (R Z7244 u82 82) u110 110),(R u65 Z446 65)⟩,⟨Z1406,(R (R Z5411 u22 22) u86 86),Z1406,Z1406⟩,⟨(R Z2371 u42 42),Z6128,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3295 127),(R Z6748 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z694,(R Z4920 u76 76),(R Z7441 u116 116),Z694⟩,⟨Z1712,Z5641,Z1712,Z1712⟩,⟨(R u113 Z2635 113),Z6244,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3553,(R Z6872 u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3771,(R Z7023 u110 110),(R u1 Z103 1)⟩,⟨(R u84 Z952 84),(R (R Z5076 u22 22) u86 86),(R (R Z7728 u110 110) u118 118),(R u84 Z952 84)⟩,⟨Z1977,Z5829,Z1977,Z1977⟩,⟨(R Z2989 u42 42),(R Z6520 u110 110),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z300,(R Z4120 u76 76),(R Z7142 u116 116),Z300⟩,⟨Z1292,(R (R (R Z5337 u22 22) u86 86) u90 90),Z1292,Z1292⟩,⟨(R u44 Z2197 44),(R Z6034 u82 82),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3197,(R Z6667 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4784 u22 22) u86 86),(R (R (R Z7288 u82 82) u110 110) u118 118),(R Z485 u42 42)⟩,⟨Z1490,(R Z5468 u36 36),Z1490,Z1490⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6158 u116 116),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3353,(R Z6775 u110 110),Z3353,Z3353⟩⟩,⟨⟨(R Z723 u110 110),(R Z4953 u76 76),(R Z7585 u116 116),(R Z723 u110 110)⟩,⟨(R Z1787 u36 36),(R Z5717 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2738 113),(R Z6284 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3596,(R Z6897 u110 110),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3829,(R (R Z7049 u82 82) u110 110),(R Z163 u36 36)⟩,⟨(R Z1048 u22 22),(R Z5114 u90 90),(R Z7772 u110 110),(R Z1048 u22 22)⟩,⟨(R u104 Z2060 104),Z5882,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u127 Z3049 127),(R Z6554 u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z354,(R (R Z4282 u22 22) u86 86),(R Z7176 u82 82),Z354⟩,⟨Z1308,(R (R (R Z5367 u22 22) u86 86) u96 96),Z1308,Z1308⟩,⟨(R u44 (R (R Z2263 u36 36) u42 42) 44),Z6067,(R u44 (R (R Z2263 u36 36) u42 42) 44),(R u44 (R (R Z2263 u36 36) u42 42) 44)⟩,⟨(R u63 Z3237 63),(R Z6707 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4855 u96 96),Z7342,(R u44 Z574 44)⟩,⟨Z1513,(R (R Z5533 u90 90) u96 96),Z1513,Z1513⟩,⟨(R u113 Z2529 113),(R Z6184 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3417,Z6817,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z746 79),(R Z4982 u76 76),(R (R Z7628 u110 110) u118 118),(R u79 Z746 79)⟩,⟨Z1817,(R Z5747 u96 96),Z1817,Z1817⟩,⟨Z2806,Z6402,Z2806,Z2806⟩,⟨Z3642,Z6919,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R Z6929 u116 116),(R u1 Z6 1)⟩,⟨(R u79 Z751 79),(R Z4993 u76 76),Z7634,(R u79 Z751 79)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5755 u36 36),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u127 Z2837 127),Z6411,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u84 Z177 84),Z3842,Z7055,(R u84 Z177 84)⟩,⟨(R Z1070 u86 86),(R Z5148 u36 36),(R (R Z7792 u110 110) u118 118),(R Z1070 u86 86)⟩,⟨(R u104 Z2065 104),Z5950,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z3061 127),(R Z6560 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4299 u22 22) u86 86),(R (R Z7185 u82 82) u116 116),(R (R Z377 u24 24) u40 40)⟩,⟨Z1341,(R (R (R Z5373 u22 22) u36 36) u86 86),Z1341,Z1341⟩,⟨Z2300,Z6079,Z2300,Z2300⟩,⟨(R u127 Z3249 127),Z6713,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z586,Z4870,(R Z7351 u118 118),Z586⟩,⟨Z1536,(R (R Z5545 u36 36) u90 90),Z1536,Z1536⟩,⟨(R u113 Z2534 113),(R Z6194 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3455,Z6823,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3704,(R Z6978 u110 110),(R u65 Z29 65)⟩,⟨(R u79 Z788 79),(R (R Z5020 u36 36) u76 76),Z7659,(R u79 Z788 79)⟩,⟨Z1911,(R Z5783 u36 36),Z1911,Z1911⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6446,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z233 65),Z3881,(R Z7103 u110 110),(R u65 Z233 65)⟩,⟨(R u88 Z1165 88),Z5178,(R (R Z7851 u110 110) u118 118),(R u88 Z1165 88)⟩,⟨(R u104 Z2082 104),Z5990,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R Z3119 u116 116),(R Z6590 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z406,(R Z4578 u36 36),(R Z7228 u82 82),Z406⟩,⟨Z1389,(R (R Z5392 u22 22) u86 86),Z1389,Z1389⟩,⟨Z2351,(R Z6104 u82 82),Z2351,Z2351⟩,⟨(R u63 Z3266 63),Z6733,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4905 u22 22) u76 76) u86 86),(R Z7396 u116 116),(R u79 Z660 79)⟩,⟨Z1629,(R Z5604 u96 96),Z1629,Z1629⟩,⟨(R u49 Z2551 49),(R (R Z6223 u82 82) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3505,(R Z6844 u110 110),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,Z7000,(R u65 Z65 65)⟩,⟨Z917,(R Z5047 u76 76),(R Z7694 u116 116),Z917⟩,⟨Z1942,Z5809,Z1942,Z1942⟩,⟨(R u113 Z2947 113),(R Z6484 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z275,(R Z4072 u76 76),Z7122,Z275⟩,⟨Z1260,(R (R Z5323 u22 22) u86 86),Z1260,Z1260⟩,⟨(R u106 Z2171 106),(R Z6019 u116 116),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3164 127),(R Z6620 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z459,(R Z4742 u76 76),(R (R Z7253 u82 82) u110 110),Z459⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5416 u22 22) u86 86),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6135,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,(R Z6754 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z703,(R (R (R (R Z4941 u22 22) u76 76) u86 86) u96 96),(R Z7487 u116 116),Z703⟩,⟨(R Z1737 u42 42),(R Z5670 u36 36),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2669 u20 20),Z6254,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3566,(R Z6882 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3795,(R (R Z7034 u116 116) u118 118),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5082 u22 22) u86 86),(R Z7738 u116 116),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2001 u40 40),Z5855,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z2997 106),(R Z6528 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4258 u22 22) u86 86) u90 90),(R Z7150 u118 118),(R u15 Z320 15)⟩,⟨Z1297,(R (R (R Z5342 u22 22) u36 36) u86 86),Z1297,Z1297⟩,⟨Z2231,Z6042,Z2231,Z2231⟩,⟨Z3210,(R (R Z6691 u110 110) u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4791 u22 22) u86 86),Z7297,(R u15 Z518 15)⟩,⟨Z1496,(R Z5509 u90 90),Z1496,Z1496⟩,⟨(R u49 Z2514 49),(R Z6164 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3373,Z6787,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4968 u76 76) u90 90) u96 96),Z7596,(R u15 Z731 15)⟩,⟨Z1797,(R Z5723 u96 96),Z1797,Z1797⟩,⟨(R Z2750 u118 118),Z6310,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3616,(R Z6904 u82 82),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3666,Z6959,(R u1 Z12 1)⟩,⟨Z758,(R (R Z5006 u76 76) u96 96),(R Z7641 u118 118),Z758⟩,⟨Z1885,(R Z5760 u36 36),Z1885,Z1885⟩,⟨(R u127 Z2847 127),Z6418,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z194,Z3849,(R Z7064 u110 110),Z194⟩,⟨Z1075,(R Z5153 u36 36),(R Z7805 u116 116),Z1075⟩,⟨(R u104 Z2070 104),Z5958,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3071,Z6566,Z3071,Z3071⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4308 u22 22) u86 86),(R Z7192 u82 82),(R u104 Z383 104)⟩,⟨Z1361,(R (R (R Z5378 u22 22) u36 36) u86 86),Z1361,Z1361⟩,⟨Z2317,(R Z6088 u110 110),Z2317,Z2317⟩,⟨(R u127 Z3253 127),Z6719,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4874,Z7356,(R u15 Z622 15)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5553 u90 90),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2538 113),(R Z6199 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3462,Z6828,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3726,Z6982,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5025 u76 76),(R Z7665 u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1919,Z5790,Z1919,Z1919⟩,⟨(R u49 Z2917 49),Z6453,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z244,Z3886,Z7107,Z244⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5183,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2099,Z5995,Z2099,Z2099⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6595 u118 118),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z415 1),Z4680,(R (R Z7234 u82 82) u110 110),(R u1 Z415 1)⟩,⟨Z1394,(R (R Z5396 u22 22) u86 86),Z1394,Z1394⟩,⟨Z2358,Z6111,Z2358,Z2358⟩,⟨(R u63 Z3271 63),Z6738,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z682,(R (R Z4911 u36 36) u76 76),(R Z7420 u116 116),Z682⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5613 u36 36),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2595 49),(R (R Z6228 u82 82) u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3521,(R Z6852 u110 110),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3761,(R Z7006 u116 116),(R Z87 u82 82)⟩,⟨(R Z939 u20 20),(R Z5052 u76 76),(R Z7702 u116 116),(R Z939 u20 20)⟩,⟨(R Z1948 u40 40),Z5814,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2956 113),Z6492,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z291,(R (R Z4081 u36 36) u76 76),Z7127,Z291⟩,⟨(R Z1283 u90 90),(R (R (R (R Z5329 u22 22) u86 86) u90 90) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R Z6024 u118 118),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨Z3177,Z6628,Z3177,Z3177⟩⟩,⟨⟨Z471,(R (R Z4752 u22 22) u86 86),(R (R Z7263 u82 82) u118 118),Z471⟩,⟨Z1470,(R Z5432 u96 96),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6140,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,(R (R Z6760 u82 82) u110 110),Z3324,Z3324⟩⟩,⟨⟨Z711,(R (R (R Z4946 u22 22) u76 76) u86 86),Z7570,Z711⟩,⟨(R u106 Z1755 106),Z5701,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6262,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3575,Z6888,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,(R Z7040 u82 82),(R u65 Z129 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R Z5086 u22 22) u86 86),Z7747,(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨(R u104 Z2007 104),Z5859,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z3013 u90 90),Z6535,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4266 u22 22) u86 86),(R (R Z7167 u110 110) u116 116),(R u79 Z340 79)⟩,⟨Z1301,(R (R (R Z5353 u22 22) u36 36) u86 86),Z1301,Z1301⟩,⟨(R Z2238 u108 108),Z6054,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3226 u110 110),(R (R Z6696 u110 110) u118 118),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4797 u22 22) u86 86),(R Z7329 u116 116),(R u79 Z550 79)⟩,⟨Z1501,(R Z5515 u90 90),Z1501,Z1501⟩,⟨(R u49 Z2518 49),(R Z6170 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3380,Z6807,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4974 u76 76) u90 90),(R Z7608 u110 110),(R u15 Z737 15)⟩,⟨Z1801,(R Z5738 u96 96),Z1801,Z1801⟩,⟨Z2765,Z6318,Z2765,Z2765⟩,⟨Z3620,(R Z6908 u82 82),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3682,(R Z6968 u116 116),(R u65 Z20 65)⟩,⟨(R u15 Z762 15),(R (R Z5010 u76 76) u96 96),Z7646,(R u15 Z762 15)⟩,⟨Z1894,(R Z5766 u36 36),Z1894,Z1894⟩,⟨Z2855,(R Z6435 u110 110),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z201 1),Z3861,Z7070,(R u1 Z201 1)⟩,⟨(R Z1153 u24 24),Z5159,(R Z7816 u116 116),(R Z1153 u24 24)⟩,⟨(R u104 Z2074 104),(R Z5964 u82 82),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3086,Z6571,Z3086,Z3086⟩⟩,⟨⟨(R u88 Z391 88),Z4464,(R Z7216 u82 82),(R u88 Z391 88)⟩,⟨Z1369,(R (R Z5382 u22 22) u86 86),Z1369,Z1369⟩,⟨Z2339,(R Z6092 u116 116),Z2339,Z2339⟩,⟨(R u127 Z3257 127),Z6723,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4890,Z7361,(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5562 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6204 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3488,Z6833,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R Z6988 u110 110),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5030 u76 76),(R (R Z7682 u110 110) u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1924,Z5795,Z1924,Z1924⟩,⟨(R u49 Z2927 49),Z6459,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z260,(R (R (R Z4058 u22 22) u76 76) u86 86),Z7112,Z260⟩,⟨Z1236,(R (R (R Z5313 u22 22) u86 86) u90 90),Z1236,Z1236⟩,⟨(R Z2108 u42 42),Z6000,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3136 63),Z6600,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4716,(R Z7238 u82 82),(R u65 Z437 65)⟩,⟨Z1400,(R (R Z5406 u22 22) u86 86),Z1400,Z1400⟩,⟨Z2368,Z6120,Z2368,Z2368⟩,⟨(R u127 Z3291 127),(R Z6745 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z690,(R Z4917 u76 76),(R Z7431 u116 116),Z690⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5623,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),Z6234,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3540,(R Z6861 u118 118),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,(R Z7013 u116 116),(R u1 Z100 1)⟩,⟨(R u84 Z949 84),(R (R Z5073 u22 22) u86 86),(R Z7710 u118 118),(R u84 Z949 84)⟩,⟨Z1957,Z5824,Z1957,Z1957⟩,⟨Z2978,Z6511,Z2978,Z2978⟩⟩,⟨⟨(R Z297 u86 86),(R Z4104 u76 76),(R Z7135 u118 118),(R Z297 u86 86)⟩,⟨Z1289,(R (R (R Z5334 u22 22) u86 86) u90 90),Z1289,Z1289⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z6030,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨Z3194,(R Z6662 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R Z482 u42 42),Z4763,(R (R Z7270 u82 82) u118 118),(R Z482 u42 42)⟩,⟨Z1480,(R Z5464 u36 36),Z1480,Z1480⟩,⟨(R u44 Z2467 44),(R Z6154 u110 110),(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3328,Z6766,Z3328,Z3328⟩⟩,⟨⟨(R Z720 u110 110),(R (R (R Z4950 u22 22) u76 76) u86 86),Z7577,(R Z720 u110 110)⟩,⟨Z1765,(R (R Z5713 u36 36) u96 96),Z1765,Z1765⟩,⟨(R u49 Z2712 49),(R Z6280 u110 110),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3591,Z6892,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z146,Z3817,(R Z7044 u82 82),Z146⟩,⟨(R Z1044 u22 22),(R (R Z5104 u90 90) u96 96),(R (R Z7766 u116 116) u118 118),(R Z1044 u22 22)⟩,⟨(R u104 Z2057 104),Z5865,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u63 Z3031 63),Z6540,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4274 u22 22) u36 36) u86 86),(R Z7171 u116 116),(R u79 Z346 79)⟩,⟨Z1305,(R (R (R (R Z5363 u22 22) u36 36) u86 86) u96 96),Z1305,Z1305⟩,⟨(R u44 Z2249 44),Z6063,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3232 63),(R (R Z6703 u116 116) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4815 u90 90) u96 96),Z7335,(R u79 Z557 79)⟩,⟨Z1507,(R (R Z5521 u90 90) u96 96),Z1507,Z1507⟩,⟨(R u113 Z2526 113),(R Z6176 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3399,(R Z6814 u110 110),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4978 u76 76) u90 90),(R Z7620 u116 116),(R u79 Z743 79)⟩,⟨Z1813,(R Z5742 u96 96),Z1813,Z1813⟩,⟨(R Z2777 u22 22),(R Z6338 u116 116),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3637,(R (R Z6914 u82 82) u116 116),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3697,Z6972,(R u65 Z24 65)⟩,⟨(R u15 Z766 15),(R (R Z5015 u36 36) u76 76),Z7651,(R u15 Z766 15)⟩,⟨Z1900,(R Z5778 u36 36),Z1900,Z1900⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6440 u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z225 65),Z3874,Z7096,(R u65 Z225 65)⟩,⟨(R u88 Z1158 88),Z5163,(R (R Z7840 u116 116) u118 118),(R u88 Z1158 88)⟩,⟨(R u104 Z2078 104),Z5978,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3093,Z6580,Z3093,Z3093⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4566 u36 36),(R (R Z7224 u82 82) u116 116),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1381,(R (R Z5387 u22 22) u86 86),Z1381,Z1381⟩,⟨(R Z2344 u110 110),Z6099,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3262 127),(R Z6729 u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4894,Z7376,(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5599 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),(R (R Z6218 u82 82) u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3495,Z6838,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3745,Z6993,(R u1 Z44 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R Z5043 u76 76),(R Z7686 u116 116),(R (R Z886 u20 20) u22 22)⟩,⟨Z1932,Z5805,Z1932,Z1932⟩,⟨Z2935,Z6472,Z2935,Z2935⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4068 u76 76) u90 90),Z7117,(R Z270 u22 22)⟩,⟨Z1242,(R (R (R Z5317 u22 22) u36 36) u86 86),Z1242,Z1242⟩,⟨(R u106 Z2115 106),(R Z6014 u110 110),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3153 127),(R Z6615 u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4736 u76 76),(R (R Z7245 u82 82) u116 116),(R u65 Z447 65)⟩,⟨Z1407,(R (R Z5412 u22 22) u86 86),Z1407,Z1407⟩,⟨(R Z2374 u42 42),Z6130,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u127 Z3296 127),(R Z6749 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z695,(R (R (R Z4937 u22 22) u76 76) u86 86),Z7444,Z695⟩,⟨(R (R Z1733 u36 36) u42 42),Z5648,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u113 Z2636 113),Z6246,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3560,(R (R Z6878 u110 110) u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,(R Z7024 u116 116),(R u1 Z104 1)⟩,⟨(R u84 Z953 84),(R (R (R Z5077 u22 22) u86 86) u96 96),(R Z7729 u110 110),(R u84 Z953 84)⟩,⟨Z1989,Z5831,Z1989,Z1989⟩,⟨(R Z2990 u42 42),(R Z6521 u116 116),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4125 u22 22) u86 86),(R Z7143 u118 118),(R u15 Z308 15)⟩,⟨Z1293,(R (R (R Z5338 u22 22) u86 86) u90 90),Z1293,Z1293⟩,⟨(R u44 Z2198 44),(R Z6035 u82 82),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3198,(R Z6668 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u106 Z492 106),(R (R (R Z4785 u22 22) u86 86) u90 90),(R (R Z7289 u82 82) u110 110),(R u106 Z492 106)⟩,⟨Z1491,(R Z5469 u36 36),Z1491,Z1491⟩,⟨(R u49 Z2509 49),(R Z6159 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3355,(R Z6777 u118 118),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4955 u76 76) u96 96),(R Z7586 u118 118),(R u15 Z726 15)⟩,⟨(R Z1788 u36 36),(R Z5719 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2739 113),(R Z6288 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3602,(R Z6898 u116 116),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3830,(R (R Z7050 u82 82) u116 116),(R (R Z164 u20 20) u36 36)⟩,⟨Z1063,Z5137,(R Z7773 u116 116),Z1063⟩,⟨(R u104 Z2061 104),(R Z5887 u82 82),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z3050 127),(R Z6555 u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z364,(R (R Z4290 u22 22) u86 86),(R Z7177 u82 82),Z364⟩,⟨Z1310,(R (R (R Z5369 u22 22) u86 86) u96 96),Z1310,Z1310⟩,⟨(R u44 (R (R Z2264 u36 36) u42 42) 44),Z6068,(R u44 (R (R Z2264 u36 36) u42 42) 44),(R u44 (R (R Z2264 u36 36) u42 42) 44)⟩,⟨(R u63 Z3238 63),(R Z6708 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z579,(R Z4857 u96 96),Z7343,Z579⟩,⟨Z1516,(R (R Z5536 u90 90) u96 96),Z1516,Z1516⟩,⟨(R u113 Z2530 113),(R Z6186 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3418,Z6818,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z747 79),(R Z4983 u76 76),(R Z7629 u110 110),(R u79 Z747 79)⟩,⟨(R u104 Z1845 104),(R Z5748 u96 96),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2814 63),Z6404,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3644,Z6920,Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36092 ok36092)
