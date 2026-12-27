import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s37383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 9003001990056021557284) (lf 57349)) (node (lf 1008894837687255184) (lf 7895981161854204739600) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 12322920488879339913230) (lf 9298122878036193493036) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 140753663541484) (lf 6980100164) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11476885643) (lf 123158389325859) (lf 909828284765225016) (lf 11476885643)) (node (lf 12349415588) (lf 774702702281457688) (lf 12349415588) (lf 12349415588)) (node (lf 1794139) (lf 1116994970222952506) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259417144) (lf 11408850952) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161240211) (lf 107213926858796) (lf 1098999263142838342) (lf 14161240211)) (node (lf 1089973376418857106) (lf 8264916049926136627228) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 778319) (lf 101161445556232) (lf 778319) (lf 778319)) (node (lf 2056431) (lf 765688909446594572) (lf 2056431) (lf 2056431))) (node (node (lf 14698111123) (lf 1008919572671741987) (lf 14698111123) (lf 14698111123)) (node (lf 1414162721943142426) (lf 1008898681950797864) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 13282196226605860028456) (lf 945846088077295652) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326245) (lf 9932668948) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1204359) (lf 3490145) (lf 9002920926362240368678) (lf 1204359)) (node (lf 125905692598437) (lf 819734302656217104) (lf 125905692598437) (lf 125905692598437)) (node (lf 63227757764691) (lf 102260219002932) (lf 63227757764691) (lf 63227757764691)) (node (lf 2007157) (lf 1004423676739420234) (lf 2007157) (lf 2007157))) (node (node (lf 95118293049483) (lf 1116999919636250640) (lf 1098979471933636664) (lf 95118293049483)) (node (lf 7315234859) (lf 1116976278525083672) (lf 7315234859) (lf 7315234859)) (node (lf 120410684874907) (lf 1080981565829988428) (lf 120410684874907) (lf 120410684874907)) (node (lf 114248065300118170422165562) (lf 101162049536008) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 85772108734610) (lf 107214866432052) (lf 85772108734610) (lf 85772108734610)) (node (lf 1499191) (lf 981870486714155036) (lf 1499191) (lf 1499191)) (node (lf 876645) (lf 738667311078342668) (lf 876645) (lf 876645)) (node (lf 1056865) (lf 115458116829196) (lf 1056865) (lf 1056865))) (node (node (lf 121506572230797) (lf 1135024766928781398) (lf 121506572230797) (lf 121506572230797)) (node (lf 614467) (lf 8855446054063609479208) (lf 614467) (lf 614467)) (node (lf 16846250155) (lf 122606955561002) (lf 16846250155) (lf 16846250155)) (node (lf 3391797) (lf 1098959680724058132) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630618117) (lf 3342701) (lf 1062942977796112426) (lf 4630618117)) (node (lf 12282290311) (lf 1134986279256686608) (lf 12282290311) (lf 12282290311)) (node (lf 1089990970752647314) (lf 1008926169741606964) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104933028083) (lf 1099008066416705644) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956871) (lf 1116982327987077144) (lf 129755928952906) (lf 9731956871)) (node (lf 129753983254668) (lf 8265069170114444247064) (lf 129753983254668) (lf 129753983254668)) (node (lf 68725718605901) (lf 9150593980134220103758) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020102025499227619436) (lf 134148203773960) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14429642899) (lf 107214598209590) (lf 14429642899) (lf 14429642899)) (node (lf 1107986675685179542) (lf 9298167905236374257692) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1990851) (lf 76972794044428) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 8117513225325939146764) (lf 3178761) (lf 3178761))) (node (node (lf 221199) (lf 6862873421732043227152) (lf 221199) (lf 221199)) (node (lf 50033081294923) (lf 1135001672419278892) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507057873069) (lf 122607895085112) (lf 132507057873069) (lf 132507057873069)) (node (lf 3506497) (lf 93469494558756) (lf 3506497) (lf 3506497)))) (node (node (node (lf 22541666230281) (lf 3244411) (lf 9003074055346641010738) (lf 22541666230281)) (node (lf 3825541157) (lf 9298275985030361579536) (lf 3825541157) (lf 3825541157)) (node (lf 12618104422856248672278) (lf 1135007169977614390) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130775) (lf 945837291111350280) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805715085) (lf 1135014318951071772) (lf 990902974870536260) (lf 10805715085)) (node (lf 925713) (lf 6715371533333206204444) (lf 925713) (lf 925713)) (node (lf 105181121531399715726917660) (lf 9150666042126304673878) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1153060609204256988) (lf 6272631652368769122316) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 12416393367) (lf 113262784528460) (lf 12416393367) (lf 12416393367)) (node (lf 3825541145) (lf 92364614303784) (lf 3825541145) (lf 3825541145)) (node (lf 16443547813) (lf 945837291984273428) (lf 16443547813) (lf 16443547813)) (node (lf 3424537) (lf 93468420816916) (lf 3424537) (lf 3424537))) (node (node (lf 2214830105) (lf 756683905725431824) (lf 2214830105) (lf 2214830105)) (node (lf 8634058124478159274122) (lf 1008900880974053420) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960527) (lf 14764728412) (lf 7449960527) (lf 7449960527)) (node (lf 3195211) (lf 120957285662756) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 90119) (lf 3391835) (lf 93469628776486) (lf 90119)) (node (lf 417827) (lf 9297933711458680799248) (lf 417827) (lf 417827)) (node (lf 1843407) (lf 9150593961442522431532) (lf 1843407) (lf 1843407)) (node (lf 8255332435) (lf 111057050353734) (lf 8255332435) (lf 8255332435))) (node (node (lf 24740957921293) (lf 878296495001272336) (lf 1098979471933358136) (lf 24740957921293)) (node (lf 10994736873683535806474) (lf 774702704428941336) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 50033349713947) (lf 113255335444556) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130745) (lf 990885382684229640) (lf 16712130745) (lf 16712130745))) (node (node (lf 46730922074131) (lf 878304193461829676) (lf 8707854105766852788298) (lf 46730922074131)) (node (lf 64325255864371) (lf 85767007666204) (lf 64325255864371) (lf 64325255864371)) (node (lf 1827023) (lf 14965833736) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 101164465455116) (lf 1958111) (lf 1958111))) (node (node (lf 8043618171440365453450) (lf 1135020368882270286) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 927833887852838952) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315742795) (lf 90166933577764) (lf 7315742795) (lf 7315742795)) (node (lf 3309863) (lf 120956211920916) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3195235) (lf 828755794488393770) (lf 1335435)) (node (lf 8412490009117514285188) (lf 9297978747454954586128) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 63227757748243) (lf 117653516156980) (lf 63227757748243) (lf 63227757748243)) (node (lf 68727597867093) (lf 1099000918181838922) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 95118293049477) (lf 774708756306296856) (lf 14093533252) (lf 95118293049477)) (node (lf 7315234853) (lf 8855256894083166552088) (lf 7315234853) (lf 7315234853)) (node (lf 8191345281055680184474) (lf 1135026961187029068) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980598971) (lf 573448) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237015) (lf 117660831105076) (lf 1237015) (lf 1237015)) (node (lf 11437512781245968597014) (lf 1134992876326453276) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 942187) (lf 828739303625916428) (lf 942187) (lf 942187)) (node (lf 17249018097) (lf 134149814779916) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506572181645) (lf 1135026965952036954) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042086981) (lf 9298239969427482083368) (lf 55531042086981) (lf 55531042086981)) (node (lf 68726792478797) (lf 1099000916034355242) (lf 68726792478797) (lf 68726792478797)) (node (lf 3408183) (lf 9002920916466635718676) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3277173) (lf 1062942977796407338) (lf 10000375941)) (node (lf 8486322021408760414342) (lf 1080943082922999824) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132995624981) (lf 1117015860944044084) (lf 51132995624981) (lf 51132995624981)) (node (lf 138555110105330) (lf 828739301008310280) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 13892706443) (lf 774708756574732316) (lf 129756465823826) (lf 13892706443)) (node (lf 16040386703) (lf 1080947480969510936) (lf 16040386703) (lf 16040386703)) (node (lf 68725987057749) (lf 1080983764853276756) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067245805) (lf 990907372917112840) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 7896026202252887867526) (lf 1080971125167358006) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772813337) (lf 774711499985092648) (lf 31339772813337) (lf 31339772813337)) (node (lf 7315726437) (lf 738671709124853780) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 9003001976861882023948) (lf 3326217) (lf 3326217))) (node (node (lf 1319067) (lf 8855121781696298680336) (lf 1319067) (lf 1319067)) (node (lf 58829979639883) (lf 7896026213243641315372) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091565) (lf 1004423675531460664) (lf 139104396091565) (lf 139104396091565)) (node (lf 3195205) (lf 801730900605157412) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740061028098951421956) (lf 3441021) (lf 115461069619256) (lf 9740061028098951421956)) (node (lf 57728185999397) (lf 702645110390882328) (lf 57728185999397) (lf 57728185999397)) (node (lf 1108007568553951382) (lf 1116992771199762486) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781975) (lf 801730896981164040) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570207763) (lf 837761900606865448) (lf 990907372917112900) (lf 5570207763)) (node (lf 32439150206995) (lf 8264898035527627112476) (lf 32439150206995) (lf 32439150206995)) (node (lf 139103053766813) (lf 9298167939321234718810) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007735) (lf 7453223273088327909388) (lf 1007735) (lf 1007735))) (node (node (lf 12416458905) (lf 119857706909772) (lf 12416458905) (lf 12416458905)) (node (lf 136901614297257) (lf 1134999473396023336) (lf 136901614297257) (lf 136901614297257)) (node (lf 7047274567) (lf 81370840555540) (lf 7047274567) (lf 7047274567)) (node (lf 3440925) (lf 7748434233061047418900) (lf 3440925) (lf 3440925))) (node (node (lf 2214797329) (lf 756683907872915472) (lf 2214797329) (lf 2214797329)) (node (lf 59929625469003) (lf 7896134299634698403884) (lf 59929625469003) (lf 59929625469003)) (node (lf 1974511) (lf 15838576735) (lf 1974511) (lf 1974511)) (node (lf 3359055) (lf 909817289648930852) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 548875) (lf 3178845) (lf 8117396146029278461990) (lf 548875)) (node (lf 1466531) (lf 79170474770448) (lf 1466531) (lf 1466531)) (node (lf 15101190289) (lf 9298276000423524368428) (lf 15101190289) (lf 15101190289)) (node (lf 16443662547) (lf 120952655151174) (lf 16443662547) (lf 16443662547))) (node (node (lf 42334217805837) (lf 107212048007184) (lf 8707773031077955321912) (lf 42334217805837)) (node (lf 15772000427) (lf 8855211858086892765208) (lf 15772000427) (lf 15772000427)) (node (lf 104576584825608357357895706) (lf 1080977167783411788) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018041) (lf 97863514603528) (lf 17249018041) (lf 17249018041))) (node (node (lf 46732801187861) (lf 1008913530458210348) (lf 990907373722501202) (lf 46732801187861)) (node (lf 31339638464533) (lf 1116978477548339228) (lf 31339638464533) (lf 31339638464533)) (node (lf 12987084341976450695200) (lf 120952655151112) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067569) (lf 7748461250260765179916) (lf 8658067569) (lf 8658067569))) (node (node (lf 10477894764999764770828) (lf 123158389325908) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 137451504287914) (lf 981877083783987240) (lf 137451504287914) (lf 137451504287914)) (node (lf 7181262891) (lf 91265841004582) (lf 7181262891) (lf 7181262891)) (node (lf 3244331) (lf 81368558632980) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 11409080362) (lf 7158066364012550996100)) (node (lf 10847144912192706764834) (lf 9297996761853464100880) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 102158438020456222074355730) (lf 136347495530548) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528305913909) (lf 1062964968028889170) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 774704907479523466) (lf 878304192119652376) (lf 16375513156) (lf 774704907479523466)) (node (lf 130303739125925) (lf 927825091357147160) (lf 130303739125925) (lf 130303739125925)) (node (lf 1810525) (lf 1117024657037197388) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 851976) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838659603) (lf 131954482479156) (lf 5838659603) (lf 5838659603)) (node (lf 135802102669491) (lf 1008892084881096732) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990885) (lf 76972189843468) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 76972793823244) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489084556) (lf 1117024662070427760) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 97926681115943859833552900) (lf 94563100688428) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68726792233005) (lf 1004413779524010034) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359035) (lf 990873288862040084) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3375481) (lf 120958225186866) (lf 1105927)) (node (lf 22542605918217) (lf 8855401004873196158992) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327672045637) (lf 1135043453861691444) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023543) (lf 990868890009567240) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 107212853313564) (lf 134155183489116) (lf 1187857)) (node (lf 15973269646) (lf 8855446045267516456984) (lf 15973269646) (lf 15973269646)) (node (lf 68725987057693) (lf 1117015860944044116) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719069) (lf 1098999263142838280) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 31337759285257) (lf 927848738104918074) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120639543) (lf 8043555127638289121320) (lf 8120639543) (lf 8120639543)) (node (lf 7852630117) (lf 1004403881905946644) (lf 7852630117) (lf 7852630117)) (node (lf 3326221) (lf 90169885884436) (lf 3326221) (lf 3326221))) (node (node (lf 1269911) (lf 6346382602065745772560) (lf 1269911) (lf 1269911)) (node (lf 99740291179273090748661770) (lf 9297978762848117375020) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080994218402152620) (lf 778308) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3342661) (lf 7453313358275015016484) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2885902347) (lf 3383707) (lf 134152767569976) (lf 2885902347)) (node (lf 7046766601) (lf 6346436649659320827928) (lf 7046766601) (lf 7046766601)) (node (lf 2040023) (lf 9150593966940080570422) (lf 2040023) (lf 2040023)) (node (lf 2039929) (lf 990882084149297160) (lf 2039929) (lf 2039929))) (node (node (lf 82814444134824463330082835) (lf 107213658685480) (lf 1062970465587003460) (lf 82814444134824463330082835)) (node (lf 92487031319405306755432466) (lf 774704901304713244) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1135030266232520860) (lf 9298276037806919712880) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 974943) (lf 6789149493632830849036) (lf 974943) (lf 974943))) (node (node (lf 6107144219) (lf 131954482479180) (lf 6107144219) (lf 6107144219)) (node (lf 136351858475176) (lf 8855256902879259574312) (lf 136351858475176) (lf 136351858475176)) (node (lf 16577781927) (lf 1004393987374891044) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 828743699860488212) (lf 3440927) (lf 3440927))) (node (node (lf 6509830161) (lf 8855193839290336739344) (lf 6509830161) (lf 6509830161)) (node (lf 51132458639373) (lf 963864884029325356) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958119) (lf 6375915588) (lf 1958119) (lf 1958119)) (node (lf 3539279) (lf 1062939679261229092) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 111061815083046) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 1080943082922737680) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16175079569) (lf 1080963973643681844) (lf 16175079569) (lf 16175079569)) (node (lf 16846315731) (lf 134155384815686) (lf 16846315731) (lf 16846315731))) (node (node (lf 81000834017453136196747268) (lf 981891930814890000) (lf 990893080071340088) (lf 81000834017453136196747268)) (node (lf 8633913990596238000266) (lf 83567984410648) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 138003542139083) (lf 131948912214092) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615707) (lf 101159767834632) (lf 8389615707) (lf 8389615707))) (node (node (lf 86321931657363) (lf 1080971124496269356) (lf 1098999263142936668) (lf 86321931657363)) (node (lf 11363446580124630417428) (lf 837755297698627612) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 17248821469) (lf 129757338238984) (lf 17248821469) (lf 17248821469)) (node (lf 8658034785) (lf 9002839847275296391180) (lf 8658034785) (lf 8658034785))) (node (node (lf 10478164980977407000588) (lf 981902379597906006) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175930450837536) (lf 1134999473396285480) (lf 175930450837536) (lf 175930450837536)) (node (lf 15906726059) (lf 1099000915765919782) (lf 15906726059) (lf 15906726059)) (node (lf 3244337) (lf 81370840334356) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483101701) (lf 3342697) (lf 11409358890) (lf 2483101701)) (node (lf 11342766215) (lf 981863889644388368) (lf 11342766215) (lf 11342766215)) (node (lf 133605361344659) (lf 131948912214068) (lf 133605361344659) (lf 133605361344659)) (node (lf 112434676557187077582258228) (lf 1062970465587028060) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 5301739535) (lf 107212584943640) (lf 16375513158) (lf 5301739535)) (node (lf 129753983303844) (lf 1008889885857775640) (lf 129753983303844) (lf 129753983303844)) (node (lf 53332555816989) (lf 8043744299713359953998) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926889558125) (lf 115454224400392) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10268893319) (lf 878304194132918326) (lf 10268893319) (lf 10268893319)) (node (lf 135801968418983) (lf 8265123215508996046876) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990887) (lf 1004413776973873164) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 8117477196528920117260) (lf 3293443) (lf 3293443))) (node (node (lf 270359) (lf 6198790635077291409424) (lf 270359) (lf 270359)) (node (lf 12027664488512300269574) (lf 981879282806980652) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 110016824881924623630434348) (lf 1062972119552196658) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3350935) (lf 9003074038853966594068) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3506553) (lf 97861233049650) (lf 4765048839)) (node (lf 7046766631) (lf 8855446040869469945872) (lf 7046766631) (lf 7046766631)) (node (lf 12544308438262509879316) (lf 981884780365316150) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121147447) (lf 801722100888010760) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143082815497) (lf 981891931620196380) (lf 111055641034820) (lf 18143082815497)) (node (lf 925741) (lf 9298239960631389061144) (lf 925741) (lf 925741)) (node (lf 68725718491165) (lf 1135043453861691476) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153060609606975724) (lf 81373255860236) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10330428900450345598984) (lf 1080971125435793466) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3825639449) (lf 9297933724652820332584) (lf 3825639449) (lf 3825639449)) (node (lf 7852564517) (lf 81370236370964) (lf 7852564517) (lf 7852564517)) (node (lf 3277077) (lf 738671709728833556) (lf 3277077) (lf 3277077))) (node (node (lf 1826967) (lf 8264843985735028801552) (lf 1826967) (lf 1826967)) (node (lf 1053962173398212802) (lf 927836086473424940) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 13556768842) (lf 1957999) (lf 1957999)) (node (lf 3260743) (lf 11006410788) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11476770955) (lf 3506559) (lf 990893079265837112) (lf 11476770955)) (node (lf 101166412513444) (lf 756688305919426584) (lf 101166412513444) (lf 101166412513444)) (node (lf 1843353) (lf 102260219150394) (lf 1843353) (lf 1843353)) (node (lf 13872528070710259515496) (lf 11140382728) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14161191059) (lf 1080956280485314600) (lf 1099008059235991620) (lf 14161191059)) (node (lf 133603213598867) (lf 7600833263271384809500) (lf 133603213598867) (lf 133603213598867)) (node (lf 1826911) (lf 122605478772744) (lf 1826911) (lf 1826911)) (node (lf 2105591) (lf 6789167508031340363788) (lf 2105591) (lf 2105591))) (node (node (lf 10537361547) (lf 138551552344140) (lf 10537361547) (lf 10537361547)) (node (lf 136351858360472) (lf 8855274917277769089064) (lf 136351858360472) (lf 136351858360472)) (node (lf 108807751488355205487820840) (lf 14966620196) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195173) (lf 8117396136133673811988) (lf 3195173) (lf 3195173))) (node (node (lf 15100813469) (lf 6715389541134645952528) (lf 15100813469) (lf 15100813469)) (node (lf 1695823) (lf 1116987273641623596) (lf 1695823) (lf 1695823)) (node (lf 7584194665) (lf 115455096930372) (lf 7584194665) (lf 7584194665)) (node (lf 3277139) (lf 8117513238520078680100) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 90117) (lf 3424599) (lf 1062939679261524004) (lf 90117)) (node (lf 303139) (lf 8264916043329066860560) (lf 303139) (lf 303139)) (node (lf 16040714443) (lf 8265123224305089069100) (lf 16040714443) (lf 16040714443)) (node (lf 1990771) (lf 129749620613188) (lf 1990771) (lf 1990771))) (node (node (lf 13624369291) (lf 138551552344099) (lf 990893079265853496) (lf 13624369291)) (node (lf 1400875) (lf 6715389545532692463640) (lf 1400875) (lf 1400875)) (node (lf 51133398278219) (lf 1135009369000869946) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710125199416) (lf 93463052107784) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14161436819) (lf 819749693805658147) (lf 8117513259410799607882) (lf 14161436819)) (node (lf 8929061901273685835922) (lf 8855211860285916020764) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1843423) (lf 122607894986760) (lf 1843423) (lf 1843423)) (node (lf 2056415) (lf 8707628891700623392780) (lf 2056415) (lf 2056415))) (node (node (lf 12550627467) (lf 1008919579315667022) (lf 12550627467) (lf 12550627467)) (node (lf 1414197357163462698) (lf 1080956277062467624) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1925227) (lf 1004418176631062564) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 9932685332) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335431) (lf 3514795) (lf 1062940778773151782) (lf 1335431)) (node (lf 125905424130181) (lf 8264961079325340647440) (lf 125905424130181) (lf 125905424130181)) (node (lf 47834460741651) (lf 1080966172666970164) (lf 47834460741651) (lf 47834460741651)) (node (lf 66528306159701) (lf 111057654505546) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 86321394720901) (lf 1135014318145765392) (lf 9003074058645175894072) (lf 86321394720901)) (node (lf 24741897609229) (lf 1134990677303001112) (lf 24741897609229) (lf 24741897609229)) (node (lf 138003407855771) (lf 1117010363385823308) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599027) (lf 1062950674377408520) (lf 16980599027) (lf 16980599027))) (node (node (lf 83572884127876) (lf 13086851124) (lf 83572884127876) (lf 83572884127876)) (node (lf 11437233557518980268054) (lf 1008892084881031196) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 942181) (lf 1004392886252634124) (lf 942181) (lf 942181)) (node (lf 17249050873) (lf 120955675049996) (lf 17249050873) (lf 17249050873))) (node (node (lf 88521223348365) (lf 1008926176385433690) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 9150593959243499175976) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 1004413778987139114) (lf 15772246187) (lf 15772246187)) (node (lf 3424565) (lf 7748542319452104507412) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 909820590197129258) (lf 2483200005)) (node (lf 15503646887) (lf 7896134284241535614992) (lf 15503646887) (lf 15503646887)) (node (lf 8929206034056095482002) (lf 1117012562409111604) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028069) (lf 738667307118723080) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1187983) (lf 1116999920173121560) (lf 134153975529546) (lf 1187983)) (node (lf 11476983951) (lf 9150512885654113337368) (lf 11476983951) (lf 11476983951)) (node (lf 51133398229021) (lf 1008923970718318676) (lf 51133398229021) (lf 51133398229021)) (node (lf 14020102025499227619420) (lf 990902974870536200) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12282159239) (lf 963877534855512118) (lf 12282159239) (lf 12282159239)) (node (lf 1107986125593821334) (lf 774711498374479912) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990819) (lf 1062926485121916940) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 9002956940865608237068) (lf 3211529) (lf 3211529))) (node (node (lf 188431) (lf 684626313297985552) (lf 188431) (lf 188431)) (node (lf 58829174317131) (lf 819749695282135084) (lf 58829174317131) (lf 58829174317131)) (node (lf 139104127639725) (lf 1004413779926663224) (lf 139104127639725) (lf 139104127639725)) (node (lf 3522881) (lf 8707628904894762926116) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740061023700435124228) (lf 3375485) (lf 12348588088) (lf 9740061023700435124228)) (node (lf 2751766537) (lf 6198808653873847435288) (lf 2751766537) (lf 2751766537)) (node (lf 12618104422856248573974) (lf 8265069186607118663734) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130743) (lf 81370839941128) (lf 16712130743) (lf 16712130743))) (node (node (lf 87970662170764) (lf 774711505823563816) (lf 111057654333508) (lf 87970662170764)) (node (lf 1369155862324903952) (lf 6862945485923151052828) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 105181121517887267174711324) (lf 9298239994716249522262) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 1056891) (lf 6789140486433576091660) (lf 1056891) (lf 1056891))) (node (node (lf 101715631349909) (lf 5637767203) (lf 101715631349909) (lf 101715631349909)) (node (lf 8120639529) (lf 1008898681950601256) (lf 8120639529) (lf 8120639529)) (node (lf 134156258156708) (lf 1004418175557320724) (lf 134156258156708) (lf 134156258156708)) (node (lf 3490073) (lf 9002776801278559600660) (lf 3490073) (lf 3490073))) (node (node (lf 2214830097) (lf 6715371526736136437776) (lf 2214830097) (lf 2214830097)) (node (lf 51132458688581) (lf 1080958476085723180) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449927759) (lf 14967079004) (lf 7449927759) (lf 7449927759)) (node (lf 3244363) (lf 11006705700) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 155655) (lf 3440987) (lf 101166210285606) (lf 155655)) (node (lf 1351843) (lf 819734300642934800) (lf 1351843) (lf 1351843)) (node (lf 1974479) (lf 9298167914032467279916) (lf 1974479) (lf 1974479)) (node (lf 7718199347) (lf 122609103093830) (lf 7718199347) (lf 7718199347))) (node (node (lf 42333143965709) (lf 107212047810576) (lf 7748542339243313807416) (lf 42333143965709)) (node (lf 90068884532266470469812234) (lf 7895981166252251250712) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 67626072694811) (lf 963883575726948428) (lf 67626072694811) (lf 67626072694811)) (node (lf 17249018101) (lf 93465468026888) (lf 17249018101) (lf 17249018101))) (node (node (lf 29139004497941) (lf 107213927120940) (lf 9003002010946742485066) (lf 29139004497941)) (node (lf 29140480991253) (lf 85767544537116) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843297) (lf 122609103093768) (lf 1843297) (lf 1843297)) (node (lf 1153058960071049438) (lf 828739301813977100) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 1286173) (lf 117660831105108) (lf 1286173) (lf 1286173)) (node (lf 138001260109995) (lf 8265069178910537269288) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315742763) (lf 1062972118612672548) (lf 7315742763) (lf 7315742763)) (node (lf 3326247) (lf 9932963860) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597579) (lf 3228003) (lf 828755796904312874) (lf 1597579)) (node (lf 1026913085091496068) (lf 837748700628860944) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 102158438020456222141603906) (lf 119852807847988) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867061) (lf 990907373118521426) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6346382602072256233604) (lf 878296495538143256) (lf 14764703812) (lf 6346382602072256233604)) (node (lf 7315234829) (lf 9150404799263056248856) (lf 7315234829) (lf 7315234829)) (node (lf 9224371956933029675162) (lf 1080987063388209228) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315739) (lf 13556596744) (lf 16846315739) (lf 16846315739))) (node (node (lf 1677910035) (lf 119852807651363) (lf 1677910035) (lf 1677910035)) (node (lf 11437512780695877238806) (lf 7896134290838605381660) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 106994141370981130044981282) (lf 1004403881369075724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952545) (lf 909804095509397516) (lf 17248952545) (lf 17248952545))) (node (node (lf 720662262378037388) (lf 1080987068958376032) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953868503918561476612) (lf 9298275998224501112872) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 68727060930637) (lf 11946156082) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424567) (lf 8117513229723985657876) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3309941) (lf 101167015591986) (lf 11074117765)) (node (lf 1384489) (lf 1116971880478834704) (lf 1384489) (lf 1384489)) (node (lf 64327135158341) (lf 1135030259721961524) (lf 64327135158341) (lf 64327135158341)) (node (lf 136355885498596) (lf 9395339272) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1171591) (lf 107212853116956) (lf 134154512400466) (lf 1171591)) (node (lf 11409866894) (lf 1116976278525345816) (lf 11409866894) (lf 11409866894)) (node (lf 53332555767837) (lf 1117012562409111636) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067245789) (lf 1098993765584617480) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1253401) (lf 1135014320695902262) (lf 1253401) (lf 1253401)) (node (lf 66524279136309) (lf 7600833269868454576168) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852597349) (lf 1004392886789505044) (lf 7852597349) (lf 7852597349)) (node (lf 3178765) (lf 1062926485121990668) (lf 3178765) (lf 3178765))) (node (node (lf 1319063) (lf 9150269686876188377104) (lf 1319063) (lf 1319063)) (node (lf 58829174300683) (lf 8264961094718503436332) (lf 58829174300683) (lf 58829174300683)) (node (lf 139104127590573) (lf 101162049855544) (lf 139104127590573) (lf 139104127590573)) (node (lf 3227973) (lf 8707664933691781955620) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2885787659) (lf 3506557) (lf 120958627840056) (lf 2885787659)) (node (lf 57727112224777) (lf 8264843990133075312664) (lf 57727112224777) (lf 57727112224777)) (node (lf 1843415) (lf 8855401025763917086774) (lf 1843415) (lf 1843415)) (node (lf 16577781943) (lf 828752495148040200) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570224147) (lf 927833893154439208) (lf 115455700910148) (lf 5570224147)) (node (lf 63225878454323) (lf 8855193845887406506012) (lf 63225878454323) (lf 63225878454323)) (node (lf 139103322218653) (lf 9298239996915272777818) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007727) (lf 8117306059743079727116) (lf 1007727) (lf 1007727))) (node (node (lf 828750302635278484) (lf 119859854393420) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 136901614297241) (lf 6863008542915004121128) (lf 136901614297241) (lf 136901614297241)) (node (lf 7047274535) (lf 1062930883168428052) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 801722104512135188) (lf 3490077) (lf 3490077))) (node (node (lf 270361) (lf 7895963147455695224848) (lf 270361) (lf 270361)) (node (lf 51132458688525) (lf 8043708252224643252268) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943823) (lf 15839518828) (lf 16040943823) (lf 16040943823)) (node (lf 3440975) (lf 945846087204765732) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244381) (lf 828753597881057318) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 963849490866274320) (lf 1351717) (lf 1351717)) (node (lf 1974497) (lf 100060658843700) (lf 1974497) (lf 1974497)) (node (lf 16443662515) (lf 122610311200838) (lf 16443662515) (lf 16443662515))) (node (node (lf 81000833945388945089052676) (lf 927848735286345744) (lf 9002920936257845018680) (lf 81000833945388945089052676)) (node (lf 102815948431499) (lf 9150359763266782461976) (lf 102815948431499) (lf 102815948431499)) (node (lf 121510733439179) (lf 117653516222540) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315284664) (lf 1098976173398310920) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 83417800140907063963435012) (lf 1080958476085461027) (lf 8707854110164899299410) (lf 83417800140907063963435012)) (node (lf 64325255864357) (lf 1134992876326256668) (lf 64325255864357) (lf 64325255864357)) (node (lf 1585337444088922144) (lf 122610311200776) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658067553) (lf 8117396131735627300876) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127537679366701088780) (lf 131954482479188) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 137451504287898) (lf 1008898681950863400) (lf 137451504287898) (lf 137451504287898)) (node (lf 16040960235) (lf 122606687125542) (lf 16040960235) (lf 16040960235)) (node (lf 3309867) (lf 909808493555908628) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1089541) (lf 3211625) (lf 111062083518506) (lf 1089541)) (node (lf 10847144904496058220550) (lf 927820693310636048) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 133605361377491) (lf 138546787221556) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727329169461) (lf 1062972121699680338) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 774704907278172292) (lf 89620398833688) (lf 14764703814) (lf 774704907278172292)) (node (lf 130303739125901) (lf 83568521478168) (lf 130303739125901) (lf 130303739125901)) (node (lf 53332555817045) (lf 1135039055815114828) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846119099) (lf 15838576648) (lf 16846119099) (lf 16846119099))) (node (node (lf 3691175943) (lf 136350381572148) (lf 3691175943) (lf 3691175943)) (node (lf 101717107859607) (lf 1080949679992766492) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876163) (lf 122604942295052) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 1062926485121695756) (lf 3195139) (lf 3195139))) (node (node (lf 990878240020267148) (lf 1135039060579942512) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 56630687948871) (lf 927836086473228332) (lf 56630687948871) (lf 56630687948871)) (node (lf 110016824881924623630630988) (lf 1004418177570586674) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3391803) (lf 8707854076080038838292) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1006706695) (lf 3408249) (lf 11946229810) (lf 1006706695)) (node (lf 57727112241189) (lf 9298122862643030704144) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132995510293) (lf 837769591349788726) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147507) (lf 76972793364488) (lf 8121147507) (lf 8121147507))) (node (node (lf 9346855575561) (lf 927848736091652124) (lf 15838576744) (lf 9346855575561)) (node (lf 130853293572238) (lf 9150593950447406153752) (lf 130853293572238) (lf 130853293572238)) (node (lf 68725718556749) (lf 1135030259721961556) (lf 68725718556749) (lf 68725718556749)) (node (lf 141304224653533) (lf 129749620686856) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 84626873552489231146975240) (lf 107214866645050) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 31339772715033) (lf 8264916056523206393896) (lf 31339772715033) (lf 31339772715033)) (node (lf 7315693637) (lf 14966489108) (lf 7315693637) (lf 7315693637)) (node (lf 3490065) (lf 738671707312914452) (lf 3490065) (lf 3490065))) (node (node (lf 1269903) (lf 702640710196887568) (lf 1269903) (lf 1269903)) (node (lf 99740291233316286277107722) (lf 837764093791649836) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1135039063399415980) (lf 1826884) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3162439) (lf 8117396144929766834212) (lf 3162439) (lf 3162439)))) (node (node (node (lf 5033517067) (lf 3408255) (lf 101159767932984) (lf 5033517067)) (node (lf 57728185999369) (lf 756688303771942936) (lf 57728185999369) (lf 57728185999369)) (node (lf 1761433) (lf 9150666024534118629430) (lf 1761433) (lf 1761433)) (node (lf 66528440393833) (lf 90166933094408) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10134659219) (lf 963862690173468712) (lf 1098999263142838340) (lf 10134659219)) (node (lf 102816619585683) (lf 6715389547731715719196) (lf 102816619585683) (lf 102816619585683)) (node (lf 1135030266232520860) (lf 76972189384712) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 909407) (lf 91268860657676) (lf 909407) (lf 909407))) (node (node (lf 3959644179) (lf 136350381572172) (lf 3959644179) (lf 3959644179)) (node (lf 136351858475160) (lf 9150404808059149271080) (lf 136351858475160) (lf 136351858475160)) (node (lf 135255904018598) (lf 1004400584444756004) (lf 135255904018598) (lf 135255904018598)) (node (lf 3490079) (lf 828743699994705940) (lf 3490079) (lf 3490079))) (node (node (lf 794657) (lf 9150341744470226436112) (lf 794657) (lf 794657)) (node (lf 59928551661581) (lf 981879282807242796) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958095) (lf 14965850180) (lf 1958095) (lf 1958095)) (node (lf 3162451) (lf 1098968476817063972) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 120957419880486) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 1116971880478572560) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 131956429406352) (lf 1116992771199516724) (lf 131956429406352) (lf 131956429406352)) (node (lf 16846315699) (lf 945866978798223434) (lf 16846315699) (lf 16846315699))) (node (node (lf 81000834017453136398098436) (lf 1008913528579162128) (lf 8707854095871248138296) (lf 81000834017453136398098436)) (node (lf 1417261) (lf 83568521281560) (lf 1417261) (lf 1417261)) (node (lf 121510733373595) (lf 136347495596108) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615675) (lf 909828284765110280) (lf 8389615675) (lf 8389615675))) (node (node (lf 86321931657349) (lf 1116987276527599660) (lf 9003074078436385194076) (lf 86321931657349)) (node (lf 11363716797751741530148) (lf 927827290380402716) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 2105569) (lf 134155384815624) (lf 2105569) (lf 2105569)) (node (lf 1056889) (lf 9395798028) (lf 1056889) (lf 1056889))) (node (node (lf 10478164982626875768844) (lf 1008923977362178134) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1597507) (lf 8855401018067335692328) (lf 1597507) (lf 1597507)) (node (lf 16040943819) (lf 1004403883382341674) (lf 16040943819) (lf 16040943819)) (node (lf 3162419) (lf 1062930883168206868) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630585349) (lf 3178861) (lf 129753781469226) (lf 4630585349)) (node (lf 15503532199) (lf 1008885487811264528) (lf 15503532199) (lf 15503532199)) (node (lf 1089990970954113218) (lf 138546787287092) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 112434528969722038816768052) (lf 1062972122370768988) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5301723147) (lf 981891931351760920) (lf 115462277578826) (lf 5301723147)) (node (lf 1062944631225090188) (lf 1080947480969445400) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51133398294605) (lf 8265105228598277226574) (lf 51133398294605) (lf 51133398294605)) (node (lf 70926889558109) (lf 120952453627912) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12282175639) (lf 100066497495094) (lf 12282175639) (lf 12282175639)) (node (lf 828762948696850582) (lf 9298140883638609985564) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1892547) (lf 945832893937762316) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 909804097522712588) (lf 3318163) (lf 3318163))) (node (node (lf 270351) (lf 6346364587667236257808) (lf 270351) (lf 270351)) (node (lf 12027736546106338197510) (lf 1008900880973856812) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110016824868412175078228012) (lf 1099000916571226162) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3375425) (lf 6789149506826970382372) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 3539321) (lf 990889780730953778) (lf 11208351879)) (node (lf 31338833174537) (lf 9298167898639304491024) (lf 31338833174537) (lf 31338833174537)) (node (lf 1761367) (lf 1008906378532192310) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 828743699054886920) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140957193) (lf 1008913529384468508) (lf 115454224416836) (lf 1140957193)) (node (lf 7583670289) (lf 9298275989428408090648) (lf 7583670289) (lf 7583670289)) (node (lf 105181121531399715726983244) (lf 8265123247394833252438) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1153060609606975708) (lf 666609715228344332) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10330428900450345582600) (lf 1116999922454822970) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8120639541) (lf 819747494782468136) (lf 8120639541) (lf 8120639541)) (node (lf 6778560549) (lf 122605479182356) (lf 6778560549) (lf 6778560549)) (node (lf 3326229) (lf 8707601874500905631764) (lf 3326229) (lf 3326229))) (node (node (lf 1826959) (lf 8855139796094808195088) (lf 1826959) (lf 1826959)) (node (lf 981897982089117834) (lf 94563637755948) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211051) (lf 14966931530) (lf 7584211051) (lf 7584211051)) (node (lf 3293511) (lf 11006427172) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13624254603) (lf 3539327) (lf 101162049634360) (lf 13624254603)) (node (lf 11342758052) (lf 8264898033328603856920) (lf 11342758052) (lf 11342758052)) (node (lf 16711950489) (lf 963872580610654266) (lf 16711950489) (lf 16711950489)) (node (lf 113643749955258445950943288) (lf 91264028819464) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013723795) (lf 1080971124227833896) (lf 990902974870536262) (lf 12013723795)) (node (lf 837769598262853778) (lf 774704903452196892) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 794719) (lf 90166329114632) (lf 794719) (lf 794719)) (node (lf 2105583) (lf 93467883945996) (lf 2105583) (lf 2105583))) (node (node (lf 12550643867) (lf 113262784577614) (lf 12550643867) (lf 12550643867)) (node (lf 1531963) (lf 9150422822457658785832) (lf 1531963) (lf 1531963)) (node (lf 13282160193960349040680) (lf 90166329376804) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227941) (lf 828743702276407316) (lf 3227941) (lf 3227941))) (node (node (lf 10805780625) (lf 774698305845559312) (lf 10805780625) (lf 10805780625)) (node (lf 61028197556295) (lf 1135001672419541036) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323242088) (lf 122609640030276) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3391829) (lf 9002956954059747770404) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 1098968476817358884) (lf 155653)) (node (lf 319523) (lf 8855211853688846254096) (lf 319523) (lf 319523)) (node (lf 13893197967) (lf 8855419034664868462636) (lf 13893197967) (lf 13893197967)) (node (lf 7852679251) (lf 129757338239044) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624500363) (lf 878285499884830736) (lf 101162049650744) (lf 13624500363)) (node (lf 10994520700901422022666) (lf 6862963498122637312024) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 67626206978123) (lf 8855446063959214129210) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130805) (lf 93463186325512) (lf 16712130805) (lf 16712130805))) (node (node (lf 7748434236364146507923) (lf 819749694678155308) (lf 9002956974950468698186) (lf 7748434236364146507923)) (node (lf 31339638579237) (lf 9150359765465805717532) (lf 31339638579237) (lf 31339638579237)) (node (lf 1827035) (lf 1826824) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 97865930522636) (lf 2023663) (lf 2023663))) (node (node (lf 14698111115) (lf 1080977173353726030) (lf 14698111115) (lf 14698111115)) (node (lf 1414197357163462682) (lf 1116985074618302504) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 7449976939) (lf 990882084351082532) (lf 7449976939) (lf 7449976939)) (node (lf 3211559) (lf 111060607123476) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597575) (lf 3539297) (lf 97867943788586) (lf 1597575)) (node (lf 774711505958748292) (lf 8855256889685120040976) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 63228026200147) (lf 1116994970222805044) (lf 63228026200147) (lf 63228026200147)) (node (lf 68727329415221) (lf 1062960569982378058) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 95117487743109) (lf 756694357796782104) (lf 573508) (lf 95117487743109)) (node (lf 59926403964941) (lf 819738700165857304) (lf 59926403964941) (lf 59926403964941)) (node (lf 138003407790235) (lf 1008926169741606988) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599019) (lf 1098979471933243400) (lf 16980599019) (lf 16980599019))) (node (node (lf 85771907383428) (lf 113262784528436) (lf 85771907383428) (lf 85771907383428)) (node (lf 11437512781245968695334) (lf 1080949679992700956) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 876647) (lf 765688908842614796) (lf 876647) (lf 876647)) (node (lf 17249050865) (lf 9396092940) (lf 17249050865) (lf 17249050865))) (node (node (lf 121506840682645) (lf 1080983770423492698) (lf 121506840682645) (lf 121506840682645)) (node (lf 1663171) (lf 9298167911833444024360) (lf 1663171) (lf 1663171)) (node (lf 9224444023324234301610) (lf 1004423674591936554) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506485) (lf 8117477200926966628372) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630683653) (lf 3408241) (lf 8707773023381373927466) (lf 4630683653)) (node (lf 15503515783) (lf 8265069165716397735952) (lf 15503515783) (lf 15503515783)) (node (lf 51132995625029) (lf 1135026961187029044) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982863588) (lf 747674506507681800) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892722831) (lf 1135014318682636312) (lf 120960372670546) (lf 13892722831)) (node (lf 16040419495) (lf 981868287690965016) (lf 16040419495) (lf 16040419495)) (node (lf 68725718605853) (lf 1080981565829988436) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025499227553884) (lf 111057654333448) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14429642887) (lf 981891933365026870) (lf 14429642887) (lf 14429642887)) (node (lf 1515577) (lf 6715389554328785485864) (lf 1515577) (lf 1515577)) (node (lf 8929278100447367282850) (lf 1062972117002059788) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227913) (lf 990868890815528972) (lf 3227913) (lf 3227913))) (node (node (lf 778263) (lf 684626313834856464) (lf 778263) (lf 778263)) (node (lf 43435877294091) (lf 7600878308063751618604) (lf 43435877294091) (lf 43435877294091)) (node (lf 139104396091621) (lf 1004418177973239864) (lf 139104396091621) (lf 139104396091621)) (node (lf 3547567) (lf 97867541135396) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740061028098481635332) (lf 3391869) (lf 12348604472) (lf 9740061028098481635332)) (node (lf 7046766629) (lf 6346382606463792283672) (lf 7046766629) (lf 7046766629)) (node (lf 16577650899) (lf 1008906378532257846) (lf 16577650899) (lf 16577650899)) (node (lf 16577880279) (lf 1098959680723648520) (lf 16577880279) (lf 16577880279))) (node (node (lf 1204243) (lf 878296496611885096) (lf 1062960569982206020) (lf 1204243)) (node (lf 1466419) (lf 756690504405811228) (lf 1466419) (lf 1466419)) (node (lf 139103322218715) (lf 8855446081551400173658) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056887) (lf 90169349013516) (lf 1056887) (lf 1056887))) (node (node (lf 10805780629) (lf 13086916684) (lf 10805780629) (lf 10805780629)) (node (lf 8120639513) (lf 1080956277062271016) (lf 8120639513) (lf 8120639513)) (node (lf 1892455) (lf 990873288258060308) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 97866467393556) (lf 3375389) (lf 3375389))) (node (node (lf 270365) (lf 6862945479326081286160) (lf 270365) (lf 270365)) (node (lf 59928551710789) (lf 1116987273641558060) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194347) (lf 852063) (lf 16175194347) (lf 16175194347)) (node (lf 3293515) (lf 129753378816036) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 286727) (lf 3473755) (lf 828753595465138214) (lf 286727)) (node (lf 1368227) (lf 837748699420852240) (lf 1368227) (lf 1368227)) (node (lf 1695889) (lf 9150666019036560490540) (lf 1695889) (lf 1695889)) (node (lf 16577896691) (lf 115455096930374) (lf 16577896691) (lf 16577896691))) (node (node (lf 42334217707533) (lf 878304191582781456) (lf 8117477220718175928376) (lf 42334217707533)) (node (lf 12550774955) (lf 8043555118842196099096) (lf 12550774955) (lf 12550774955)) (node (lf 104575551798932480008470554) (lf 981897974504865868) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141303956283577) (lf 1062942977795899400) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 46731190542357) (lf 981891932693938220) (lf 1062960569982451786) (lf 46731190542357)) (node (lf 64324987412517) (lf 1008892084880834588) (lf 64324987412517) (lf 64324987412517)) (node (lf 1585337444088922204) (lf 115455096930312) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105473) (lf 828739301948194828) (lf 2105473) (lf 2105473))) (node (node (lf 51129505521677) (lf 119859854393428) (lf 51129505521677) (lf 51129505521677)) (node (lf 138001260044443) (lf 8855364989270316662824) (lf 138001260044443) (lf 138001260044443)) (node (lf 7449960523) (lf 1099000915631702052) (lf 7449960523) (lf 7449960523)) (node (lf 3162411) (lf 129752305074196) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335443) (lf 3309923) (lf 8707691958588081111082) (lf 1335443)) (node (lf 1026915284114751620) (lf 837748701165731856) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 102157552558725185994768402) (lf 123151745384500) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528306045013) (lf 1004423677276291154) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 702640716170477700) (lf 107212584681496) (lf 852036) (lf 702640716170477700)) (node (lf 59926403915789) (lf 837753098675372056) (lf 59926403915789) (lf 59926403915789)) (node (lf 9224371956933029609626) (lf 1117015860944044108) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315707) (lf 14093533192) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691192343) (lf 119859854393396) (lf 3691192343) (lf 3691192343)) (node (lf 101717107957927) (lf 8265069172313467502620) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892581) (lf 9396019212) (lf 1892581) (lf 1892581)) (node (lf 1157563659344281824) (lf 945832893065232396) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 8117288054694580748428) (lf 1117015865977405536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11953940561512599404548) (lf 819749693805723692) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 68727060930605) (lf 14966734898) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506487) (lf 945837292588253204) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11074183301) (lf 3342709) (lf 11945934898) (lf 11074183301)) (node (lf 2751782949) (lf 1134986279256752144) (lf 2751782949) (lf 2751782949)) (node (lf 46734814781461) (lf 1117024657037197364) (lf 46734814781461) (lf 46734814781461)) (node (lf 138554908754148) (lf 76970377445384) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 13892706439) (lf 878301993364799516) (lf 14764802140) (lf 13892706439)) (node (lf 15973302438) (lf 8265123213309972791320) (lf 15973302438) (lf 15973302438)) (node (lf 68725987057741) (lf 1135026961187029076) (lf 68725987057741) (lf 68725987057741)) (node (lf 139105067180253) (lf 120953259130888) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 13745439023113) (lf 102265520750650) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825655849) (lf 774711500521963560) (lf 3825655849) (lf 3825655849)) (node (lf 7047258181) (lf 801722103908155412) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 9003074034455920082956) (lf 3244301) (lf 3244301))) (node (node (lf 1319055) (lf 9297843639466133225488) (lf 1319055) (lf 1319055)) (node (lf 99740291233317385855918146) (lf 8855256905078282829868) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1135039063399416036) (lf 1062972119954849848) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3260741) (lf 101166076067876) (lf 3260741) (lf 3260741)))) (node (node (node (lf 5033271307) (lf 3539325) (lf 12348883000) (lf 5033271307)) (node (lf 3825541129) (lf 8855139800492854706200) (lf 3825541129) (lf 3825541129)) (node (lf 16711950551) (lf 8265123229802647207990) (lf 16711950551) (lf 16711950551)) (node (lf 16577650871) (lf 11006148616) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570256915) (lf 92364614205475) (lf 1098993765584617540) (lf 5570256915)) (node (lf 63225878437907) (lf 9150341751067296202780) (lf 63225878437907) (lf 63225878437907)) (node (lf 138553499295962) (lf 9150666047623862812768) (lf 138553499295962) (lf 138553499295962)) (node (lf 1007711) (lf 738667311682322444) (lf 1007711) (lf 1007711))) (node (node (lf 1269787) (lf 123158389325900) (lf 1269787) (lf 1269787)) (node (lf 136901614182553) (lf 819747496258879528) (lf 136901614182553) (lf 136901614182553)) (node (lf 6912794663) (lf 1062972117538930708) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 8707664924895688933396) (lf 3522845) (lf 3522845))) (node (node (lf 6509830169) (lf 8043537100045640073232) (lf 6509830169) (lf 6509830169)) (node (lf 59928551710733) (lf 8265069181109560524844) (lf 59928551710733) (lf 59928551710733)) (node (lf 1958123) (lf 16375513183) (lf 1958123) (lf 1958123)) (node (lf 3457359) (lf 990882084149559332) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1106053) (lf 3277149) (lf 11140628518) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 981863889644191760) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1843345) (lf 100061195714612) (lf 1843345) (lf 1843345)) (node (lf 16577880275) (lf 6980100166) (lf 16577880275) (lf 16577880275))) (node (node (lf 81000834017446539126980612) (lf 107212048072720) (lf 8117513249515194957880) (lf 81000834017446539126980612)) (node (lf 12550758539) (lf 9297933715856727310360) (lf 12550758539) (lf 12550758539)) (node (lf 138003542139091) (lf 119852807913548) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056315) (lf 12348489736) (lf 2056315) (lf 2056315))) (node (node (lf 83418980840614172431630340) (lf 1080958479508570156) (lf 9003002015344788996178) (lf 83418980840614172431630340)) (node (lf 64325255864341) (lf 819740899189112860) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843421) (lf 6980100104) (lf 1843421) (lf 1843421)) (node (lf 1056893) (lf 828739304229896204) (lf 1056893) (lf 1056893))) (node (node (lf 10478164982626875818004) (lf 136352529055828) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 137451504222362) (lf 1080956277062533160) (lf 137451504222362) (lf 137451504222362)) (node (lf 16846266603) (lf 1004413778718703654) (lf 16846266603) (lf 16846266603)) (node (lf 3178801) (lf 945837291111743508) (lf 3178801) (lf 3178801)))) (node (node (node (lf 872488965) (lf 3228009) (lf 115460130095146) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 79170474967056) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410953375891) (lf 119852807913524) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434676557187077582389332) (lf 1099000918718709842) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 774704907479523460) (lf 107212584878104) (lf 852038) (lf 774704907479523460)) (node (lf 130303739076749) (lf 963853888912982040) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332555817037) (lf 1135043453861691468) (lf 53332555817037) (lf 53332555817037)) (node (lf 9298289549712696230074) (lf 16375513096) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838921751) (lf 136352529055796) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669479) (lf 1134992876326518812) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876131) (lf 76972189859852) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 1098955282677530636) (lf 3219847) (lf 3219847))) (node (node (lf 990879889489035404) (lf 1135043458626453624) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 47834057990151) (lf 94563637559340) (lf 47834057990151) (lf 47834057990151)) (node (lf 110016824881924623630630956) (lf 990889780932476978) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3506491) (lf 9003001981259928535060) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617319431) (lf 3424633) (lf 129754318340146) (lf 2617319431)) (node (lf 3825541159) (lf 8265123208911926280208) (lf 3825541159) (lf 3825541159)) (node (lf 64327672045589) (lf 100061195894838) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147495) (lf 1062926485121237000) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140973581) (lf 107212853379100) (lf 16375513192) (lf 1140973581)) (node (lf 368681) (lf 9298167903037351002136) (lf 368681) (lf 368681)) (node (lf 51132995575837) (lf 1117024657037197396) (lf 51132995575837) (lf 51132995575837)) (node (lf 139104664527069) (lf 134148204068872) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10330428900450345598996) (lf 963877535123947578) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524279136281) (lf 8855211866882985787432) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315693605) (lf 81370236354580) (lf 7315693605) (lf 7315693605)) (node (lf 3424531) (lf 7748371182666264117268) (lf 3424531) (lf 3424531))) (node (node (lf 1826971) (lf 702640711807500304) (lf 1826971) (lf 1826971)) (node (lf 99740291233317385788735498) (lf 8264979109117012951084) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1135037413930598572) (lf 778310) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3211591) (lf 828752498369429540) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9597722763) (lf 3441023) (lf 909828284765208632) (lf 9597722763)) (node (lf 101716168335525) (lf 6715371531134182948888) (lf 101716168335525) (lf 101716168335525)) (node (lf 16711868569) (lf 9298239977124063477814) (lf 16711868569) (lf 16711868569)) (node (lf 70926621122665) (lf 1098968476816801800) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10403094675) (lf 981877088682983464) (lf 129749620686916) (lf 10403094675)) (node (lf 133603213631667) (lf 6862963500321660567580) (lf 133603213631667) (lf 133603213631667)) (node (lf 138553297944732) (lf 122604941836296) (lf 138553297944732) (lf 138553297944732)) (node (lf 14093889000144529899614) (lf 8117315066942334484492) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 6107389979) (lf 136352529055820) (lf 6107389979) (lf 6107389979)) (node (lf 1116994424628641944) (lf 9297978760649094119464) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 66528037642343) (lf 828752497765449764) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522847) (lf 7453313349478921994260) (lf 3522847) (lf 3522847))) (node (node (lf 10805813401) (lf 9297915697060171284496) (lf 10805813401) (lf 10805813401)) (node (lf 59929625468941) (lf 1008900880974118956) (lf 59929625468941) (lf 59929625468941)) (node (lf 1974385) (lf 111057050353732) (lf 1974385) (lf 1974385)) (node (lf 3195219) (lf 8117477209723059650596) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 11140923430) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 1134986279256490000) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728595) (lf 1135007169977434164) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 1004418179181199434) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321394720907) (lf 1080953530431176720) (lf 9003002001051137835064) (lf 86321394720907)) (node (lf 3020251173) (lf 1008889885857579032) (lf 3020251173) (lf 3020251173)) (node (lf 138003542139035) (lf 138546787287116) (lf 138003542139035) (lf 138003542139035)) (node (lf 8255266907) (lf 945857082320945160) (lf 8255266907) (lf 8255266907))) (node (node (lf 702645114753925252) (lf 1116999921515298860) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11363716797751741530132) (lf 85767544733724) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1843361) (lf 666609717040283660) (lf 1843361) (lf 1843361)) (node (lf 8657969249) (lf 9395814412) (lf 8657969249) (lf 8657969249))) (node (node (lf 86322065875085) (lf 1080981571400237142) (lf 86322065875085) (lf 86322065875085)) (node (lf 565315) (lf 8265123222106065813544) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 14966669354) (lf 16040943787) (lf 16040943787)) (node (lf 3195187) (lf 1098959680724041748) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1409392645) (lf 3244397) (lf 134151828045866) (lf 1409392645)) (node (lf 100616656707719) (lf 1080943082922934288) (lf 100616656707719) (lf 100616656707719)) (node (lf 981902380672499858) (lf 981902372551442484) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434676543674628493180980) (lf 1099000919389798492) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5301723143) (lf 1008913529116033048) (lf 120959835799626) (lf 5301723143)) (node (lf 129753983303820) (lf 1116976278525280280) (lf 129753983303820) (lf 129753983303820)) (node (lf 68725718605909) (lf 8265123242996786741326) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366109) (lf 6979878920) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429659287) (lf 107214598144054) (lf 14429659287) (lf 14429659287)) (node (lf 1107986675685277862) (lf 8855446047466539712540) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1990891) (lf 1004418175020449804) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 8707773006888699510796) (lf 3326211) (lf 3326211))) (node (node (lf 778273) (lf 684626311687372816) (lf 778273) (lf 778273)) (node (lf 12027736550504384708614) (lf 1080958476085526572) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 110016824881924623227781164) (lf 14966784056) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3408193) (lf 91270471270436) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 1098976173398458418) (lf 11208417415)) (node (lf 57728185999399) (lf 9150666003643397701648) (lf 57728185999399) (lf 57728185999399)) (node (lf 65426781003847) (lf 1080963973643862070) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130803) (lf 9932275720) (lf 16712130803) (lf 16712130803))) (node (node (lf 10035172900632860393480) (lf 1080971123422527516) (lf 120952453644356) (lf 10035172900632860393480)) (node (lf 335889) (lf 6346436651858344083484) (lf 335889) (lf 335889)) (node (lf 105180088500219139439820828) (lf 8855446079352376918102) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1153060609606910172) (lf 7748299120674179547148) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 101715094462613) (lf 1135014320964337722) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339638497305) (lf 837761893560385576) (lf 31339638497305) (lf 31339638497305)) (node (lf 16443613413) (lf 909808494965243924) (lf 16443613413) (lf 16443613413)) (node (lf 3375385) (lf 9002749779680795328532) (lf 3375385) (lf 3375385))) (node (node (lf 999887088542466190) (lf 9297861653864642740240) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1053955576127045770) (lf 963864884029259820) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211047) (lf 14093639762) (lf 7584211047) (lf 7584211047)) (node (lf 3342663) (lf 111061680865316) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11476787339) (lf 107214597963811) (lf 1062950674377506872) (lf 11476787339)) (node (lf 101166412513444) (lf 8855193843688383250456) (lf 101166412513444) (lf 101166412513444)) (node (lf 2039961) (lf 1008908577555447866) (lf 2039961) (lf 2039961)) (node (lf 13872528070710259515448) (lf 91266444738568) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161207443) (lf 1116985077504344104) (lf 990907372917112902) (lf 14161207443)) (node (lf 1089973376620322978) (lf 7895981168451274506268) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 778331) (lf 122606552645640) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 765688907164893196) (lf 2105567) (lf 2105567))) (node (node (lf 14698127515) (lf 963883583041880142) (lf 14698127515) (lf 14698127515)) (node (lf 32439015923739) (lf 92364614500392) (lf 32439015923739) (lf 32439015923739)) (node (lf 13282196222757368004648) (lf 122606552907812) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3260709) (lf 8707691946493453205524) (lf 3260709) (lf 3260709))) (node (node (lf 15100813465) (lf 7600833256674315042832) (lf 15100813465) (lf 15100813465)) (node (lf 43435743043599) (lf 8265105209906579554348) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194349) (lf 120952655151172) (lf 16175194349) (lf 16175194349)) (node (lf 3424597) (lf 990882084955062308) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 9003074047650059616292) (lf 286725)) (node (lf 352291) (lf 9150359758868735950864) (lf 352291) (lf 352291)) (node (lf 1071978770998050958) (lf 8855446056262632734764) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679219) (lf 134155384815684) (lf 7852679219) (lf 7852679219))) (node (node (lf 1155085) (lf 878287698908119056) (lf 1062950674377523256) (lf 1155085)) (node (lf 10994736881380184383522) (lf 774702703892070424) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 67626072694859) (lf 9298239979323086733370) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905775554745) (lf 909820588183601160) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1220629) (lf 878301994438541356) (lf 990902975675990090) (lf 1220629)) (node (lf 31339638579221) (lf 9297933718055750565916) (lf 31339638579221) (lf 31339638579221)) (node (lf 1827031) (lf 6375899144) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 8707664920497642422284) (lf 2023647) (lf 2023647))) (node (node (lf 14698373275) (lf 1117005970372755534) (lf 14698373275) (lf 14698373275)) (node (lf 1414197357163397146) (lf 1134999473396219944) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 8255283307) (lf 1004423674189283364) (lf 8255283307) (lf 8255283307)) (node (lf 3227943) (lf 115458653700116) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204363) (lf 3162467) (lf 101166478721066) (lf 1204363)) (node (lf 1026915284316102818) (lf 9150404794865009737744) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 50033618214931) (lf 5637767220) (lf 50033618214931) (lf 50033618214931)) (node (lf 64329148440629) (lf 1062972121162809418) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 95118293082253) (lf 878294296514854936) (lf 13556596804) (lf 95118293082253)) (node (lf 3020201997) (lf 819738700702728216) (lf 3020201997) (lf 3020201997)) (node (lf 9224371956933029675210) (lf 1080983764853276748) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599003) (lf 557064) (lf 16980599003) (lf 16980599003))) (node (node (lf 85772108734596) (lf 13086916660) (lf 85772108734596) (lf 85772108734596)) (node (lf 11437512781245968695318) (lf 1116978477548535836) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 942183) (lf 801717705861644300) (lf 942183) (lf 942183)) (node (lf 17249050849) (lf 129751768203276) (lf 17249050849) (lf 17249050849))) (node (node (lf 121506840682637) (lf 1117012567442522202) (lf 121506840682637) (lf 121506840682637)) (node (lf 1728707) (lf 9150666016837537234984) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 1062942977796333610) (lf 1941613) (lf 1941613)) (node (lf 3359031) (lf 8707773011286746021908) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 8707854088174666743850) (lf 4630814725)) (node (lf 127005875298439) (lf 1008885487811330064) (lf 127005875298439) (lf 127005875298439)) (node (lf 64327672045651) (lf 1080987063388209204) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982863588) (lf 765688905285599240) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1171595) (lf 756694358065217564) (lf 14093713490) (lf 1171595)) (node (lf 16040419471) (lf 1008889885857841176) (lf 16040419471) (lf 16040419471)) (node (lf 53332555767885) (lf 1008926169741606996) (lf 53332555767885) (lf 53332555767885)) (node (lf 14020102025498824900700) (lf 1062960569982205960) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14429905047) (lf 1008913531129298998) (lf 14429905047) (lf 14429905047)) (node (lf 3825655861) (lf 6862963506918730334248) (lf 3825655861) (lf 3825655861)) (node (lf 1876069) (lf 1099000914021089292) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 8707854071681992327180) (lf 3293449) (lf 3293449))) (node (node (lf 10551960966120767406094) (lf 8264825971336519286800) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 58829979623499) (lf 819749695819005996) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507057823917) (lf 990893079467360312) (lf 132507057823917) (lf 132507057823917)) (node (lf 3178821) (lf 801730898189238308) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740061028098951421958) (lf 3416479) (lf 111063023042616) (lf 9740061028098951421958)) (node (lf 31338833158153) (lf 702645109854011416) (lf 31338833158153) (lf 31338833158153)) (node (lf 14430134423) (lf 1080963973643927606) (lf 14430134423) (lf 14430134423)) (node (lf 16577880247) (lf 747687700647411720) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422724115) (lf 107213658423336) (lf 1098989367538040900) (lf 3422724115)) (node (lf 32439284441139) (lf 756690504942682140) (lf 32439284441139) (lf 32439284441139)) (node (lf 123709890977949) (lf 9150593986731289870426) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056863) (lf 738667309266403340) (lf 1056863) (lf 1056863))) (node (node (lf 12416393365) (lf 117660831105100) (lf 12416393365) (lf 12416393365)) (node (lf 101717107875993) (lf 1116985074618105896) (lf 101717107875993) (lf 101717107875993)) (node (lf 7986815079) (lf 1004423673115541524) (lf 7986815079) (lf 7986815079)) (node (lf 3391773) (lf 801722102096216084) (lf 3391773) (lf 3391773))) (node (node (lf 6509830173) (lf 756683907336044560) (lf 6509830173) (lf 6509830173)) (node (lf 42336231399437) (lf 1135001672419475500) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194343) (lf 1826920) (lf 16175194343) (lf 16175194343)) (node (lf 3391821) (lf 134151425392676) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 155659) (lf 3490139) (lf 828753595599355942) (lf 155659)) (node (lf 1400995) (lf 79169937899536) (lf 1400995) (lf 1400995)) (node (lf 16175079631) (lf 9298239971626505338924) (lf 16175079631) (lf 16175079631)) (node (lf 16846332147) (lf 122609640030278) (lf 16846332147) (lf 16846332147))) (node (node (lf 42333143932933) (lf 89619861962768) (lf 909828286778523704) (lf 42333143932933)) (node (lf 11611234443) (lf 8264916047727113371672) (lf 11611234443) (lf 11611234443)) (node (lf 104576584825608357357961242) (lf 1008919572671742028) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712114361) (lf 11945787400) (lf 16712114361) (lf 16712114361))) (node (node (lf 46732801155093) (lf 1008900885470511148) (lf 9003074068540780544074) (lf 46732801155093)) (node (lf 64324987412501) (lf 1080949679992504348) (lf 64324987412501) (lf 64324987412501)) (node (lf 12987084341976450695200) (lf 122609640030216) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067577) (lf 7453313345080875483148) (lf 8658067577) (lf 8658067577))) (node (node (lf 51129237020685) (lf 123156241842260) (lf 51129237020685) (lf 51129237020685)) (node (lf 102816283967642) (lf 963862685006069800) (lf 102816283967642) (lf 102816283967642)) (node (lf 8255266891) (lf 14966636582) (lf 8255266891) (lf 8255266891)) (node (lf 3195179) (lf 134150351650836) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597587) (lf 3342691) (lf 11409063978) (lf 1597587)) (node (lf 1368103) (lf 8264979093723850162192) (lf 1368103) (lf 1368103)) (node (lf 102158438020455122562727954) (lf 131948912148532) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528306044981) (lf 115455701016658) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 774698310208405636) (lf 878301993096364056) (lf 15838576708) (lf 774698310208405636)) (node (lf 95119232770189) (lf 9150422813661565763608) (lf 95119232770189) (lf 95119232770189)) (node (lf 9224371956382669815962) (lf 1135030259721961548) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250203) (lf 14764703752) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838675991) (lf 123158389325876) (lf 5838675991) (lf 5838675991)) (node (lf 101717107957911) (lf 981870486714220572) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925349) (lf 14966423564) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 990868890010025996) (lf 3162371) (lf 3162371))) (node (node (lf 990879889489084564) (lf 1135030264486920288) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11953940565910645915652) (lf 837764092583641132) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129722466349) (lf 122607492431922) (lf 62129722466349) (lf 62129722466349)) (node (lf 3522871) (lf 9002956945263654748180) (lf 3522871) (lf 3522871)))) (node (node (node (lf 90169886736517) (lf 3252619) (lf 111062620389426) (lf 90169886736517)) (node (lf 31338833174565) (lf 8265105194513416765456) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327135158293) (lf 1135039055815114804) (lf 64327135158293) (lf 64327135158293)) (node (lf 138555110105316) (lf 909804095508938760) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1695887) (lf 878304192388087836) (lf 129757136912476) (lf 1695887)) (node (lf 15973302414) (lf 9150566928849641881624) (lf 15973302414) (lf 15973302414)) (node (lf 53332555702301) (lf 1080987063388209236) (lf 53332555702301) (lf 53332555702301)) (node (lf 141304224719085) (lf 1062970465587003400) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 18143619751945) (lf 107214866579514) (lf 18143619751945) (lf 18143619751945)) (node (lf 3825655833) (lf 7895981175048344272936) (lf 3825655833) (lf 3825655833)) (node (lf 7047258149) (lf 1004400583371014164) (lf 7047258149) (lf 7047258149)) (node (lf 3293453) (lf 6789140490831622602772) (lf 3293453) (lf 3293453))) (node (node (lf 1826977) (lf 6198808649475800924176) (lf 1826977) (lf 1826977)) (node (lf 99739700883462732043010058) (lf 9150404810258172526636) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9298240007368016167084) (lf 1099000916973879352) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3293509) (lf 828752495953510436) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2885804043) (lf 3359103) (lf 129754720993336) (lf 2885804043)) (node (lf 7046897705) (lf 9150287705672744402968) (lf 7046897705) (lf 7046897705)) (node (lf 15101255833) (lf 8855446061760190873654) (lf 15101255833) (lf 15101255833)) (node (lf 9150697582724241866934) (lf 90164517175304) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570453523) (lf 92369916166184) (lf 120953259130948) (lf 5570453523)) (node (lf 92487031301390908245950482) (lf 9297915703657241051164) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123160135155868) (lf 9298240000213807661152) (lf 123160135155868) (lf 123160135155868)) (node (lf 974959) (lf 8707601870102859120652) (lf 974959) (lf 974959))) (node (node (lf 3959660571) (lf 131952334995532) (lf 3959660571) (lf 3959660571)) (node (lf 101717040758936) (lf 8264961092519480180776) (lf 101717040758936) (lf 101717040758936)) (node (lf 16040911015) (lf 1099000914557960212) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 101165002326036) (lf 3359007) (lf 3359007))) (node (node (lf 270353) (lf 8264898028930557345808) (lf 270353) (lf 270353)) (node (lf 59929625468997) (lf 8855364991469339918380) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040911055) (lf 16376389748) (lf 16040911055) (lf 16040911055)) (node (lf 3490127) (lf 90166933356580) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 11140644902) (lf 1138821)) (node (lf 88255274414894044227608610) (lf 1008885487811067920) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1974417) (lf 1008906378532012084) (lf 1974417) (lf 1974417)) (node (lf 16577880243) (lf 129749620613190) (lf 16577880243) (lf 16577880243))) (node (node (lf 81000834017453136398098442) (lf 963877532305375248) (lf 9002956965054864048184) (lf 81000834017453136398098442)) (node (lf 15772115115) (lf 819738698689445912) (lf 15772115115) (lf 15772115115)) (node (lf 121510733439131) (lf 123151745450060) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615731) (lf 101159633616904) (lf 8389615731) (lf 8389615731))) (node (node (lf 83418980840616371454885892) (lf 1080958476085649452) (lf 1098993765584797778) (lf 83418980840616371454885892)) (node (lf 64324987297813) (lf 8855256896282189807644) (lf 64324987297813) (lf 64324987297813)) (node (lf 17248821469) (lf 129749620613128) (lf 17248821469) (lf 17248821469)) (node (lf 8658034801) (lf 8707691942095406694412) (lf 8658034801) (lf 8658034801))) (node (node (lf 10478164982626875817996) (lf 138551552344148) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1126002723126591642) (lf 1116985074618368040) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15906726091) (lf 1004418176765280294) (lf 15906726091) (lf 15906726091)) (node (lf 3211569) (lf 990873288056537108) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409359877) (lf 3309929) (lf 120957688315946) (lf 1409359877)) (node (lf 12282306727) (lf 963849490866470928) (lf 12282306727) (lf 12282306727)) (node (lf 133605092909203) (lf 123151745450036) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434676557187077582389300) (lf 120953259155548) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1171471) (lf 927848735823216664) (lf 15838576710) (lf 1171471)) (node (lf 95119165653132) (lf 981868287690899480) (lf 95119165653132) (lf 95119165653132)) (node (lf 68725987057755) (lf 1008919572671791182) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 111055641018376) (lf 2072701) (lf 2072701))) (node (node (lf 10268893331) (lf 138551552344116) (lf 10268893331) (lf 10268893331)) (node (lf 100617327796375) (lf 8265105201110486532124) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925351) (lf 909804096918732812) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 990868890010042380) (lf 3285391) (lf 3285391))) (node (node (lf 270363) (lf 5756068777307456864272) (lf 270363) (lf 270363)) (node (lf 12027736550504854511682) (lf 963864884029063212) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 110016382146554406048989228) (lf 1062947375842844722) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3522875) (lf 1098959680724336660) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764803079) (lf 3449251) (lf 134152364916786) (lf 4764803079)) (node (lf 2751782921) (lf 8855419019271705673744) (lf 2751782921) (lf 2751782921)) (node (lf 64327135043605) (lf 963870381587398710) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147479) (lf 738671705165299720) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973577) (lf 963877533110681628) (lf 134156257230956) (lf 1140973577)) (node (lf 368657) (lf 9150666008041444212760) (lf 368657) (lf 368657)) (node (lf 68725718556701) (lf 1135039055815114836) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345131228) (lf 6789068428839538032652) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10330428896601853558792) (lf 1008913531397734458) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825639465) (lf 9150359772062875484200) (lf 3825639465) (lf 3825639465)) (node (lf 7852564549) (lf 122605479165972) (lf 7852564549) (lf 7852564549)) (node (lf 3178773) (lf 8117306064141126238228) (lf 3178773) (lf 3178773))) (node (node (lf 1237135) (lf 702640712344371216) (lf 1237135) (lf 1237135)) (node (lf 129207314800843) (lf 8855274919476792344620) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135039063399366828) (lf 1826886) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3227975) (lf 8707691955289546227748) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10403029131) (lf 3473791) (lf 945857082321043512) (lf 10403029131)) (node (lf 101166412513444) (lf 756688305382555672) (lf 101166412513444) (lf 101166412513444)) (node (lf 2040033) (lf 9298276005921082507318) (lf 2040033) (lf 2040033)) (node (lf 66528306077753) (lf 828753594659684360) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013707411) (lf 1008913530189774888) (lf 134148204068932) (lf 12013707411)) (node (lf 133602945163411) (lf 774704902915325980) (lf 133602945163411) (lf 133602945163411)) (node (lf 138553499295900) (lf 81370235961352) (lf 138553499295900) (lf 138553499295900)) (node (lf 2105595) (lf 747674510937079820) (lf 2105595) (lf 2105595))) (node (node (lf 10537361555) (lf 138546787221539) (lf 10537361555) (lf 10537361555)) (node (lf 1116994424628641944) (lf 837761894768394280) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 66528037642341) (lf 1004403882979688484) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178789) (lf 7748461254658811691028) (lf 3178789) (lf 3178789))) (node (node (lf 10805813393) (lf 774698304234946576) (lf 10805813393) (lf 10805813393)) (node (lf 12249124504285601153036) (lf 1080958476085788716) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584211049) (lf 122609103093828) (lf 7584211049) (lf 7584211049)) (node (lf 3227987) (lf 8707773020082839044132) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 129753513033766) (lf 1138823)) (node (lf 95119098552453) (lf 819734302119346192) (lf 95119098552453) (lf 95119098552453)) (node (lf 50033618231379) (lf 102259682132020) (lf 50033618231379) (lf 50033618231379)) (node (lf 9224480056519836713138) (lf 990902975072010314) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95117487743115) (lf 1080971122617221136) (lf 1062950674377801784) (lf 95117487743115)) (node (lf 3020251149) (lf 1080947480969248792) (lf 3020251149) (lf 3020251149)) (node (lf 138003407855819) (lf 1008923970718318668) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255135803) (lf 990893079265738760) (lf 8255135803) (lf 8255135803))) (node (node (lf 702645114753925252) (lf 107214597963828) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11363716797751741415444) (lf 963856087936237596) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 843877) (lf 1004384090159480844) (lf 843877) (lf 843877)) (node (lf 1056881) (lf 111060070252556) (lf 1056881) (lf 1056881))) (node (node (lf 121506572230805) (lf 1117010368419266646) (lf 121506572230805) (lf 121506572230805)) (node (lf 581699) (lf 8855419032465845207080) (lf 581699) (lf 581699)) (node (lf 16846250187) (lf 93464864260138) (lf 16846250187) (lf 16846250187)) (node (lf 3326259) (lf 945837291111759892) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2483134469) (lf 3309933) (lf 93465468239914) (lf 2483134469)) (node (lf 127005875314855) (lf 1116971880478769168) (lf 127005875314855) (lf 127005875314855)) (node (lf 1089988771729391762) (lf 1080981565829988404) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434676557187076642734132) (lf 129749620686943) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 9731956875) (lf 1080971123154092056) (lf 13556842570) (lf 9731956875)) (node (lf 1062944631225090188) (lf 1134990677303197720) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51133398294557) (lf 8855446074954330406990) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419804) (lf 129749620391944) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282159251) (lf 927848737836482614) (lf 12282159251) (lf 12282159251)) (node (lf 1107986675685277846) (lf 9150593952646429409308) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1925315) (lf 990868890211549196) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 9002920912068589207564) (lf 3350935) (lf 3350935))) (node (node (lf 221207) (lf 6715299469142098378768) (lf 221207) (lf 221207)) (node (lf 1663051) (lf 1116987273641361452) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 101161445654584) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440961) (lf 747687705076613156) (lf 3440961) (lf 3440961)))) (node (node (node (lf 91269532598407) (lf 3219847) (lf 1098976173398753330) (lf 91269532598407)) (node (lf 57727112241161) (lf 9298239956233342550032) (lf 57727112241161) (lf 57727112241161)) (node (lf 47834326425623) (lf 1116992771199696950) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 81368424022024) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956877) (lf 1116999920441557020) (lf 134148203790404) (lf 9731956877)) (node (lf 925737) (lf 756690502795198492) (lf 925737) (lf 925737)) (node (lf 105181121531399715726983196) (lf 9298167937122211463254) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1139548161054703836) (lf 9002677717688710758412) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10268893333) (lf 113260637044812) (lf 10268893333) (lf 10268893333)) (node (lf 66524279119897) (lf 92364077432872) (lf 66524279119897) (lf 66524279119897)) (node (lf 15906676901) (lf 1004413777510744084) (lf 15906676901) (lf 15906676901)) (node (lf 3408153) (lf 91269397528596) (lf 3408153) (lf 3408153))) (node (node (lf 1318945) (lf 6346436645261274316816) (lf 1318945) (lf 1318945)) (node (lf 1053962173196812426) (lf 981879282807177260) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211023) (lf 14966997074) (lf 7584211023) (lf 7584211023)) (node (lf 3162443) (lf 115459727441956) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13624270987) (lf 119859854393379) (lf 1098979471933341752) (lf 13624270987)) (node (lf 12349415590) (lf 9150341748868272947224) (lf 12349415590) (lf 12349415590)) (node (lf 136354475983000) (lf 1080966172667117626) (lf 136354475983000) (lf 136354475983000)) (node (lf 13872496543863466164280) (lf 1062940778772611080) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013756563) (lf 1135014319756378152) (lf 1062970465587003462) (lf 12013756563)) (node (lf 1089971177395601554) (lf 8043555121041219354652) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778327) (lf 122607492284424) (lf 778327) (lf 778327)) (node (lf 2056439) (lf 8117333081340843999244) (lf 2056439) (lf 2056439))) (node (node (lf 12550627475) (lf 981897981551394894) (lf 12550627475) (lf 12550627475)) (node (lf 67623924949035) (lf 981877083783921704) (lf 67623924949035) (lf 67623924949035)) (node (lf 13282196226605860044840) (lf 1004413778584485924) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3309861) (lf 9002839851673342902292) (lf 3309861) (lf 3309861))) (node (node (lf 15100813457) (lf 774698306382430224) (lf 15100813457) (lf 15100813457)) (node (lf 12322920488879339945998) (lf 8855401020266358947884) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17248952557) (lf 122610311200836) (lf 17248952557) (lf 17248952557)) (node (lf 3359063) (lf 8707854084876131860516) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p37383 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12aa254c505095112b628284aca27f0e9489f524d86d6493290cc55f2431481e1d39206a3df083c8f7526f8ac247228cdc211233549b60aa926b903a1d8642b8760a4d301141d75267822e475c1d752658f5a201641188048f57215c3d552638bd21802930c28d071d497e0bd81aaa4bb18ec425c3af0f9e212a92dc0e7242549662b88692a4af16fc2e28544a4ab061409352538e160b240ee52518196031c01843af873a0eba927c01d0a6602d2926c663249704ec19f524989f61c842875131830644c2923c7210996043491491b5248510fe1d3843ea48b030c8b5524383ca05bc0ca5241889e43a291fc457089e43aa91ec71909fe48dc20f8807101221c443388191002143c0dc8460a4771c64265922903ce48e641281950edb1f143b6523782ea1a7c20f848ea46b07ec0b552338d520e428fdd1fb1fd63d4c2248fec8a2713ec28952318bce17942a2522f82760cea916c177006148ae40e885590ae2152914c4fb03ce132c287522786c60d941a88a749e7f0f941f98f3ea44b3ed4879844d2229484e1ce8045022a475c1d7443f8c3a10fa5b9cb732425488e0bc80a10355488639285c90db1487e6b78e35089a381a90ecf8f21961134858443f820610fa90dd21b167e131c593521b899613546564f219e423b642268f1aa433012c15a80b4a42f07240e8816a96e70d841a78b72a42b073c0ec816aa4272aac1a68a7ea42348040fa81d1035d483e07c8440a41b141c281847ea4170c0c904c031052a060c1ca52078a0a141c21d52058ae215bc3855203851a0e42177c20905dd48060fa816aa3ff0e9c07c843ea3fb1aa41c951fba3f63d542228f56a3f7114c2268ff8a33f1c948cf51f9874e10fa8fbc56900ae15f403291f5906e1d1e40b8746a3e71aa41ca51f182f606c28f7c5a3010a0a628f6c70f0c561b0a116c20b0ac208b28f5cefb05423c9a7a3c54d0af93cce1668f2b8be217b42a243ab873a0eaa60dcc1b1e563cbc1f28f469e57306c79583e31e653cf62a683ae9e570fa460dcf3d1e720fbc7954aa1a2962a841a7836518352a868a58aa106a22a5a8f4c04d0239479e6538cb3096e32aa8f2c3eb07ce43c28f1c20700e60a2a8f0c55307611f3e40b87cea3bf158432351dd809608928edc04b045947661ce83f1031e45d48cc91d78fa21d6e3dc875a9d933b24768844b1d75475629785310d69474e0888194848b1c0412282d2908b21944338844a3a31c541cc451189f61c7428846e1814e0284370805b0061473e8d987230e15473603982888f3721743cd51cba39616b42d78caea3972f842d58c0aa393082c026822aa38f151432085cca38b040c22151c38e861f228e0c03b075946fe02580b4a37b01ec1ed51bb82fa05e41ed51b98a0e175c018817703b946de27d8511032646d640d876790ce1d9a8d9c6a50d461512114c4b917bd02d61058228816302c400b80b4a36301ec1ee51af8b3e0f741ec80290d5615128d6c6a709d21b728d5c07b07bd46a627486dea34f1f04410c8231041469602491450061468e34f817507094686358919f8bca1c2a8cec5050d661c2a8cdc61d02060bfa0dac60d0a8a197c32541b3836607240da5199861e115c0738116a32f153c10d51958ada01641de519384324646031918f8ef21d0e42f8742a31b080c3bb87c71062086c1d786310af9462e354870aa3131c9436b5187907a1dea8c2c7ff10e21d728c1c26b0431460639887c6a2ff099414e8218a2fb02ac0ce81a303b945ee1d685bb22ef1f2c41ec84f10791e368bb878ca2f319b40a3833e8fbf1f7c8bbc85d0f8d45d62ab804508ae0ec28b9c61b0d660c028b8c559062e08723acc77d10861d628b7c763104621628b6c1cd03960b443828340a2d717a416841278d4e12aa090c127003204828b4c079015516f61d291688b7316f429085b8a2d3168c04283dca2cf41bc13a901ea2cb14942bd514581ea03cc0ee4833841609d4112478390661e0a891c5090be6101a370c19d034602840ee80f322451b7e36f86f70dc1448e10680ad006206740d191228f1708448a2473f8e7e1e2a3edc8170fb51f4e42e87de8e631cc43e95163827607728b0c7d31067217441847f990ba1e32003c0070006162c14447f7827a077239bc7370ff11f962be87358e6a20ca3eac7350fa91e4e3f1884f0fed1cee39d87928f0b217c3c2473b8e761f928afc85d0f051e464278790a2bb082c116515b81f204922ebc141028a00c22e9c5d70a5e174a8acc143027e00c28abc139026e00c28aac6a702fa12aa8a9c7b110e2218a8a8c0f705fd453e37d864f851e0b3a324c64f0a6219228a6c35b068e0d5c5b9514b86b60d1c1ac8aaaa2930aa4153829d1e05451e155829f2075451607b861305fd450e0e581d1036145068a0907907ce42328a0c3eb07e241d289fc17902fa0f7a89ed13d21220fcc83a513d87da0f9c83e513b87e6429a89cc1cd03a606c289bc451088a425a89ad1351e4e0fc4867513587e60fbc791512d865a0dca10cc2030431449e8969126a2673c14772830d1e5144b68968fe7060a415a898c6f705260e52897c96b083e259a896c30906263f12895c3a7074a42c486190cb21a20f8c241896aa25303dc01885410601449e7e6904b061a41c2892c6fd00b6448e02e81dca24309d4160511f8092049288ec1f30731) (ReplayFast.packedGroup 6 0x4b34612828d25be0b341ca823b0d5a1ac42a293018b8e498a966c7210d364b328a7cc491862310c49a89332602453c6125301a5ba0734980514f8e421a6c362911d0b4e0d1415e82c124c60a0c147821f0df21bf41c392d102da2a840fa9157229e0772982c72726071aa436e526182f6498496e81af01ee4942980c17b24c20a3496e81ab01ee0adc02692509887133425a8c5118861c942e491aca5ff199438552fd8d5a0e4c97dc6170e154be6026915ca5ef15f497ac7350ef14b760bd92dca5e7010404c52f18d620e52977c6a709ca1b72971ca1b25c64a161709284a5db0a3495392eb83a647ca974c16f032d15460f18551232d4b8e6188b111892133c50d808b03c64b842fa872124ea0b5c5df92e318a24b9e39292e58b92498a971cbbf10361d9c0f18551032e30940b68171051a310c3598394a5c3286c1708c4ca5bf0a3437b86fb072a074c95352dd851a4a9c96dc70107294b660b7869b070d4b5e0f987210a251fde28387f6a5ab1b14969c8490f79466608d81190061453e8cc914ea59b1b1488e85a7229f0d142f486010df2453c9668aa125a308dc967c34103ae45aa966c16b0502087c8ab528f816e070494752bba55a4aea965c51324d60562964c2cb05a217b414c52c7832e1d9c40d9248a58b1e043e852c383f64ab4960c1d702d54afe34f83c109214af614885a4a577030c1a28aa1257608dc10f8276a5770d14550823705960b441478705257345641a052b78d6612ba95ac10d02a94ace2e38544a563029404f8030a55f13dc25645518d3605bc268871303ce206440d87b10ece21241c381970d8a1544035858b011616dc41d87f905114ab60fd80e2a557012405642f98d5a05fc17c8396a553030c953c28d059d4a962d5871109b205c434c83c10d8a1ee424852a38d8a1db63b6886ca54305d434f8386a53f05d4248529d82760d0294dc55f044d4a660be84aca52f070494ac5df07fd1ee63dc886aa527061c35984aca52304340ca528f870e0a0c167528d83ce49d2945c7c12513208428947538ea61f02943c0c3059d4a162098c4ca507030c9135281a34e49d291ec721247949fe0cb927da36a49d293dc6a7095949e639787c6a4ef1d8c3e0523d86c2447291bc1710d32107c24752278bd20b3a905c5f3059d479639b87cca3c31a6424751d9a4ea1b148e6c8491035471e4109272a38320a440c51b78e721dc28d7c1c71059467e2ab925ca333046c08c9250a32f1c4c2689274a2d31ed438984d1104249d2055d1690156463606382caa2ff17a416647b78f6e20928bec1030c3a0c028bdc015004204922a8c6c30aa21b128b8c21124151b8602486e0a253155c8c64f3d809245f25b9c55d238d21ee1ce917a90f3195c91e487783ce46da287c7190a1d21d6108912890e713f491b487187da4792437c03b1e79219e352919e90cb489c5b9485f873a478242ec39d2381215e02291d8909f16448e64847808645c2411c203232d205e1d291ae901f01148cc47c58a9e45fa10ac20304290a1e10382868517081c1454289840e0a221eac3a107a90ede1cf83b6877b0e7c1de4235840a08d2118c205046108ce102823287a30e841e8421b8406086a10bc203042d0a161038284843b080c10e42f184120bc21d6c39d07590ec61ce83b087730e7c1dc43bb873e0eea215c3a3085510c61d18430885b0e8c216448d89fa1232248c4fd09210ffe28083fe8edf1f143b747c38f8a1f0a3dbc7c50f6d1ebe3e287ae838f208c0e3476b90461daa3f7c8230fdd1ee6411880e8ea7208c3a9476390461d8a009c7b900251e063dc87808ea31ee43a847498f721d223cfc7b90f3d1ce640b87388e9f205c3a747ed908e1fb2078c85701e11ff642b87fc8f47215c3d1480390ae200a424c86710c9202643388088ff7219c3fd47e790ce1f9a3d9c8670f651e8643387a0905321c4414473d90e21cf2403c871100d1ffe43887fe8fd321c43f447b190e21ec23d3c8710f4d210e4218848902b210c40a46a1909e1a82409c84f10251f8e42787e28f33213c3cc474d909e1d323cbc85f0f2d1dd642e87748e5f217439747f390ba1fca37ac8770de9218643d86f4905f21cc37a482d90f21bd2415c8750de920a643786f48d432184350452b905614aa413c8290a551dd6413852a8ee720bc2954771905a14aa0e3c773038d1dbe3ba81c68eab1dc40e3473d8ede071a078c75501e1004e39e80128e731ce400947338e66004a397c72f0025123e27e848e88c313fc230446389fe118a200c50108010f3e1d083ce87a70e841e943cd87420f32217c3a3085d49d627d850e8a1b13ec28652558a0a4952939c1f32491049e2828126a41f0e9c90751db8416476a8eec20b23b949c60f88510a3c716448f14245819609128ddc3a5237546f61d291bca38b18748e251ab874a46aa8bac39d22e945ce1089172a3630e948d85195873e46528aac4e922a920ce02688328457082c115422584160892113c20b044d101e2848406894f141425343e1874a0f821edc3a507b50f661d283d8a2a308448a8443b874e10ea124c20d04910a66107829885f7084417d42ff84220bfa221c3a7088510f61d3843c88d3141c234514f818e453a181c21106050bf610882fc8603084418043dd874a0f721efc3a507bd11061d38440895f141425744ab8a0a)) (q (ReplayFast.packedGroup 6 0x191aa2ed15f0465516e00f80aea8b3006401380aca8af0ec48bb85b68c77112c31d42ad855a0862a2ac48307a5461e8c385b6a8a7018c8fa857aa8a320c42bd544f8ad215eaa26c61123f1512e1a789f8a83b507410d54498a2a06baa23d1c3075d51160238c250431510e01d83af2386018aa13c047284d51063ed87708f1b1e341d6543f8a6e1752a1ec5370b9950ee2ae86450a7a1732a1cc12f270645be8b78154a86f17d42bd54358b2e46c2a19c55d0daa1912a18c49308754f1e9e38b5aa4b7115c92d5429808e50a410d542f80ae01929d5c04302a2099c9d546478a7a191a9e7c14b279d50b630891fea85700540108122a8531de439a93caa84f309410d542580ae05440325417808a0ebca0b87c8a8475064411542180d60252a0fc2a9043150763bf941b8f9e0eb2a0cc5690ef2505e39a94158bf215eaa09c805105950462c58774a81f09d48e4540d957a0d3c62f5289a5121eb2a05c54f25ee208aa04cacf096a2b4aa03d18f00c950168c78218a8071f5439954018b2e46aa9ffc01f01594ff62b483b6a7f7124c8d553f980e616441e953f780da02629fac49309d94fce22b83aea7e31d8c0aa53ef8efa210c31b53ed8c2219129f5c1030c3a0c0a9f4c5970b994f9e41e85b4a7cb0d3c5e753e38bf216da9f0c61305f94f7e2af82b523b54f76035809890f7154c43d53db881a46c29ecc51509ed4f5e3a6877aa7ab1a3c1b953d38daa19229e8c6110daa19329e7c67106e54f362b4805707794f2e2b48f46a79303e4091520f8c22483a9e3c34d069e29ca9e2c56104554f0e34d8828a7831e9c3dd53bfa58a08629dec20f041a0b3221bc43708d14eee20f83c10976440a9dcc7290c014bee30d92faa76f1964173834b06494ed634d86c48c9f00c4928864e842b010c10a53b38116078c0cb53b1859e0b44148823b0a894ebe9158682a75b1be43828600a68b07c405c93450a254eae032918f04354ea60978719274f07b4935d26b02a94e960c386b309554cee389933a817f02fc0608030a24b1bec89282d0a747196c09a8328a74313440cb539f825e195c230539d95b64a8c557539b8ab60eba9ccd39904e2098c7ea53999d42099473553978a264e4c3d7c7af1049469603c820f23494e3e03c80b2a3974e3c8e58c06a6db0d549b65395979a4e4e1aa812d0cb20ca2771c2ab05523b8a9c8cf17054e3f5a9c7d1cb19de16c4655538d8f560c8a9c5c6572706216441088050a2606e423053898d36177c4145387828e11a2935d26b0a254e1634c91d8a707195c33e5381825a04bc5e4536d825a4db29bfc1770355442660d887121c20fcc884537d820203f40ee537b899a133c25a8b3aa6f32a542d58a90a6ef4ddc2d78ad8a6ef16c42d68abaa6eb06c48f8817905314dce20685bca6e3133426784c716694dbe096812f18ad4db638c92cb83da4b2a9b5c5ad0b562f929b4c015003e02ca9b3c1eb0e2a0d641cc536582f607729b1c17b07294cce09a9332a6c34cf4893535f8f661ef29aec17b23f9289e1a38a26a6b7184c325535989d607e48f8476982e212fc8e9476582f64c1a0a9c0cb04820b4206ac16f03c61d940c880d501b61d543b081528ecb1da43b287610e7a035c0a95347a68e060417d53578aba191a9aac5f326694d4e165935183ae0d0a9a3d19b268e0bf29a7c41b2416033c2f991ef080d465e0f39196a69b1a64362534b82aa0e143d9875e967f4d2c59f84d919594d2e26884cd164d4d2637f86670cda47fc25553478c3612aa8b9c6ff22e60cfa9a2c3ff103f1fb440f534385ce468a9a0c4c903da4cea99fcf2901b63ad299ec0f705f54cee93a91cda39a1b0a430c7af10c1476638991d8a67349441685337874e0e94254528f8bb24a3a99ac0cf05a14cce32d8326a663008408e532f8c6604447da532d8ede1fc2995c18103b94ca637c86fb263d1db63b68196a54705bc34d92a3032d4c9e3b08754a64b059c09053238eda1b0a990c735104d4c7611b82cd05961c1498e531f846e0b4498ec1d70681482e067920aa6370eb498cc0950ea21f4298bc57d262b1cd43e45313845e09fa988d1cd24e94c3e0be84e703614c36297853d0c954c2e2b0822696230a4c58853099006207295dc1f503613136404881a98931dac3e04c318ac2192a612d2c5075d286e38092a69267286c20b8932977f1ffc40c851296cf0904588c2f3006124ce50d8415189a286c16c8bbf018624cc588893583ee029c0714933989a0b645df82df16ce31240f98c310e3a286c49a8933099e49d440d88250ece1f0c61292bb22394c1e14691f2984b030c49a8933010e4ba461292a9051a1c041658395047205fc95852e38186038a970c0a323714b760bb817900614aee06192baa59b05ec8f952858a2649ac0ad52618df21bfc36e4c438ea2210250dca1b250a310a628c3c12179310e50d92e105ae2efc2f48c4318a2453e39285c90c01310e62492e325c21c8450d81ef05ae2efc16e8b671862310c93a88250f86206c42488190f6224d4499914f01524b349838c2525ba0734930530798924b8c9708721143607bc16b8bbf05ba2d9c6188c4324ea20943e1911d068a1a6c40d88490d8a169c40c87b1229e4b3405080a9126a24cc93186f904fe4b4411c8aa10062046490852cd989230c462185e9126a24cc0d481a1034e) (q (ReplayFast.packedGroup 6 0x17e40718d0b01b612123a2c0990d77062c277463587da162403685030a0a1f443e58751107a02642dd818b09e31adc278458d8ad618d2294c5030a0a1424277841b0316034404d44859492295c20f8a5087a3153c8c143b58a9e08621aec659105106362cc829881db35f46c68d831afe112c1f38bda81d70f9c1d640d3a9d6002a05ec1ab09e1002e0058d52801f059c906400b876a527c6f387030dfa53146e9839d0a9a01041f8800b001e387471484450c0a0ec43e380bd0eea080c1038d7f1b46543436b8e270d7a25da05ec5691c15003e1f880411bce15341ce94c509f201b40698e35017a114443787c70fa21f2439887d30e921cd41e983d1090a09c4707856900ae0fec00783bc81a70fc4020844528aa1f7c1d840bda98a343a005c00b012753146ef400f8afa0194339867528264e7a005c5290a4a0ed4a4f8dd307e201046f3854d09f211141d887c70fa21fcc3a880bd1c52342c1ae842f001e002c07580ed191a17842c68d95012603640699443012a09ac139829b1afe20cc6e140d9a65a0ffa049c3f10082063406c80928b1b1f1c8af858c86bb0fc4020854d088a0ec43e3873106ba5224705463580aa163612f823286bb0fc422284f906ba178434e83f10082153422283b10f9a210c29484b70c6a19cc33a8829105a20642c681bb0a2516363f783fe86bb140c64b40bd876a527c6e983f10082379c2a6844507621f1c3f985290a4a01b42c48591090610ac217800b017a39046d4950d1b1a346c3e487350fa21e043a483f1008215341358375104615ec3a280650e2e0d7ca1c40bd8a520ed46e9844507e201046f3854d07621f1c3f98483085e10ac00587c90e6a149405e835d1a0a0dd62a6826b0af90d762a683b10fa21d2433b835d0296059c681826b00c90d7633b85030a0a32949d48ab6817b527c1da8dd3088a14a41f880411bce15341d887c70fe6120c215842f026201b4a3587c90e6a1f3440a88430fa21d4429286fd0a061c1c28280bd24ba18d42be86bb06ea0d743498345158a331c18c81ed27e21e921aec5030a0a339c56784d106ba4b2c030809286eb11f466540bd8b2216246f38677017a059c6e68d772a1a366a05ecde70cea19dc33986710a52120c21780e528d616346b98d7719fa02f4125825f06ea0cb46b8458d8a0a47a40c584e30c5630aa05ec58d09f2163c41688051042120c1f5806d0a061414284842b085e002c09880ed08c61d1428980bd19791d160c680d90e8a024a1dad49f0769109e2818509288615ec06885f508350ed61da80411bfd0ed671e94c51c5a379c2a58e2100da258c6d28dff08960f9c28385050a12324c64a8c890762109c1e483b50f8d258e03683a11c7a379c71d83ed298a38b42a585070a0a37fc689844b10ba324c64a89631c261f1a6d2c203040e361c6d2950d8abe0ac497c549fa93e378a709c4270e5e384c02b8d12876b1f4c1d083d10e5e0ed4709550b8fa61f1c1d6550583b6140c0e7850901c6106aa4fd50529921c0ca85949f1bbd540e2818505097e540aa4fc445293d542e1f594c9010e1c0c28181cf03aa14146fd8483293e329426581b11641542602080992a0f1d443e883ac8b9f16642e75505a992021c70e8e211bee0fc42228503039e07542828c95192e12e40d88b1caa07132c652546b890651aaa80c61329ff03dc180421d8ab60872a7ec5050a1246f2a7dc1af016132362828509191920ae42a882a8e8b1d1403154f9869e3052a7bc0590ada0eeaa7ad22b0d0153ce09781ed0e2653c69369274a87f14b4a1f54ef8daa539aa76c3e7076153ae04394c78a06073c0ea8505298d53a61d892c50439539e281850509d9117e2828509010a168c1f043fd8c260c0205ec45f08ba0ff41fd91ae817702ec05e872ea9cb4b4c36054e38ac2476aa70c5070a0a530aa6fc3f10761537607b8122a9b7184c326474d809a08b23a2c74d0e89536696986c2a9af00d406d82a729ab501403454d38a7a1752a68c55f2391531628385052989533e07b91e8a99b1a4c90654cb829648326a3c457089a351c69e94c98c22481aa63c1ab09dd531607c843ca9870e9c8e254c1862e086aa5fc7c90e6a1f443a4856900ae15eca5ec2db00c552ee2af92f8a973141428494b78b2e0f62a5acbe717c212dc5ef46c78e261b1a59acb35096e2cbaa59c6b3030e0e52a2bc5890aa6515aa58c20d041609e2a57c4fb099218a428794ada45619f28c5c725231552ae1b38340a9534c542bd54a7a6fa47e2a52c2712829528e02c8232a8ab01b41f594549cb33964186830f1cad396672c83171cd11d5e08b842f0fe61d5aa4fc41d0962527aa50c6a7094d527e253848307d63252a4ec4831929526e2cc85d0a93314e412454978b2e0f72a4ac5a307bd524e0a5847ea92305a40b081dca91f13b40be84f6a91b13b427b948b82fa12baa44c56900ae0eeaa43c32d0491521635486d8a90715a42be47858f0a1ccaa40c32d05fd51fe1f983aca8fb020c0428394a70f19b49c3421d808e0872a3dc03f00723932149c29303060e3aa3cc23305c61e643c35477804e02caa3ac7850ef151ce38d839928e3518433e546f804e02baa36c7cd076151ae077860b085d51a62ae864ca8cf0f942c485baa7a315749e854658d1e192aa31c68f0c9151863e1885aa8bf212c31e46478a5e) (ReplayFast.packedGroup 6 0x343a2854d079601141d787d10f02024c6bc41158076375c2a683cb288e5092069c0d304e23412069c00d0a9a0454023814d1a56002c1e583af0fa21e04069414d822a011c006854d1a3e354c1e583af0fa21e040a680d319e9053608a80470a9a375c68f8d5307960ebc3e887811b861f2439a857b0432015c16d9442822b00346eb854d022a348c56283cb008a33d41d787d10f921d2439a8424822b002c1e581151b861534005803d075e1f2439a857d0ce2384a08acdd71b861534005803d07960ebc3e487350afa15ec38b87d10e921f1c3f98731022a03a431084f9084e33f402b9489285e0ef4a2185df029a053c22e93830172214442d876f1052122c304842e884f375c6e1854d001600f41e583af0f921cd42be857b0f8e045407486211b1e0e7c13a84270e2e141c27c850917122e3c2ef845d10564e0a213c7f30c1210bc34e88ed0ee910966e1857d0ce2532ca174115801a375c2a694c90c42370c69e800b007a0f2c1d787c70fa21f2439887490e6a0454212857d0af61c5c6878057285e0ef49cf93830ffe2142212d4c904e2343a08ac00b007a375c2a683cb075e1f443a4811504e6343a08ac03d284a343a049c311043500366eb800d012601141e594c91a1e15341d787c90e6a370c02b8271084d024e0498d52801b003408a8d671bd5045608a800d084a180c1328d8a8c070f2c08a86030c6a53bc6c346358a0a50046658d7e8c0704541328425808a375c2a683cb075e1f443c08d79043252fc6824115801a375c2a68d8f158a0f2c02283af0fa21d2402581150ac208ac9ef824b1a3250946e641158ac21092006cd8f001a04542b0804b084b09d41154115801a347c6a980e91a3e354c022854d07960ebc3e487350fa21d6c34785030a0e180c21294930229180e2a68d8f1b860cb41b8824b282910966d6830b1af10036006826f04e2340a006c54d1b86003456283cb282d00360068d790a9a011c1d787d10f02507a006cdd7079611146a98425001a35e46f1804903524cb468944258076011c67e400d888a15341cf8dc30a0a180c31a8731084a1dd400683bd083e24aa212c5070a0a10842128c3c8c6b140c2828777043638f46c346038a9a160c2c48c89284635fa1e5c3cb1ba653242268dde879718d40218dd71b86141c28285091a36381c18b844f1bf610f490380e5004e180c29e83e11bee0f2c6844d1b8c6a010c0838dd71b86141c282850908ae487c1d391c5087a481c6dd80e5004e180c29e830b07c238a468d83cb8a9e080c1cf805723061ddc398872f0eea0f2ca444635a86e18d46c98d7d08ae36326c9c1070a0e14147108d9308ae487c7168d989b27141c2828d931bf638b613a843d240e00646cbc531045518d6a1b8dd7299237ec6c18d970a9a011431a8dc5020e343c90a91f68c6b53242298e2d0ac2011428285090d1e09d4a0986490456089c29e86d5002e012c14d8e3307c2351c70e83f30c6a0eb2a1bc44d1ba5504e2b09464a3ef483413981510ce247daa08d48927e31f6c3bf53e3806e50926e4c6fd0a06141c38392151b914ea601c854f294a0aa441c878107a14cb607b8124a63750dc20d525d889a53b28f3c68f08fd460e135821a9c8301141d787c70f36039c1779393242516ce3e5883d0b6538f60d484ee9c77359c36e4e218dfa1c1c3498e138a06141c083921508fd382e14082489bff1bf428185070e0e3726349847e9b8715a46eb4da58466366e8af87409b2b14f429885d49acf359c6b8cac51af1359e6b394ef1bc5359e6a9800b0a0a34bca0080931bb6354c5628de70a06141424182651a3e0a045c88b7f098e2e7268fc68f001d344e6de83051b5933be3a487dc99d71114665c3e32939323619682fc99131414284807b07c12b166a9822d845a1d144b1c1a90a06141427747a58db213ca3a2c00b1a5d14a61038549282108b638186fd0a521b743a28529045a1e94324874d08fa1c240ed81cf03aa048416782af03611e966f78de30d7a37aa116c7450a52002c6f387090dfa180411689630f4a378a4b1c70903b6141467585f91a8a0abc16747a592c617e46a294fd298a1e924b1c5030a0a258a52bc35912ef0554419d277073108b638486fd0c0201346f38707045a20cc34989770bf239046e6867705b230424bbc9770a061414675896392c633ba4bbce3b1c7a37242fc867719e120ce38481db10660b424b1c4b523cd1e9671384831c651d166b385291ada002c68f8de70e121c0c37e85030a0a14248de8d5f07d21b7430085f923cd14a600593df1a5d121699085788017002c22f870903b60b3a075c0270239002e0058de701a61dfc3e7803f0a9e374c0758dda81a700fc2a782a704ca0862005c00b008200d4684400b890a37ac069800b1af20a6ca5d400b8016021ca8240ed81a2106a005c00b01a614a431094c529ce17242e280ed25f2034a294c0d300161c2437e85290c0253bc6c694e70b9252ea294c00b01a612143a287a50a5253bc71447a5853637bc3a68d788a531e941f385288f4b53bc70345299bce153407587d10ea214a23a2cde71c4e362c720806d0e9a0a6c70283e71a32153406d931a890b034c0058de70e121bf42d386010e8a12123a7c41f18091d161f6858900da1524281850505564f8c41f874f0e891216a62808703b6141c0e785051c3a)))) (q (q (ReplayFast.packedGroup 6 0x46c479283f317c540f616f8b590b562d223c8c48521a51e1e06182ca8d731e4441545a9887e12ba242c4850b5217e499082a10d7215847e68fc104de0b1413c94a48d7316a424293210e021bec36c87050df61a4c15085f90a8e1ae43c3827f04960b14740903d205e19dc2c08cf1106e16c43e792148f0f1ae41508787204d515e3158cb08d731c1437d8693054217e435c826f174e0d441b2867716e229f481e813b058a0d0235cc2a10bf2409c162900b04b21ae2990c5f9264215847e6856104de2d5413c8bbd068e08dc5e653218bf21bec38087050db21a4c6078c0d0bf248265de918d8c560d6c838463d84e23a522d4d49f0b52121431e8fe4a0670b1413c4787858a09fa31ec7050df61a4c29985310e02435c837867704de1894111893306120c5482a8f8d01ee53fc17f8dcd2411189616c8ba68b5312147f286fb0e0a158434986250e0a1bec2b086930b51189686b906f0cee24cc1ac834715262f3c11b929c8b53435c837867704de2d5a242c63d0f0e121415085a922ce3f022d4c7870c7a1214155824b0a5e09d411185a90c4a51f43c890199e3e0f9478d46258c7a092c3c3848504ea088c2d482ab0f2252ba2d4c2a1055614bc2d4918d0c4a0f9478f882b2065189629785a9295e20ac7409457201116a6817882b1e3512162fc848517c614bc7ec83f307ca3b943cd8fdc890b17e4489891717c6092c29785470e021bec2b082750db22ef460785a9090a4064a3e85470bf22f8c48b89130e021bec36c8c0f0b5212148c69018890b42c480a86250c5615ac24250198b520f9480c8eab218615ac3129321283d1e1e3c3949f8ac23f928b3c2c504f51e1e3c3863d22ce158aa28c3e71e4d459e1a2824b0a8e42bc8b38eb30ad65144a4f47878f0e18f2a74c079015d1e1e3c38fe48ceb303c33a8bf6a9bf18cc3188c10839307240e980e2a9af43e488783e71e991e4629887010e121e4403c80b3015e0b1c0bd80e129ad4636297840323de46341ee54d787264d9419794ab81f60bfa3c8c39526c6060c05947878446092c1a290af22ce52ac759852f0f0e40ec3c8947d21820f9c7938079015e0344a654791905647bc79383e721811e1ea4f94cb0f0e034406d87911e4e213c057807b218118f631e94d70bf252941388e6ca94b14bc5aa8b83294a0a847ec8fc107ca20aca3e8fdca9af18f47f25451a996457c16d9450a99700ec02a858d1b36018aa3ec701080651f41ee486183ee06aa339c2d517c518f631e85f90e021bec2b086d90ce60a8435c825904e239e41628e808d732e0c2d88ba88ce717e42978be316aa303c12c82710ce640541f283f320321e6c779467397c65274a65943917ae1a6c75385610a5e151c2ec83e507e6218435c94d71db234b43398f04a9af1e6c75548619e52430c3cdc403236118f6a4e85610a8e42bc86b8f8d008a115c1d787c722be2184857949d1f1a01142a3856121ae115c1d787cd10861f1c3cd8de90bb208bca65943920aa181c18780e70c793906303919e90c3527c80f4673861e181c22b8045233e19cc4308e408ceb18cc5de463da33e0bc4177863d0cea1964720869b10c1532e2988701058a511c1ca832d01fe0bfaa57cf1b1de6515c72554ab849642bc8b394571d6552a6a5483aca8af15aca2b54a78f8e457c2c654a59dca0aac7f2549f8b1a3acaa4ec04d044951ee061946783ee038aa2bd21528ab0154a2e87c6a62b4c54a0f54478e020b141c854398a6214b4196948700420c0a370c20d0dc144a61ce9128a86f5324a53464fa77a193a9d8cf2b27614a160f6928496cf08445b3525d808a4972a14c26329ad509638794aea8470f94a2b541f8a925292a0cc55328314e1625b9384a82f1534a1453ab86224eaa9d0c1e727414d063899340a65f135c9974d3d81fe34f2665c1e7199523b62ad88ec8c6b12e431a51838a9e460a156c03f055950562a69268a6570104a6f52bf8aa6519a892c0cb224948de0ba92bea38b12fc91b450f89f6143a3a9c55b0ea50a9615291c49b9b050c6e643d180720f42987c4d52a054b0e09d94aaa4cb011ca3d44378cca10da90fc1f9261d21be1ce886e909f081c42748478406211a88ec721223908b6083822ca2ab14148aa4753808e0eb206ec0b903de47443a980dca42b153442e52079d360f9474b51f7a73209841378e72a38b01ac2c58288a1bf124c1ef505fa28a049282cc4b324e53dae32c83269c7b0a34a594e2d80f201d4167481fa4ea207c2004e21804e006407081a70159384e0be84aa9b9b08f41a04da984da4e626ccc45108ae3ec26c9c56b0465362e6c5905f062e3daa6c5c30d06163eda6c3d0df061a416269ec1d51a574bec1804d1b83d6055268cc1350cb60d1c173846124ca4cca665c4b924e932260f981eb15a530f661e83ef07ca42f261ed0ab07d2429a5dfc41f097e3eaa5c7c2e706392e262d1808509d20f7a59ac5eb0a8924ae041849b07bd23b602394e8905701e414c47458a0a4caa34ec1f52586028c04e915702d518d60b881e7032d180e0f292e889f30b641708a0289171c649c1445d8e621dd41e19488884f38a422f8da8884b1c640f68bbf273d053e18b830f1ae5053615980ae822b184ca4040d388fa192a006c00d1ba5024e59a8b30801b034c00682731a090036069800d158a0454682400d81a6) (q (ReplayFast.packedGroup 6 0x410c3ed903e850b0df42fc824b0be6084c13d8237045e0a04297841b236211e474985f3068a151c2ec9395050a3b1442787f90eee08640238ebc850b00e410c87770efe1fe43a3884f1c460a121bec5f3042609ec162852f06fa412474683d10efe1f3c20d91b1208a145491ed04720820f8c3a9437d849617cc109827b046e08bc140852f083646c423c8e930be60d142a385d9272a469c01c837d04324434a828776a34f151c763884f0ff21ddc10c80471d7d0df601c83d10eee1dfc3fc8747109e3894142c2e100a7213c09689fd00c607ac0048053050a03641ff837d271a1faa8b8c56d29453fde17283929d270b844fc4da5a21a3d2c1f390f480a30144111955f1b49366e6cd858c9b4b014435c8da516aa2f8c7498e5915213a4e20a8c071d2651ec5814e938e4207cc2679275104a1f0c91e4e6383ca47426d2c2df0d7201446d2841516a5369633a8da52a2e39660fd92e29b4b4b8c0f9871f03ee2b742679275104a1f0c0f9871d07320d648ca4b8da77e1d4a0cdc03f28424f5c10c40518446066c14e82a900a2093481d82c5203d014635c80510336088c14e82a917191db60b8876d26992e360ff80c30be614bc3808709207620ac16c8b8d23622e0c86083c1173e061c257839303ba119c21f40518336088c028829d0552151c81d82c500f2407c12682d9016601247598f8d1fee01549d540518d72066c0618223053a0aa429981f7013a028c0dc80a303ee030c06885330a6214bc380870920760b14415901f26ca05ec126839301f645c402890b71d6615b401c8da48ce7084c72c8e6506163a4a0adc15b1cc5066eab0822303360994130867305be301c0f987210e021bec36c86dd0c42190c2588c0d275e143a339c2230336098416f8c070e4207cc6078673099a18d68d3927483831f0c88e419b8d722d5420a819a836f1454867419b8e3e021c5a981f3033606dc56e95652ace206c3b39195169a04440cc41b7818614cc0fb809d014606e4a8a85330a5a1c0438486fb0db21b748ca864303420d1ca5781dd2a6a5534a899516833717cc5a58b53010e1c042ec8b5903362b748cb881910361fa43b3863527422d440e0816d07fe0efc957419b8be62d2c0f980c30e3e021c29985310a5e1c0438481f7013a028c33a91b10b56133493a881b0fce0fdc1e08b5102fa12bc0ee80fd0bae47e20ccc199036e066aab4c0430431559e93a956589962d32ab1c4b10db9558620a86b883731c248ac936503ba4b240bb82410061056e1858e9082af056c0dc8156a477044491d4195837e0652aafc2a9054e3c9a35cd5370d722d5416e8a04aabb00041d6555b86a22dc2aacd15f1b25555e3d393a2aaab55544998c1906aa2a7aaaad55506be0d2c554555598e60d2456b55538a2a026aaa8c2d52a9f0d9453e554d80ba0922aa5d54b1d42096473b554b84e2095c8094eef85aa1892770cee11ddd552603d80aeaa8f0b5c52e553785b254daaa2c41f08493ffe0c383969fef2e845c1911d0e4207cc3e0882124ea131c5ca409b81363fdc7f883e31ffd470e73382591ce53f0e8e180689ddf3f0c14f8eeeaa23031ca8847838ad616343c1857a9dc30aac1508ee0aa87396473a53c18e3607ac9e055418d2e333aa9fc697188d1d7ea9f810f02aa1d7c3b087670f7e066c88e8b3caa7f04bc0968c6aaa7b1964a12553b85ae2862a9ac1ed0cb204b438c9534aa734a2c5d0553785ae0b544f855358a262074a99c7610f5621547b58155061e19f2a98c74100c536966d28062aa5f3e646cc8fb6aa5b043c318831eaa571c3c315867ca35f196409691aeaa531c64a93c1ed0a2554969b280a32a25548e1ad8347179d465616f8b428fb70f9442e47898f121f6c8ca552188f211dc1b953c1a7264f041cc551f86a22a0aa8ec0371cdd546e428885b0f4e1f0c19481b9073154660f5928aaa2f0b7c538551585be2d12a89c1d722ae544603c82caa72b0b844dd49178a26043c9364913845e08dc9ca45878e3617e448989170bb207bc1cc85f3046e1f043dd8bef179a1fbc28086590b0e20a241ac56b0af51a5e0f9928a8b0f161c05c85f9080215a4a0f8831106a1dd441e86970b69543e23b8c06aa1b24cc1b2835115024b0c5d655058ff2213a08ed1450239540e17089f6a9df0b844ff54ed83ae038aa75d273234f469c88e528b8e424a2c88e51f5a3ea018aa57c2df16ad48262f9841aa3830b8450346a18d3e4702295c6a10a551e465da8bfb0c562fe2242c2e11411088e2428791044648247f182a105563c9481c82c504fe4772904c4850f22088c9048fe2a6d708dc1a052c3846e4b0a904c6fb0e021c142b086d90d264dac6078c0d0ac248229b5c5610e0a1bec349906d26d630441ad8bc0a6d716ac2b0936b231a2ec2111c2230ac23f8aa52c10f15f5527e20185bca8fb0b844fd42238446158a990c6590d01026e04d8fed07d23fa204dc3e507de3fd204bc09b0006025a81ec03b26411ae617082df13bd19d616f8b4884471c0437d86d9207a088c33a82a120720aac35c8f24a643018c8e1885c8ceb1c0437d86d90ce948ae91585128ceb435433a90ad207a09d411182e1264228243c386b91e4a0fcc5f35321a1aa16ac5d8863317b51ae629786b8a07b40f415591dd1e4940f6a4e852f21aa42b47c5804508ae40f4a1190bf0be6) (ReplayFast.packedGroup 6 0x49d440d87670fce180c1fb8bd7078230140c387f70b5247f258bcfef04c63af2512c0fd0d72105416c80fd05be1c7c51286b9000e157437d870516a607cc33a8b172a2e32143498471068a2d3c5a68f01025e20743b08d1b021e465258bc5f30f0e16f45a580c30a6a14cc297870903f64b8ca88882b2a4a021c2d385310e022b7405984cf003249d440d87e707ee0f0458b8b50990b0b6407e94af05be2d4c0f9951706ca4a2a633c1d106851d0e0968f6a8e67018c3a18732962f061c25787f723f1289607e86b9000e157437d8705082a2894349834505b20b7c34b8b52944b03f435c8415058a17cc003855d0a6a14cc38087090df61c1416c82df0e3e52bc5a58b530ba619d43af951703f64b8c0438a2515ba028c04e91570db606849294a2583e6169c267927510361d9c3f3860307ee2d1c1e094b316a11d7e1b29518844712b4253818123f106e6051809d037103f6003855f05020d141118f0301fa1d7c23b82d70d2e29623afc0070abe09ec11b82231e0603f43af822f05020d14aa382d7144a4f0423c89c8944b17cc07e841a8ebf0b5c51240fd9e06088c003855f04f608e411b82c505020d142978415162e0db423885d3187e1d7c0fb92cd25c61e6c74980fd2a7e1a5c66e8ccf190a319c672475faa7e1a5c5688b3d1956333c0f5809109aa1d7a61fc69718dd2c5e20a8f030446001c2af827b04720b2411b82c5045e0a041a2855d0e021c2437d870506e607ec956808708e605840b3925302da3a4c58b8697187e33b231ac4cf0c69346638c8f4a98cf107c68c4c3f8e361964a8d867d187e2c3c3188b32987f07941cc87bf0f821eac3b593a3064a06441878c3e962f31cc60c8b171d16319a7a5c1ed272d3c0e16c82229e031c742894efd8e3a1432762cd8b1eb103f638087090df61c1492984af01fa0522749c0770a6a14cc051922c9d1718c40888f63053a3d72111c007044617cc2ae841b0ba61c0437d8e8a9d1b11e49ca4e2389ca12b2111c007044610547114e8b8a2a1b6a711c55f05020d1434b8c0684471054003855f04f608dc1178281068a088c1b684711c462f2c5478bbb17fa2fd409693a3021e1eb43b18d1a9c47001c2af8e8686fb4a249d142238e3e157c13d8281068a088c34b8c08844708bc1a28e8517962eec32c8bf50c62546c33e40078a6a088c1be800690bf15a4a05403f807e513a41dc0570f2b47d4a27405187120772008c65906aa1a02003c535000e0344028824b0446084c10185470bb2105413d828110be301c7118a9110660db42068c0d17de1c641628eb305c63a043ca883b0021388e29a800700a2105442f8c070446084c140834504f608bc0f68e2306d22f3439083990f7e1eac9d1847117fd391e13d8b8d0501217e29a82230426001c0288281068a1054723885f06da1a5c547485f8a6a001c02882231c8e1c7c1098281068a09ec11784151d0e2a3c604836708e62f2c5dd8bfd10be2fd2743c2811d0b0d1434b4e478a6a088c109800700a20a041a2827b045e105471183691c8d3a0e5fd84cd17b5391e0f5871f07321efc3d587610d2e2eec5e5812d06460c2c68d4e238a6a088c028821304f60a040a58b8d846e0dca42fd3a30c621e9c4289382906700e4a6a47f1a64e055237ac1eb021620cc0ab4567a4ee055a1bfc359069e2eb2156d13d1e2e3c2c1f28f0e850f0f9442f40dd830e05fc220405380720f4402b9190800f088c06e955f000d00fe418915f22e1001e2f985470446014412580dd00a62814109827b045e0a041a28bef058a08dc5e6803f000e0ab406d87770ef21fe439a82a51d16513c74240078446014406e80530a8e084c140827b045e08dc1258a05068a2fbc1628bcd007e001c7238f01275215a477e403f8172176401f82190eee1de43fc8735050e036c76987f10af601ac2928288850f14047818f4b109e15ec2c083ff0a4a159c38d87eb0fda0a1c3d586f506fe0c922dac147068100462c580110b6927f6023821a908351743bb40538426014c8b3914880a7084c140827b046e51f402985ab090a17cc2b1864306e601be23c841a807f00e401f8e5480a717cc420824b042609ec162947d046e3a4c1178281068a14042a385d924ca08643bb877f0ff21d1c170805320823c0c20d83f10a2a411a029ceb300a601a2008c7f90a02213c1448287002201bc34d83ff0fda1bd432986550ee9210617089fc8fe33a341628e7e8b0f1c0437d86dc81bb0374111837d853a0aa4028821304f60b1481d4285808e2e3206ec051010e092c11182130a5e151c140827b050a28142f982c506fa001c5f191b101ba1de439a85871d060f94743458784f60b1414083450496151c81c85870b01037610c8039008e3a0a06cd3e70ef5001e2f98bef0172084c13d8237179a07bc14083450496151c2ec858b107616d43f887770efe1fe43a3800705120364004812d00ca03723f8c7f1043120ee41d88410ff21e0400382188fe300e406e40d98a02213c144807101b10df62f98bef0a5e0df48248e8d07a21dfc3e780b108362f8c8d89045078248f42738c0486fb28142f98bef017207bc1a2852f0a8e17648d8837d043200e48d3437d8eee1de43fc8735109e44341ff85810fe21c6c3e18398850b084c13d824b0a5e151c2f982c506fa17e41428e8b007208643bf87cf2362))) (q (ReplayFast.packedGroup 6 0x2fbe1b28bbd0e3652ba489c00702b213e448985e917de3a4623e8a9097df001c0ac84f9122617a45028c0703e22fdc48a89191e561bec3828bef17fe04bc5de810f1d22303c3208693068a1c849354e91821e17a427c8bff09920d64a794bef800e056427c8471122717cc2f48bef180e281405c85d917ee30340f887190a2620643f48401103a21543d5891512323cac2f687010df61c144898a9125862f341a88659284a19f460786212a29244e606824b0296244c23f845b1d224e4c5e68fc9828e3f249c35451a18251448574e8d86b21ffa27cc4f908ee13e420a8e8ca92718c4088808b1dbd3a3627c8e8d05c24704a498a012a3653ba3ffc1eb0ffd546e32b812f06ca07ac38f94af2a051a0e42a86830c424e0aa57c10f0c6244f2a49c46b09f13f2630e834292ef08e402f48a9868e1a5a3aec0c3046e0da413b916d295d13e60ac8007115213e423e9539151e0dfc3ae8bca8fff042c4bb475d825a07ac5dd85f10bda243c2388bfd0eba05540878bf48ebb196c09687010e0a1d743b087a70ffe1efc193846126ce0b9420e8c0b0c82187a27cc8a909f205640618fc9151e001c604870525862f2c2398bfd255a0d4438f8bf51776476c318827b270608bcaab88509f933f24a49550d818608dc13d91db22ba038c00b81cb25920bd41a1526d8092047a7e4c8a918123f244548705000e17c42f68159169e2f2c1b2827f045e4f027e4c705000e17c42f68159169e546a749c03b1f912d3e11b8b4e91530564003926d1d2654fc23e85ed0be222a45458a812a722a0c1a381f31e02207441287c32a1a1a0aa9fc4711d25543632091d115293a4e9368e932a7e1a5c1a389329d2705643828e93179e1a5c1ad950caab31c0437d86d89d271c149618e93152554fe1a88696a4db49b4a9f954f86fe1a5aaa1c10f178d54fe0ac9539846e0da413f526da4da54e49f2c36527c954e60f6926d0e3a1d7c5e7812d24d624cc0878bf8aa4b55643a0551b82960dca936c159046e001c742931d22da0b1c9368277295f476c071526da382052c749d1950d2d2d3e0a38343270e246e10883a70c3a1512455d3131e9522a645488ab0a89244648d891d0a89243e48789110a89238e0d080b28ce73a4c339415982b211e42f4815911c62d546038b4f08fa30325a7c3630d2d238e47181588d07196c09a87010e0a200c3d5868291c70b7c2f48675000e17b42e88b53169a1c7c0f984c724ea207442a8473169e238c23e8b5691c71c7c4718c0586b62d0a471c65703e61c0437d9383284a188436c8b5882b317a435c84150bd20564a5788e31521245e0f6810d24da48a2471c5e917ee301c39081ed08e22ffc09789171779056647185e9295e2a445fb8c0d180e1c6c1b281ed180a2f340ac881d24e6545e2638be2980b17a45488c07181a0d9400386b92a2624647958bf708fe17a49c38433180a12cca7555158ba21b62a57c2df11c717a45aa8a7116a62d3438f88e303d611c45a7812f1686245e1ac8916a88f04bc2129383089e49aa471cb530bd22d545a68a7103d63c04a579515000e206440388e3288e11faa8aca7106ca2d14a9a8b42a88f1c140a39387083a1874219834316a2511c2598b470d3e05d42475513841e08343c35505a07e2a04544811114c91a0e2309333083a0b9430f467f8d061b9433f48e391c6239479554d58bda52b600385d0a3ef36a48fb53e78e264f9aa52c17d0359528e34d86290d8545c638c8631098e45c231ac1f30c695086319811108b14f9e266850ca7af18c43158b98a75f1c6431593aea77f131c2648be6a75f143440e881b10aa212433e93ab8dd247b29d4d1f9095d4e5e65a863118654e360f684c708ae411a993c4af03a211a2990c10f15cd4c460f6812d208d4a263198932a50318ac3148b60a4ef1a6c1c1523da6224ed27acc855109218ac7ac522d84ca093473e51a79ce20994766519586ca0d6c5405171a95a14328a4c27104ae098c7df4ee1a2923b828b7c72103d613349409366a2cf04340cc516389d24a6289ed16f0cf944361a28280a0931c642895047a4da4922003c5e9000d41160a383428d8f4c443635043826a1182820d04320822c3a821c10b021a30e2820c10f166540fe81f94a515e140fe085810d17690566096876110aa056413893209d8b08dc13c4e9384e2098c7494d8b9b163a4e7628e9320093f2602b93cd1ec733bc03146738ce6550a7acc6c10dd219f2781c8490d8d3a4e18783171f913a463c491709d1739cc1868e90990b1c4c264927497af0b5c4e44a2588ee30322d4c4d129d503f61a89320800f03f435c8415144a03f4003855d0df61c142d482d517422f5c7778e850d252f5e2d482d501fa289400386b901862e0c2e98ba10aba14d429987010e121bec64281fb25c6021c68d8bd715d5346e39081f30e12133c93a881b104a1d9c3e18197223a05b48b1955a990b0b545d081f32a721bec38283452a9e1a4c77745a9944a03f4003855f0aba1bec3828b55180e07cc39085a90d260d14238847d17fe2fdc548812f0a264b2c40e826304e21d848028fef08ae346a2d4ca250be62fbc60380fd16aa1ae406180070abe15742d385350a6614bc38087090df630341b193990ba62f8c1bc81fb25c6021c3cd85a916062f5e051809d0db6455c0d081dc8b531c840f98701099e) (q (ReplayFast.packedGroup 6 0x79453755c1851a0ae2adfc2b104ed187e07c861ea437030c49a4cd9851a4d8a59fcb3f24363362adec181255d561e2b69586ab77087c14055638e021becab1552baa564742adcd48b09d948ae38c922b091556de2cd840307b14cee7b59169837e0e125a7c1f1169d43960f3916925b1306e31484c9267521c660d910910e20fd41f890e4ab6b1c5491b87b98f724ed2a30c62b28c24d9a5a7c08b169d5186a30867eaa575184a954235a2fa4e1a02cc05904694a4626b9290ab6716ac9da55b189ce4a62ad7d06320de0f9483355ad89da06baad5c079057156a625d8b34ab4f0a04199827aab4b18ac38781ef06b64744a309382a7574eaca9555a38a2a446a428c8512a55568626c8a3aab3f164c2e6559d9ede412c1858fccab37132cab755998e021bec15a86d8ab2f172c2a2559590921afa31ac7210c69412638c9048ab275164936559182061102ac7c4e50dad5636ac6835906b6272aac6c93306ca26f2513ca2706b60d445054a27944e24ca624c603189255f240fc713103d06663b58198a80b501403253ff802a4ffa993c7010e0a4c9aac5d2f5042d56261a888ae9e770f8c1f88f3aab0f0164a3c523d89a248f2ac1c55d0b9951c638086fb28e1560684f8f1507e641eaabfc71f073155f638d8398aaf703e408f4323825a0c8aaaac5ab22355546196827a9f9716ac8ec4f5b9eb60c3c7e555478e021beca0986d8aa77184c17f4f6d861a3db2a93c0c100bd54662b4941ea327015c01c919298d7195c32c8c6aa9eb50641e854ed839653b2a79c0c10286017a11ec023003e005411e915900bd4e4e8388f6f061e412a777c7a10f791ffe09787fe9d0f08842b14d1b89b213146524ced8aa640f2637c1e52af231240c84b3d8b360f7244ec61323bd1a0e03b807503b906e6341957d02b20b6416a889d03f61a0c00385e90186544c777957f01c63cac043847908e62e845cd8b832726346c5b881b915d5238e03b88e28fd7133c5be4683913a11e42f49209113a11e444e85e902b2001c38282d90be64b0c06195131d0e26ac6768cbf18de3cac2398cdd06a21c6c65592ad0d0626ac0fd87090bb21efc3f5957907322cf40dd80a3013a0ffc8ab83c103ba05f46724e87913a030c00392ad23b63a1a8dbc3a9236d3a4632b8e90a95f067405953a194d6044454e527d821a135c38994f2a08f132c82346a189f61a846654b4f899e49fa568c4d124fa4e82528c1f12a7922760ac85e9113a2944a7a8ad105ae10544e44a5194a21054a7a889d0bd205640038ced05aa2e8438d81eb0bd217b42f88705199e52bc6378b4f19ba543462354af86ca1c6c0f58659025a52bc6234a51a9ea22742f481592a8e54640ac85e905ae07ac38d8a4908d62944a86953aaa330b5c52c550d825e195c9c8c35f295d4ad63149566a3d704345b04ee383c24ad23dbc1e702de3c043db8380913b17a4a7a889d15ae17a454f835b0d2d227644e8ee2a28f1f0441095269dc707b44998359251530fe8a391ea97af3b8c9c8489da9ea2f5c44e80072a32142c2f4950d2aaa0dcc4558c3eaa1b1c14a865519a9ea17a40ac95512a3121de267887697af17a40ac94f52a8e53d42f4815917ae17a40ac953b06be1a5aa99c12d0cb254caa7ac2d902b1246626594f2913b17a40ac80072b022274a898f2b2b0653d448c82d906a2252248cd581113a2464a7ac007113a544c79585e929ea056248cd583000e544c79585e90be6056438085d90e0a0b6445f89851232252409686590e320e941d3846903a2264c257957b134a25642598b3512e1560e003889d2a26560c7955585a2ba09daac1c237003a001c8ae827aa9eb0b644d85049a092195ca7a489d8bd20564003889d1e5605642f49582913b0b6416b889cab070b6416b889eab0317a40ac80072afa544c795957f85b20b5447d557d8bd21ae29a9c20f041a08449a9557b8cb21c640f6953d2af647f41728f6b0f5a1e9c410876310a2143c0aa84550cf955ee16c89b2a70311c49c054f18e2653c2abcc1e5073155de36a85d4aaeb07c42895573a96613baab8c4c929d555be1ad94eaa8e313ac36e51ed83d61c6c8e884d328e21ef4374884923d955b60858194966b140491b869f166906560f08195073155ae08681eb09ae47440cac7bf0f821d843b58194aacf04b432c913caac30d64499555f8e021bec36d555b899a2f8aa8dc7130216546a3f8c12f0fe154fe380870505ea54fc1a15557899e2f8aa38c36526ce18aca3848ab8e3222aaaa7c16f23a553c60f6810f099253c2a9fc1d1072d546e26894f2aa2b0834108833ca9e7078493a881d10361d843b38195832a0552748d3c30d362fbe43186c2966b202441749198a1611fa48ac5152139244e2c985d08ebb17bc59a44f98c623dfa0acc15909f2244c0038915082a17a474885e9180e1d74aa749158bd213e40ac8913000e245448c8f2b0e0a3034a798bff17de2a449618bcd2a2a4e4e0f9939297df17a46068bf717fe5454097865703da17a45f754f38bd213e4a798473152153ce2f484f917ee056448980070bda17c438294f32a2b105460354f3981a1c640f68b4f179a04b41aa8659295e2ef29c9c72106a2144c341881c922717a427c8a0517ee4e4c48954ef8e1e18a433e53938bd213e423c8a9108ee17a427c8c0d03d211ac5ff812f0cae) (ReplayFast.packedGroup 6 0x5a3625a83c1092349d46268490ab671ba41c2468184b6097c34047118e2256cab45c54d28855a260618787059e07742f8954cad0f14b429c864c9cd73994735561ba5022da29cbd61b25124e5a45ad591270d22ce45a88b300615a16b42956115795a161ad836515315a0e20f939ead0359f4b3942ef81de0bbab3fc59707bd41761098fc720ba0c2c7ce4f778a9a3ddab3ec53f0a661732afdc20f2bf558de3959636acf70d6c315831cacf3198c19f5677a5ba06aab3ad2310c0159ce28a88708f0b1e141195671869e2a42b37cbc306a22f924e3c1eb03de271aabac7192ae959b6acb86d8acd7162c2dd5669963a32742688c96accf036c3ca5319a63221727acc71506b647443df8f590f791b1e38986c6938326fc4e082e7137959960c08104a677153c13583d125ea520a420c841043121461a582e70cb21a6c42887a70f624ceab31c17d03f2139c0d75661897a21cab2fd35d02f647c40d7880980925372400c8091001597608781ed02a9596e2f8870aacb307dc05381b0a4ff079c93f564989ca049a0c2c1852c91595e0858c36acab528cb29c35110d22154a7756518c1e1844709564d830e4adc21f964cac9f13dc9d2564d8d660e4a9d9ce31089a380a991d3232765592e0e581aaac630e942ae9630ac93060401852d5a5aa0e62b23c1d708d159160e984aeac871a9c25752b7830e4adab20c6ab0d5e1512b1fc03b23cb155c8f2563d81060f7ab1dc01b005a047a075c01701d558e628084fb196d000e28084fd000558c62cb8544aa170104a859630ac6f17a438543d58a0213f4039859107a958b629b85d099270f34b169632879f13ec1e7846b192d0f3e27f8c9280071f5c39887e30f8e0f3c00183acac63140427e9630ac6b1144b19c4fd09f658ca8f2c44b075e479427e84ff0c0a10aab19c6bd09b50f3628084fd0b120f329fec50109fe4ff2b18c06d079d58be022844d0756479427e84ff01d210b2b16c7d310210a2e02b83b882e71e041e840718ff201c414581730e5d0bbe30582eea61300d403144639e024c24231562b8c82190c3ae56298cc61c2ab13c6510e0a0ca411782d0a56717049595495810a5252b12c6610d2551be00c946e9f8f3f1c18b830d1ecd3f1e7a9830f1f8d588e2f4916b2c27584c1665621a5f60bf27d3cfa7132e26d431889369f4f4a244ca862b124d3e6e7d98f9b07c63e9ab0fc0cb04914a263149288ac3b16f4b0a83dc8c2b186430a870a8ccb1994385861908d13fae2238fea9ff3112c7fc561b993a309c3158c9aac334584a275617a92e16f4b0ac0c7059d584e0638298ac230fc490a560f8c1e1834385560d8ac219328e6c713099218cc34d91cd0a19582e0fd80a525c555d63e088212ae946160868155230a1182b04c65f0cba1512b03c5e92c0b17249dc55978b86565ab01c72924ae19743208692ab7f08dcadf931c80d3198c9614067887212ba000c0690002019a37ac3590de957fe69e9126a7af4f5caff5117888a114488b56018236046492881dd02f24662affc933172e18cc5d555fd93e60b845d355fb841a0b4aafcc4bd083e44523acc13b02d5044e021821b0eb2044aa81d503177957d6afa82e105ae2fdaafbca5d05ae3032afaca4905b227fa7dbcfb721ed57ce25e86292449536638a94d926cd57c62cf83d8a2d31efc3dd87ab0f6245a419355ef8e021bdc30055ed82760de2af5c00d1bcd57a661c82e114211e5602b85f90a9209c43ca55e7a91e218427b421d88ae087243cc4b310f1400e2ad90029c471a9c711474386aa1d0a7e4c66d1f91460e01c9182a2c71a9c8b145b58cda16d23cdc59b0f3510de0a08436a047408c1a6836318bd39f673e83632bcd57862f983a52bc22cf2af3c361157957964ce89a5083e264aaf1c59b07b157860148f2aabbb136c409c8130f95507626184cf198d4b162ad804728393cb62278f2c9f6f445c2268fb69ebb3b2c7724f559eaa57747ae4f558896115c7aa484b8aae011422b884b0c7d48b62af80b4a4270f0420f8fa2a3874e1c23f4e538a9e015c8c84e459ca609747224195821a06528a4cb5706a22d12811cb8506a22db2769ca7106ca2d5a73fd0231da6097473f502384e6096c8115047825a3efe0f3810d208d2dbe5b783511745215e42b8e709d973f641f38fdc9cd34954a4b4e4388a2111476548579cea39bc7218e5710ae39a27ddd157246930968a4922d2385087610e855b008e30927bbc557200939f653b8365170939ae7b88f7f08963dda733c0e9089a484a129c21d258a1d4a127cfbb049e39cc733825d1cd5093e1298269049e39f2129c2531d413eee7dd827304b6099c7df4fbbabc23eec12f8fd4abc309ac1289012a007154c2a69002a1eb153c2aa855b21e9094e1298e76abbf00ec8cf54cb84be532a732ce6508ae113484b4e65a0fe113c83b4e5fabbe397c730844b1cc9577eaef8457089a3b2aaefcec1089e3ae2aeec44d1ff5576e234847ea8ef0064a3b55d99fd63d4c2278ff2a32300e48c8821a9f87217401d8fc2ab231874ac855d78086397aaeac5590335574e1b28ab8aa3f12e464a53e5a7ca547c549556786aa559aae8d37d0879573e7d5844b1f2d0a162ad8284ab9b0d441b28aa4ab130d94ac455cb8cb20c92ae4c47f264e13ba0cdc2a30335571e26095b4ab8b08dc13d55c383d6))))) (q (q (q (ReplayFast.packedGroup 6 0x264c913872b2b86498a926c5a7132e2594b3e84c12b6a103c4bd41c18382249a8d1c4b512c9448e33192d09317033c89148b985c2264a436c941270e262a362c3a512ca077eb46912312f50706017801d038206ccb7081b08383150429981df0c9a4cdc017801d038226440fc81af024611ec7d3912a8383150429981df0c9a265c99b898d074a12dc86881c1219e30f44b241c18e2612dc34c85a727be1b147f0886d062607020efc5410a6614fc8d1864b0dbe077c35493632dca1b6c15987250ba1077e29985412346192c36f802f0602077c0fa81af03624f7c0b3912683bf468c4ca802f003a22e4091835f035e077c0fb81f9112a2644aba957ca3474cdc4c68541005e0074926894105fe4d744a9869f05ce5b8c45c8123069206bc0fc8991223a4d7c8d156e385ce11d423d898b068e264432d9169223949363918541005e198c92683010d524d8c36e96e50566242cb7192c305aa23c2b71c02f003a048cb7156e5805e00748f881b32dc307d4091524d805e00749268123035e072cb70967906d223c2b71c6630e4600bc36d96e311e20da4b7281af03964daab72c1d102f60ff4b3c56e38e461b6c331802f2dc2597c0d783fd03a21a3c19f56e183ee0b7444a56df87fa45f407f8126aceb14b429c967497df1a648e2870f0c52201c5f756dd8c3210ea781c9df16a62b745ac81ef1e055b16b628b80adb72d645ab918da31a2d0ab6cc1f526c95b5e16e89d0adab0b7451a54a583ea5292b69c2dd14755b4626b8b22ad9f2e0c16c8b48ad775aec5c156cd9f1a3f9418b90d6ad971c2c24f96c6ad931b4c366870aad8f185422056c595ca16a45c34ae395c62bbc4288ae097ab2f544288bca965f12d426784c7165d476626881e723b15b0e24a86b4a0bb13342638b989f8f3f1c82e4f0389a2474478187bcad83164c2ca870aad7f13245c356bd8b52273aa1ec52d287951162ad9444ad770b844f356b993ee0b745a155f7ad7257da4dcc2df137157deafb8a18ad730b7c17089e0ad6f0b5c5a44a5f85ba297ab5acf2b0a8a1664167433793e60b545034051866e0142536d04114da044454f49c9939229f2b59c5930b324a1ab56d355167a5ab2b58c2df05ba28f2b56c5bd059943d614882b895532aa41a796aca0070d64ab849c985ba27224dcc9b905c229f27f8d0f520063fc42a48feead5f19043218544ad5b0d1c54f55f785ba2d9252ed5fd05be0b7452e51c1abee0b648e056ab94920b745ca56a9a6aa16f2554cc1906b22aa2144c2a10511364e02083ac8513162c6c9800905115a9eade84f28f2f14f43cb56a59c5a02bab51c04507590bc630382f0ad4315342b594a8ad372d2416e89faad331844b1855ab814203aaa13c35113c51d2ead582c080fb063403e82d08a43156ca134095808201ac04a874b0ea21fe43e882890a420eb2b48c6d527d1599e36a9582ab8f030c16855c38b320acc415556382b21802822c66d2089417682e8ff28f2f0a44799478f8f1e1e5c1715409806a599a9cec59f09320f7a9c2d49524160f6a995c07f080a0f6a97fc4992be14a9624d819f09dd487e1fc9488a2a718442498440a0970c3418b8f649fef3e3c1859056991308dc1684ad3a1a2115c8554acf846a45e2561c52f0a7a1932029c26b00a52abe16f82e113e92aae228932a901b124c90745b18b622b5c55582d915262af440680c305a20b7c53f8237082a2b4c5509562955716c4b518ad694df0b9c82549cb8a0e4bfa2d8c5b115260b5c20b89ca8b634b9c2d889cb15862b4c16e8a7f19122b6c3898abd099a49d441287c32d32474411b834504fd16c68a98a6f157a2b6c5618ad32d422aac2d8921b15252aae8a98a6f15862b4c6448adb270a2b3c0be80c303ee14140ee8129101a0b4411782cf0e2649d48ec881d0dd21a5434d87ab155e0a3454982d514fe08dc555832b9fee0caa8a9d153082e2b5a8a9cadb15862b4c40680c3059e0b64b528a92a2974bec1814ac39586272c170841315ad2b0e40680c3059e0a0c20c8ad705b22a4c9548abd155e24d456d8a6f2d224b648a98710918314c42e6480da2962b4c2f48ad70be62b0c38f880d15b606e44608a6f2b86487c17089cb03fe2af426c92a5159e38f49ce808725c5487e2f48ad7101a5a6c56d48c18be62b0c2f48ad722962b4c4068adb03721c0466c8aaf2d362af417089cb014e487cae38ace901b452c56985f315861c0437d88c31182203427586dd0db615745658f2b2ca22b3c55e95b709763142406d14b15a614545378abd15961354499812102223e223f6c6db092315742e841bb87821a7c0ba9237092220340dd87ed07fd452e285940922955a96141828d21ca2aba1c1c2830705452e0dc85e915ae2b4c8a58a6f05c2486c4e5514b8bd22b5c38e81e724ea206441287b10f86452ab51c2e11395452e0dc85e915ae1c1449982df2afe452c53f8345046e4c7419e8283051a0b94557816f070150262f48ad705c2272c16f8a7f03722b4ca048787046e2a8455e9563a43618d4537540995a606e414794092d422b6aa04c5f315a6558ca4b8abd099e50248b18a6ead43133455e569f8bd25a763928600ad3716ac55e569995424742b4bc55f05015a560a3866d22f20d0cb49c23706f15a4656d84d914dd5a3e0fb81ae8eaf148c3ab476f825a1dba3fdc7fb1035) (ReplayFast.packedGroup 6 0xbc092848f00560d7400e83a722aa02b4b21816d2dee22842a085330c9620144978b4f111520161ad86352926226a247c35d2c8605b4b7b88a11322259444a8719169d0d7624788c30d3e0d744508965082613f40178025005600744b8882d08f211ac40288b32d06259a486c40912c1123e461835d091e243420a8409005600740c580ad09860e9c4bd88930116145448e841f1e812436461848f09860d741e0841511a7062c017802b003a0e94056851508f23ce408f808b121a2252247c8c3091e12c425d81de891f0d7424788d509d6077a247c8c302ea1a7c1ae848f11a52476204846b12f9123e27588a108f21024209846b082a123c20f95e505c2225a247c3a5074e123c881880b0782200c4be939f116d234e461835d08f200bc00e811f0a2a24341e0840911a524361d283a721c2440c2268fa4832b1c6c1b2819490db22841d3886c905b1c5c1d39701105a195c32c96ef12cd23662ef8b349187230c1ae89a5082a2362461c41306bb0d7439288c3123a4b94486491d923a0b5c44c491d86f600ac29f829b05324a0a461c35d1186261c9398819100e247491b840b12b524764c388a1074e259443c8967270e247449e49878966468a4adc8a112f621e449f891d86a253aa461c35d082e226c39285410a6614fc29d82d725ca243a45dc41f208521b632b865910d90d76b7488a1074e22ec0dd896512da25c4b80896b112221e427d84b30d3e49c41ae8966837706ecada88c291bf11cc45f41bbadd2237c0dd89a511b30b8444c48bbadd21034461895b123a030c46f81bb131a268c46c84c703e605bc92392c71176021c9564975874e195c32c971092b71404b7488a1074e256a48ec40d11861404b7488a1074e24744adc96512da25c4b80896b10f207cc259869f12ce143c1aed38710320d7449e491d881a230cb7488df0376269416c921b121906ee48e84b50375247645096f12b52264246fc6eb0bbe26ac4d281f302ea5a32461d6e9114225ec4c1898512fe13ec43c84b30d3e24fc2868659103a208441688550bee03f2450c3a5132a267c4d68975098e228446188df13623bf440c881b100e212448e895b0e22261a48ec8df133e0e941d392b7123a13b4878491d91be26c446192cd051a0b6448e4987936a458c4d39237081a261a46fc4171141230e7a4899f135a237c450899512ea131c1d283a724e6206c3b3910909de4adcb21895b03a2491c92194eb1186041c1a29234a213267c4d6899512ea131c7a488df24e6206c3b381e72dce269c3b489329e93267c45084f7082e43c2488cf2f1e82112c7a448a191420b5c884899f135a25d44ca84c703e2492440d88490fce1d9c1d283a72b6a261c390891107ee0f044d392b712b6180c9da88df22c626d2488c8a105c226c429f85330a8214ec16b891127761724af797218c9648829ddc9751142022c46f808705c226c42f4899f135a1c8416b91090a7e14cc2a0853b1222265426381f12492206c42483a5074e26d49da895b256e4a9c2769138a21314fc29985410a76244445082e11362169caf7969f2b6a261c4cf89ad12ea22844ca84c703e2492440c8807005600741d2911309da269c8849237015a33644ad5113874a0e9c257948f094d3e868b094829f233e842258f90933f104c4cf50f18a8214cc878499f932a15042998409130e25d428a846b133e444c4d396e721e319148785113874a0e9c9dd50f192ea26c44ca83a7136a59f426985ab222643c4225911aae3f0e94438896cae3b07cc1ad922a818b0e940624ccb8e32332ab7cc3a70cae5be2b8dc35b22395c660618c88a4ef0a0c1729276ae2f0d8c2d4571583922182b78c3a70cae1964b785681874a5a02b89c3651cc522c61d283a7116124fe1d3893f270e25f2178c6590e860bc433e448b8e320e9c33e848b2df31964b7c48d7874e195c32c88d6ae2326649c38944ab2b565440d570f8e421c544d7476d83ca1c7c3b640c5818a101ab86c40f0b995c2e1f390c293fb00bc012802b003a22ca426c6990e2a1b0a3cfc1d50e1518ee2ad89fc85df155c30382ef0f3e213431d57098cc60cf2b83c17b071d10c627f84fd0861461e01c8555230e0862825c0c3051a480c82582caae0b16241f285b68fb7154c3ed57038ab60862b80c5df2b6a2582b7fc48327f101662b68058adfb1a4cb7dc6ff0db148be2a0802f06ce08dc98e922f051a0c02b7cc94b270e2682b21c3a5074e590a626c4d103ce1c4c8e28c4d24e95bde27296e6a467030c2a0802f0a66007414695c1059648cc115904b846e0bfa7fbd04b1fed5bd619a8248ade71c1416648b191764adc45856f1928e4e1c4cd56efa70e24f2b76c3c112f55bae38c850cadd35ba44d6871d13615ba638b87191355235e466938711ad5b9e1d283a72941476634d91d8adcb3d2406d8ed0adc7139c45c55b58be656d2b70c2b122fd56d61d280cf080d55d60e881cb035d4936888844d1f6122e60be93368d8b134c25d89a883bf23540e0817b02fa254c4c686c526be077c4c888b90832225416b924d0b92242a45cc1df132222e420a8894a6bf0e94438896483bf07040be898d02f6254c34f81d302da0e944b281f30e42077a362c1c102fa26340bd895303a605b49af89910e4207cc34f86c4a6bf4d7c20c80a713260b64485535f838222540bd81d305c2)) (q (ReplayFast.packedGroup 6 0x3cc41f590e283831c9c299802b0a7e00741d285d10dba59cc27580b2832b03f44a98195132e07044c986a90a8200bc17082d905be2254485904b11e1070607e8953032a265c35485410a665c84450871b074e0e9407e8953256e263448581c111aa05c4261809105ae49fc44a8419132107064858195132e03f44a9886d114205ec9ae81c105ca12c427585e9132249cc40e87ab05aa0b5c47888952b8e08bc11b8941036f0d441924199a8260b020cac1b7032a06dc07e895311421c3c35b8199074e0e9495b898d098200ac00e818b09ea20b44c380ad08321db44c941b781fa254c450870f0d6e06641d383a5256e2634260899109da077c665881b10924d320ccc3a7074a4adc4c684c10d6e169c0cc899109da21c40ef808702e249fa0cac51503bd03f607e850f0752194c0ca81998b56104c4c941958a1e03f41d481990ca62284387819511aa5b8c4c684c10d3606dc3dc929e836f2354b71898d09820f044bd840f2cfa06da329c195033203f4450870f0a1e0ea44c884cd0ca6169c2d5899303be13b4af791128ca72644316d3b5238e21aa1e3c4cd07ca56549f343a9914203f428784d3078e0ea42f096f10e1e1784a519653128d188ea6b8f3f21ce0fb479a43a9914206540cc80fd0a1e0f1c31696e30a8214cc322862309a618a432b86530caa19644ba887d0a2a0ea2311c4d30c521c3ca51886910aa53bc1a89589128a11bc31189428c5b134c38788d72caa23321e3c50f01fa134c45086290a8214cc0ca8645005e00741d386a1078e22e4912811f08f218b21e3c5150d420e9c9c3850f01fa134c45086290e1e0654017911308fe04ec2f094a3133621a442a9383068a45ca1dbc5330a7e0f041f2893f2e1a568a1d4c39b074a442c879910107820f1c1d49441076d1a8607e88a10c52150429981950c8a44ac1d3938701fa2284314850f0a8214cc0ca864509ea13b4350968103524872350c40f0d42266420c88992b4a24b2350c4d30c521c3c311897d246e201c43194a28c47134c34d83a5074e107cb3090ed220a201c1f288630d7d143e45080fd0a8214cc0ca8645074e188c35096e312ca25ac314850f270e259c28a95f88a1f259407e86230d422284b71896b127a1964287896708de12f438789fd06aa53bc429884929451a860cc88d08c5b066445080fd11b6178446a4623914203f44b2896d0bc31a6c0f98c1a8a1f22ec400966081fb06544bc8195074e03f49c389a103322384450899706ba143c4d4887910e6107c4d7880b10064e7c4b0450f832a265c0cc88e106ba0e9c07e9387134222841d285052dc6522c0be89af0dfe1c64286881d10aa123c46281f502764b0c0ee88ff01860b74451448f83e61c641b2944686bb12c445c86c481fb06640ca88e1132e03f44d796e312f21b140ca819911c203f44d796e3135222844cb894b2b6a26244bc96f9246e202c40186a083771c5c46c40fd832a0664470835d11425be44cb84fb0a161c6407e89a9096621e44d0848f103220a42ec850f131203144bc840b0375143e25988791342123c287881881fb228438c84fb032a252c0cc88e106ba5be44cb8883073622e4ada84b11312143440e881910aa20a42ef85e10bc626cc1a880fd091618b43118827082e1cd445182dd0af51a8645d89708a1f201c91b8978891f143c0f6847311890d761d283a70d2a1a7ca4589a88333062c2a08533032a1914450802f003a0e9c461889109ea1a8434d819912d6259424795f317de047c237896683331a8434d81950316224427a88c30a8214cc32288a1005600740cc898d06ba20b44c380ad0c0610643b5899310d61c424c3c3a52d023ce420796ec905b021c0459681083222521aec6a111421c3c34d816f1322079c91e8ad10b4e021c1ae41998e1e0e941d386292216445487986c307ce11340cc886a8d4306540c5889109ea230c45096f912f226a434f8987135e1c6466586a1103217644039237131203144164987932e26a40c5802f003a0e9c23c811f118a04345df897188d626824b0c4791189230e46184d909aa265a461c97909ae2592448c8c3074a0e9c4b088910dfe14542534961874a0e9c37b8517094d224646188910a2a4cda448c8c30316150429981950c8a2284015801d12c202b44b8898712f2259444884d70c525b924c3c02b003a062c05684132d0125c6015801d0316258405683a703a211a44618505032a12c424e870b0bb225c4b1b968092e30654450897912ca259c387862909fe3a424b0c4151187062c0ca84f722261a54416848f1186256e1d2891d987a430485783e3219d230e299853f082e1732416c02b003a062c056835d0b4e05bc0ca88a1091e20b44c889af113613543878629264520b60b7871903ce2d3c91e88a2891f22844b6897912ca079c60d435d832a062c27b88a1074a5c7c9af887103ce306c4bc419591420d74b7384b1105a065448e88c3091d247604381e506c631220cac82d06ba5b9c258964302da0e9c8aa96f7114200ac00e891d010e02cc38d81e50c0649fc3b3899111ee1ef40ca8399117a0d449178946923b123c1ae88c38392590a247c48f105b0e9c1ae91552dee236c45088d111aa235c465880586b645c2247c35d2dce12c4b7b88a1091e20144b6871903ce48a440d87672a9e248a402c8a10e360d7400e83a722aa) (q (ReplayFast.packedGroup 6 0x96012801d002200bc01588b308e6042400888a112ca150429983a70c96248c31890ca832b11ac0ca8109802204244b24195818a1c9c00880fd005600744a786a9082a065446884eb26b24b340a686dc832b14540088965036e12fc0c5802f004a00ac00e83a708f222cc08f810d1f5503160088979018a065425e81b6818b0d742a085330c8a06544508629038203140cb83c707f61c3c2808011074e1b0c43188290cae1964b77801112cd0f1e28a91008383065445086290e1e070407e83a5074e255cb7892b713461a64361886910aa53bc1ad892e875300444b6435d8d3206da0e0c1c10022248a0e0c8a1032a0704178c4c92add07067d3819501fa22841d283a712ba4adc4d484b32dd6207442a848b06b624da0dbc01101fa0e941d3894f256e25aa0cbd5b5032e065407e88a1074a0e9c4c4895113064adc26496eb12fe207440c880310aa201c0db893f0cae107c23081bf23c106de32c835129dd065e008890c82130424897419580222592094c44b21f9042600880fd074a0e9c95b894e802300441d290a7032a004429985410c960e941d390bb074a112c86140c5874a145488540118022104c0624011832a004425886552dce0d72008c0fd074a0e9c00892b712ae04241d383a5256e03f48aa88cf03ce590c0b688a10e32143440d876702524b9c0624129874e0e9495b88cf121202440cb4109914203f41d383a500224adc4ab87190a1a206c42480c5032a444c4ae86950dee1c0431486bf0b4e1802008c0c508160044062819501fa22842a08533021204a44a8897f036e13b432581c082e319640b841c18d5248840e0863112490706858802b003a0e9c1f3847312fa107c7a18417015d06de4508719032a150429981b70c8a26243148699078e43ca0dbc0fd12a203142a085330d521c9432586da82530f04094417186a219f2094c195114225d4402892c8023031407e840b002222dc1e088b080232284062840b0212065400881290782551449f4129874e470c4a2410993460f044c1401191420d5432c80c50bea065407e83a70e3214349b68f4b2a6a4c4440e81090f56215417880110cfa1a043ce854b089e115c39a944f21b503160ca80fd11420e941d381b712b24adc4d284fd09760704b7489ab025257949c389490cb2143440c882502e2121c24483c1105226142ec80c5080e11cc44f80b7117e07c43b74171914206540db81c12dd226ac1d383a501fa256495b81292bca269425d850d103a21541d4938702e2150401790e109da0ede17f935c825306dc1d38129133a4e1c4a481c113565ba40b88195074a03f44ac92b7134a12ec450850d103a1eac42a83a921d213b49ae82e50e86237a1d4c3a7270e252432c8473117e04b41aa938d0cf904a60db81c113565ba40b88195074e0e9407e8959256e269425d88a10cae0ea428684252716207445f834510061ff423084590252041c90043a98c6224c20e0c1b7038210244c241c1836e0e9c1d280fd12b24adc4d283c1076e06540db83a7074a03f44ac92b7134a12ec28a910282e306540db83a7074a03f44ac92b7134a12ec45088dd02e20ea44d581c1130a0f0423595e5133a1234405880308f24e7c45f41c1836e0ea44d583a7074a03f44ac92b7032a1044015801d015a14544d284bb03820ede23595e4875306dc1d383a501fa256495b89a5032a12ec450956f12610d7646184d306ba238216ad1411e2507061d283a7220643a41f38f40836f065407e88a10a8214cc1d283a7036e195c32c82d5256e25d40e086c50c8a59f4b7c86290b56143c88790f9076e13b20e0c8a1036e0e9c1d280fd0cae196416a92b712ea1ba432881c10d420b641d48907128611a40e893068753228438b8195098e143440c87e9074e4e1c1708897081a24fc0f983c1252e5a3216ac3a712aa4e1c49c41b781fa0e941d382d507521a840db92b722aa590c0b6892101fa233c0ca923b114106de450871705aa0ea407e82d90d42065432a850d103a0b7c17087ab0b5e14cc29f852b121217440dc888911ca433cae384ef045e08dc9ae890705ca06da295c8a10e2e0b541d480fd05b21a840ca86550a1a207442a82e1103213ec35b839b074a0e9c41386790aee17dc2ba88290ca6431485e84870c12163c43f852a904f0b541d482d905c2209c329c4ef0eca194a413c2d5032a19541d387b9a156112c862476d8dfe1b6a350c5410a6614fc29d89570d420b6448746a18d52150401782e105be226c82588f68cab131c25d89a28b5f17e42d785a707520b54450871701fa1504299853f0a761954310867910b220842868957121e0b84919889a8cab17e42d785a707520b544508717032a03f42a085330a7e14ec32a86310cf22164410850d12ae243c35492df0db1195636f84ef05c2194c3b289008ca703f4484921b11190ea616a83a5074e59f41d492b709da256a287c6292aa90ea62a085330c8a228438b819501fa0e944ab895d099a18a42d5910f21f2446c1e384ed0d2a444a16ac19501fa22842a08533074a0e9c0e086452cfa0b8416a92b712ba18a426983a885ab15042998645032a228436282d50c520ea62d595a285ab105445141c1838203f417084151119070639386a903820b5496684eb26b20acc36e42d585c25bdc0ca84151132221c25d95b511260f0446941dfa1de) (ReplayFast.packedGroup 6 0x196c82148d39eb60c5c7b648d1899a53aa467d3cd04e63e82466c55b008e112ca2f48cba3364ada463d5ed068523160978a56918741141b948bf8afa4f3c0324059825a04bc02c48bd8c565c7245dc6ab0872384a45cc71d251922dea0083df0b3e1b72459c1f5242e06aa458c7230cc61a4a211c4231fcd03360668030915f07c460d48ada6d2038a453c1f503a206ac452c09d01461ff23c7c0a90142175a0a6c07902990a9614f878f054910be074842e91471a9c36c48a180ee52ba3c4d1b1256d160638286fb0d2501663c480588aff160428f857e8a1b1434084489f86b654aa44dc3570c69004600896b491330044b5748978022565a44ac0112ce9224e00893388f2f00443cb4891802259b2447c0112c8106160088184911b0044b3b488b80224b82444c01125b9221e0089602910b0044b04488380225802440c011257121fe008962a90fb0044959487980222c4211ec01104791d76008875c8d3b004434e464f8022193a05fc011017d21ce00893b090db00448cc486b80224692434c0111e55218e0088b6690a70044958484d8022495a416c011246120a60088f328dc3004437048278022473a405c01116e5201600891b8836b00440da4801802246ca3ffc01122b11ff600891568baf00442eb4031802200c22a2c0110a8910463df87bb0f561ec4208479d8b7a4e14af196148c5b1c54316476f8e2a4ed2362c3e72a151b0e06589768bef1c6c2fb46a1808e5c0a340c5e9191119e62ab8aaa8cab156c7bb418183e6271a033c18100cd194e008802924a10d2e1a595328c13011c89445f786ca1ffa2ecc1e1252116ce1af91ec8b5f0d64ab6458f8e2a528a2a1c35f2a59150630894368a7f1354a0e453b84d6394a29ac0cd00bd14ce0f287688a570d3c9e0450f89d25962246c72725dd06ee1a38a6e82eb1c4c2894029841a083c3c38028816f082c106827a805302dc014841b041a083c8bf40b7819e17ccafd4029842200b40118029041a083c00d9513277a4d548bf82cb0e0a176438080b703a64d4c1cb81bb091a143cad8847908ee257c4a6888f12de24ec4b488b312e6140434f817503d21c5c8d7450f841a00a4b56448d841a00a4b5693bd041a083c16581d30e021232286c80110e506ee29a820d26aa083c8bf93bd0e020b2c0e985432bc208441cb81bb091b14542a1802d04160834256847908d61104b1d8c2504f623d447788f3114a231c0868bbe83771c04105820d2b6211ac23b8c2504f623d447788f311fa23ac47488f90976195c0dd448b9dca0a7c7e04489853a0a9c77d4487a1a23f84186905088b313144264423861e3f12208d5b3064d0feeb548786878f00447dd43c38be62cf21d9c6850d161c2a1d4c07b25550e9e02b856d04ae51e21d2c5250b650e6e2fe85ff2c1d0bae32f857285d307340e981ae838312fc26b84cb19d1065625784a90d4e13da030cb9315ce16a45cc402fad560b8416f89e880575ac4b5d401d93722722008c02f003a01840158011032a11f438f82e9115a24a44938901038204bc48b921b11950ba60088477003a24ba0e0c01d00c20b8444541b78aae0eba017c2d900c100760088477036e018400e82e1113500760088991003a11f40178123117a043c1d48195133622042a0839b074a0e9c206898312da07044d192b70602255c1e183c507663da47d68e611f3e3e5417582e90ad2015c1e343b387520f141e18881005600441cd842308420fec3478e5b1ee63dc402b83b3078d0fee2108423074e0e940e089a3256e255c2a0802f0602220401580110a660e6c00e8e6b1cbe3e4402b83b3078e3d9c7e382e704560da44a343c7807646da1d4c02b00220e941d38fa31f263dd4225868f1f5107061d283a724250316394926280c3004423e8477032a01842a085330a7e14ec06284170bd206dc44d8947133622f44e3899105ae04d448796052e1e24bc0878a56836f00ac34b40c5802211f423b8993135622fc0308949032a267409a802b0e420ea49d34061818a00443478369036e11dc1e38417003a00bc09181c1005607ac9458060878f004423b81b7074e4e1c01588bf133a24c44d58993025e043c39093a680c30e9c47b89911136018472f40c5874e4e1c1e3899d036e22fc09780c511f600ac0088477132626ac39082dd122e227c46e80c3005624d49279398878f004433185410a661ca41fd8025045e17a434992632bd60f1c38543fb83b2004439486630a8214cc2f4870b0d2618041e3c6c90c990d761589226818b06dc1ae88bf074e4e1c4ce812f03d600ac06289ab0e42264c93583a9821e24c21aed1230021042632d88ba81fb0abc140402b8212004423e802b115a0d1c07e88ae82130424015801108fa070645382dd110904260db8417021106de23e8010821300ac45382df117d00ae1a28541005600bc180801102125c241b08359046e239a0cbc7290d250656238801082130d3c1ac891e80570d3c1ac891f06b20d841a2802a81fb54e400840c588ee0042015c533003a239c98e8237051a5612012c66306810046015801111a203f4062935d004a052c0ca8541005e0e9c8e182fe81fb004407e894e8057004407e894f005e00940a5801d0316047c01581ed11421c640ca8011074a0e9c95b896509de04342658fab1f2e11fc22593872ace24f2015c1950751)))) (q (q (ReplayFast.packedGroup 6 0x36342c88d7283b7156c00987c504d64644068855b0026140c2848dc304d6460c3bc8735263507663bc8735289d045e01c940a80cb045c6e081071bce01946e44117801a35dc68185030a0e354405a847f0296370408b8dcf029f004c6f395eb04a2460a08bd4c51b8a004c225852104d6379a05ac6710072004c6f38dc304d6502a006c22d001a02d46e4400d9bce02d4562822d00ca370408b8ac502a2003412f87c5006e242a08bc0b5158a08b46848065839e07640b5800d1b8653242818507008a15340328d031a1e0974226814f08fd019602281cf03b205ac6e185030a0e1f1412f847f0ce23d1c41b87470f9e01944378151089a371205ac0b503b61c242c540b59ba61dcc38186fd016a012c9e2877081cb039c07488f307ca38ca05ec2af23b902d66828ac5008a0e743b98de70f8a02d46a280bd022e389c47883e700da08240739279242902f63b9822d040a117a05ac5050a12039410283cb07b208b410584271bc61c0c37e8503039e075428285370a5e14f405a889101790f2e2828509002e0f6a102c5050a124f14a0980170a7a0f82072cac51bce045c07294c91bbd03966f387c5158a01141ce86bb0796351c22b820507e638a4072921500da49e235dcde71b864c544374117808a004c2138de30a061414074844d10de1f443ad86bb022d1dce1169219084e531c6f147718db2109ca738de28e73355c6af83e51ad916462ab88fe88bf109c6f18505039e07540d585030dfa1c0c3d243a38a72192a128d18f04a1053e3389317075d004e0098d04807b002c67a4013829e57ac6f388f908be004c68f8d528027053c009803d11f2140c2838ddf0d1e11fc0a582510746374a22fcde7029e57ac12f87c5002600f447c85030a0e360c6b880370d1e11fc0a580651afa0e8e3a4844d0fa221ba0a7c14f1bdd094601c805504a201920a7c0131af20c5c6a988f9084e378c0058d2f03524c9201ec41d299253140a7401391ea004c01e94c929c236ea01ec01311ea00f46dd8db319fe379caf58daf04be370c11688f51a9e1134a2a886e807b08b46ef8d53074603a401e85911a5e117c6ed806d045a354c0098def1a0a00dc6f395eb1b861f1412f82050f0900f60098def0ac2184c47c870303aa0e541fe82fd003208ac1b4935a802700f469785911b3a081c009459191f21c240ed82af23ba162e13a82d080271414283890f29862b1401e8d2f1bbe03a430283a31bce152c6e1858b0ee6341401b87c5002601cca7e8dda807b1414283890f29862b146ef80e90c0a0e8c6f3854b1b8600f445f8d9d040e01ac2c587710e721f14682458b8a0a14242c585910fda37aa45fcdd30a0a141c48794c3158a117c6ed806d007a377c6f3854b24ba34143e287c90e6a1f443a487c70a0a141c47c890f29862b146ef80e90746379c2a58dc30e5e08146c7832d04e222fa487c8f51b592436013829891f323e46de48f591f223d41878dbd1bde341401b8de72bd6341402a825f0d1e48340a5890baa4a019247ac2e511e9242600a933091eb242447a8d709213354c47c8d1f1b79241e1a389be92030d1c53a48f991f22b1418a89012bd637ba480c8f9158a0c546f788f9158a0c1c11783451b5a158438381d90682184c17f801904fe08aa47cc9072bd624041a288f892030d1438381d9045e0d0448089079af20c4c6f74901868a1e2c6898d7891ff0c3c92d48fb91f6011401d8cf891f7355c01b8d0891f335e46a983111b7923de1548263230d23d66f7830d1b59236e5dc8bbb096e2f020a7c5050a0e053ca6188db1ac523a6302860711d2360a479c5070a0a36c4a618e1c91e3141c2828db9298638ca474d4e11ae50396283850501ca03a421e8e34918b07ac46247eda96e376a213c7ed084e12c438186fd039e075436d81af096223a2477cb87096e2dfa213c4270a061414475c8e7194a32bc25e8c9691d3041c38186fd1c75239e47384c9096632a2473cc9d096e325246fc12f274d237625c8b29096e2c8225cc4b909a232a246dce35062e360a46cc483089232520a7c14f1ade352c1868d4e829f053c6dd830b1b191fb6213850511b2117622e84cb2a3d117659084b31639110e29e85310ba1109e46d842709621c0c37e85030a1223741f583e311be34bc20d80d11a1237cc02b84431b42166415987ed0ba5110e6f382710742141c282820700e611746be8ac5056a157c01b85d100c614f43a0872f01ca03a42218dfa91b752e446d48dd9bce109c281850911ba37dc71383f10a9a34e420d80d11a1609c44738da30b320acc2e8855d1bae38a402b84512885239e6f382710a9a532c22e8dd7001a35fc02b8e29158a1154a2144278e121bf430088eb0a12141447383d91bee23ac284850511ce0f641f884271a711f1602b8dd6884f379c2a685090a0a0f646e185f50962105c4748d7f04ca011c2bd883710721f3c3c083af0f8a114c2288d67084d117614e80531bad080e1d082030a9e15ec22e883091d70f8c6e948e9839e075411682b529f5239e46f859903b6489a472c01528b5238630286071bf653846d748df91b6237471383e31c0923761f783e91bed236e2828509237a236c70283f51a65236e1f783f11a892366281850511b22cc459184bb167123662818505261e14fc64b465f8cbe1974382887d2771235e1af946091ab) (q (ReplayFast.packedGroup 6 0x53a402489611f01259e2ae893f0ba925862a789270ef21cd4a2790a488330a6c24480dd00a217fcae185e90b3200a44b085d5127e117c35486db0ae21514213820926ba061c058841909dd258614d848901ba258c2ae896729d225840248953a1aa3e2c22b895292cf105c02849618aba01442e2853109120a6c06e89630bfe570c2f485f5016251bca74817b009225944b095c292cb07e4a24496192b20e2c05a833905fd2566023855b07263fdc359821b0a421de439a84ed289e25624a9c3170a41093683883171edd080eb5b89e681bb0a9c06e8ef3049a0144792854f0bea1e0c72540dd854e3c9410182a71c9600a4244859900a224fc1538f2900a217d4244840b0b7a3c7c06e8f1a92a303dc492493f8b8a1c9400586c9127d037601c854f04ca0a9c06e4627a5ea15fa101c2a71e4a153c13280510bea12242cc82a70536102c2ea85bd0aba3c7c7948f1b008e392c06ecf1d0ad2513c4a688371072080c3e787812736189c8c1405192a2030c244859905360144a5682d080a312244a880c301a2166414d89612b86014420a82390502174c07085d10f0a110c2ae80dd215a3a9c8588f81062e14ec85240dd849603741c4806501f6520206ed1fd26ba3fdc0c3852101ba13bc4a9921c80a312244b095c312a2030c2cc829b0ba603842e889630a5a15744b281d12a9a01448fe496580f20a6c1e5806501660e240248ff705b22d924b1c26504c63ac24b0c2a71e4a254406180d109121664153829b0ba215747948e4b01c607dc78e853b062e0c4c76c93251e11257e442814e92bb1b3c28349518536254424495c30ba61ae422180b128de4d744adc281290209ea4acd0b308a242e24abcb890a2a2556203841a92a7115c3f64951854e3c6c1538f2504ca12242cc829b0ba215747948e4b1e3a15a4304873129120fe420d85151e461144afa4867ad661742244c489053a0a6c81c826510ce17d42f492831c5a40bc05780491d023d84818894f808e153ca27883710721d1c3e78781285e21bc087918290cf0a6c43396b3295a4a1a433c489241650d414e829b0ba6110c20d80b128de458c2758441206e57d481a8445205d1e4e7e08fe11fba3f147ef8fe708a2219c3c9946a929b1534a54494b84e215343c1494980aa15aca294947862a3f9a4a2c6771e51250e2c580ae92831ca435485c5110a02d42f38886927f07542a2493d8aba175249dc0f7006124e649c893b137a04444db493b821a043c4e94939938a284408589d68daf200436b4937aa460e6c5d6493193f20d44503492f830a12aa496c88f094d24a607d8148924f156402194c0924b109c17f43e18b3e0f82251c4a30f3d060e0c1892382fe00c2490c34f06ca317a48fc13f0209246e5b18b6114a22d6a48cc1cd2581243e09d8064921707ec47fc0c300c9108e7fb84231ea10f5e1eb86af2c8a101a47dc10f06b21c8448c48f9852a060c96d82ce91eb098c1328ed485a7194c16948f388b64f3485b48f180ba016c03248e98a964fca081c1030c3a5202470c27327c523761c48064919b435cb6684570a4122fe2ab9268901f115c40791d7036d220e013812290d7140c0ce806490cf0f8cb7f4827868e44723f6c7ed104e3ebc2288f94904f11142238f9c8fdb573c7da47c58d521b6a10ec31704391e961ee83db0b3e12aa3c2c0e104a11df6032888902391dce0c38395072616f448d92b68ee345345ad839b86a224ca005c00b07350ece00583b28eb7002cb10411d8016047239cc00b2d811c2e00596ca8e13002cb63470780165b62381c00b2d91014600580508dfb002ca4846e18016452a35dc00b2d111a0e005965a8ccb002cae8463b8016199231bc00b1a55185600588828b17002c341450980161852283c00b2c1d141600596288a07002c82f445f8016462a213c00b25f50f2e005936484a3002c435422d80164df2104c00b25f90816005925283bb002c79e41db8016219a0eac00b2409073e00586e0829f002c413411380164682072c00b228902d6005870a80cb002c0ee403d868a47da009c17d09d24aea007cec31d6e0fc4727400da6f62372005cd050016003c006826700720d1400980650c761dfc3a3803d1bfe052ca178e18807b004c007800d04ce14842828503084e378c27686b700160d1437e8707007a115c05a814b299902d6009863b0efe1d1c01c942f1c1e53146ad40658a0a140c2138de309da1adc005800f001a099c01c80131c0e23842ac821b0efa210c31b86771bcd00f630288cc8017003401e8107045a379c00581db1a6500f62138de32992003c00682670026140c0e781d50a0a00f42ad92c509da13bc36a818b035653f439c815101ca044a01ec00d001e355c0a8814e801b003467e800f1ae205441028de6801f003401e8d7d0412003401e8d2319fa0194009800f0ce21a3c0058d8d11d2115caef400f801a00f40328de7001e352c102814b04a100f61048065084e378c01e80b5001e531a12ed4eb177500f610484271bc600f408394c6807b00f4104cd05001a01946f38dc30026140c2838209045a23ec6a9825104d611fc338940a84a335f400984271bc6140c283850508fe13b4338868f0d6e212c6c6422d884e258c6f142099bce1f14032800d0026052c0b388fb1aa608141359407230508160098d7d0a9a399c6c194c929c2) (ReplayFast.packedGroup 6 0x5c1018599031a17442ea85ff0bfa45ac22f81d323fa0cc4492439380aa09440318d9b215906e63a080d105360144125820300524d54ae387870186105437d8701000e06e42ce85f110d2147c8ae92f92a72072400b83fb25920e4c3b9919b0c261b64af3822510ce15ec12887848e830a6c028848b882e122a14fd0090542407a112cef30556407a104c083292d080e3a0829f11e60824028829b12b230fc1128227002e0134297829902f654dc0d5926303ea102c39485bd06f22334ac69685011a080a4acc05105361d0494d49538b024ee24a2d3b915411d0602888f3128a30fc16282370e812516028855f053e23cc014829b0476218c0088945244e17a44a98725084e4d740c6801722b9254e479829f00a208ec014855f0536218ca698010928b00a4028855f0536218c221801090c7074c0e694bb0355173e2af85ce84070a6c7928f2704de080a14fc29f041254dc14d88f3128a30fc20585bd12a63c947938e4b04e2080e431820292a70aac16b90af1d66434c860827107ce279a4a2c05105360a7c94d49278ae25bd2411c7250c02001c0dc882d0c82160214fc8f3053e30fc162823700a21d0613a88cd04121d049dc840b144e16f44a287db8556036c7594741919a014414d87410fb60aac75980db08fa289a3edc7db0e9a158423e95f50c96184479047db924e11f48e0429f80a20a6c2af915d003252ec13a8209005208ec11b89530bd2208c4ac829f12c200a429e85990b2a004417f87db1d020e4448c902501b627024acc5e9046e08ec14d80512976157c13a88f3041200a47258ed902a225644b0c5d512be25824acc29b00a252ec2af915d003200a429e85990b2a004417f839112323c1416b89c0904717a411d80510536157c8ae8017297609d412588f3041200a44118f091d2a25641618599031a036c04880110baa117c4e9895d0c2e4e4a4a9c29b00a2157c13a88f312a608dc104874108fa258616b8a2692b33c2474a906d20c6036c2a6903d00ae41924a9d49b10452516793886304963c947938e4b1e3617e401d894d0ad23c72494c45121a9249e4a28f248673109c19c87390a8923ce14d805104122366025851f2d49233678482ab20dd219ea28886385564062411cf09053e409a3edce8102a23d823c4c19509dd1e167578e5f2cd115ee85390ab1f022364854420980a20a6c1048417081a122c61f85bd0af6014414d848b0f0a0aac7928f1b1e3e392c13883e52d9d1e1675990d3215e3c9c860827107ce5b3a2bdc29b00a208242068417091630fc2de80c304ea08dc956857b20de1d0616c8aa88af70aac7928f1b1e123c7c2fc83e515760d3c62e45218e461b62104c02901c2082402580c3237e14b429780071c5a4a1c0598299083201741e5420981c2012c0618415081a00a411c851f1c5a4a1c01880b3041205dc0d78521105614bc8ed45218052012c05982390062030c1168297076e1e24276451f800e476a245c55f10cd106612488890ffe0192153c6ff0dee1a4a06ec1a703420192028c0dd054e17a471685f500a20a6c20c80af006601242098e6d1fb23f8c7a8854d04e23f6ca278831106e1cc43a387cf279a4f8ca1788e908b63f340a591e71fcd122622f919d09d9106620b82a7854e01447368fd91f7a04547f142518076015412842a7854e034402884191cda3f947ec82a11f82122420684150b7a3f741f287db19561f443e487490e6a3f8c138857f0ebe0002244c0510bf23f8a104c0e10411106615380c301ba014414d96b329aa174c2e88e2d059e151c2ae95c31fb23f8c7f380511cda09c401d80dd00520a6c07083b71fb602cca5f804911d23d421dbc0c3014605ec9ae83cb10c623c42eb87fd12510a9e06e829b054e012405794e91c5a482c0dc82a988ee106a153c2d705520a6c06e8051054e53a40198e6d1fca3f8c3ca8fda854f0a6c06e80b100a2482c20d9663054e46f4aa942a985360374a3780b10ba6535422186b91c5a08dc057804905520edcae142a9a4160b3c20d81d3039a13ac0d742a785b228f214ed20b08350946031903d0e82147ca2e40dd80a2122c7728fd91cda036c7f182711fb6153401a805700c640f43a08ecb0e62487c2de405180a20aa406e901f21a642bc759811592960b6ca6540dd822a0aa414e805120760a9c793829b215e3acc16190d304ca0372104c04904a10376070807901ba028c10482518f0a228447842099f1a08241288311061641bc82a832d0c260bf417f80fb07950376059947700923e3410480dd04a3034429d90b6822b0aa4028829b054e3c9c14e903b215e0b0c86982651d66434c058946f022a3e3410480dd0072208c290877708a6113439890cf2192069c4798540841323347c6411580f207740d1805d04a10376188830b20de045482a405189120374ae180510b320a6c4b18419248a45ac058946f29d2074c0e68033009206bc10d8209202a42b475390b11f021634a3a892684130a6c2cc916b03a607340d7820904371574abb4209a2d6074c4b1829b12ca254c2ff85e903a608242fa85990052086c2bd8ff705fe17542a2866b08bd15ee2ff85e903a608240e685f50b8a25641c580b505fe19b419887590a0a11fa10dc55b04361de439a944f0af615ac80b4419853600a4244859900a203744b38963083242b485885f5082e))) (q (ReplayFast.packedGroup 6 0x367619684271ae51cee427873b27f1366e6cd8d9d1fda0fac7734d9d87c60f9c7754d9b9dd23fa41f88ff4822f09ac08b470f89ae50821aac70f06a900460148010911b00a4446461583ea18526bfc1e11afd055e1af815691d30114474480f808a203a25cc4cf097105c638d8170914f00a44534893a77a224a6cbc0072ac51e5e297879690e700a44394829805220a2171c00705c525e6026897892cb0abc4b243d78bd60f5a2e7c2b10b9d23e606388f89b1f011c9cd46c382721b0a6c6c5c50b7e00a42a24d8380764c621aac355256901c6103807094af07ac52b4d7f825e46121d3c007074d1e0e12f878290f3084443c4d7d800e5a6a6bccb4d13ff0b744ff4d77800e2d9a6b9c5c7005221f441685729ae330cc60f8c2d23b22c2269ccd3909a62d026b7ccf91a722cc26b6c5af15d12d9e5b38ed29893184c6244a9d953a0d641ab8a7a953b2a741b08b629acf258c73682711fc5358e19f95150ffd26de4db820d0675327664e835b138e2e1264ec9c716bd2c7664b8ab3163a546c64e4a51923a29424bccd9729fd21d60268874889311244bc90ec9abf39f4b624d5b9d5e09c48664d57ad8a018456a905d12ed2206a8a88809aa70d6c1ac8aca957b41ccac3900c937b26f455e48958b9222526a8cd391682134c5984d4f87ca42326a5cae100c9351e34b8b808c7718ec43e463d8c7a41b25b5cb6b06a22dea6a2c5bd056d34e626a84d919a534ce0bf88529a2707946894d2f953a312c695c1eb1a25348e1f5800e95ab2e9453d8b932ad62ba2535cad514d5347e6578b232ad6325a689c71525a92b5656a8a9d265e2b1a687c71529ca4742685c6df1a13228c277467b8e1e18ac33d4cff99fe3aba682cd051c9e0f9472a4d0587e60f9c7634977a44a25dc92087ec99f3142c9b88cf89a07175c02f4cffa19a3f8499d90b299fb08b43844cf9acd213242658b2899eb098c7fe4ccb8e26565493a4a93a32a5584549484d8b8a1c9442688011395254ea588895199609fa44ad4b10e4a4eb444a895303b62262665c7250b8a16fc49f80aa99370efc4384c8994e22d645a18b4d20062d4a4e0c725041a27024b9c97301692dfe5bf8bba989318440824c3f81060f6a61ec09d014600c260dcb3517e9125624a84ec82b3001c0ac4bef86c20d345414bbf88ae113c8544b7f978216a45784b7586c60d345e74b738cda11fa5b3c36306c22a4a5adca71069e2d1259dc49909d9044e29b853d0cde044a59ad3bf1d051b0638a86c125a64d9a44ec89d20a52cbe7f08eaf04d64332588c09d01462c42477c8ef170129d62668a74854740dc79182a31fc12c463ff803100ca03fc1a140678062525c0334ae1830a58f2568c027292d2b1674f909904d63f4a25fc45d194a325c25f8b2288bb2cbc22e4aab8fd62aac5c047eb8fd62b942638ae68fd7132c3f54aab973a130c57446458a0e191253ac4d915d129be26886c6938f0d5c4e34a51993a018458e8c9b2e2e325a3b8d14d0ee1292e01488990db128b6024850294432bb41a88ae093fb12cc59d494984be25224f3c5a10169275e2d0882a9393272480c45918b22435a4e4c3ed227516468578f8d0b22415246eca7306b629fa0a3c14711ba45e23b8c771138f0d8c49949c596ea0d445d549c1847e26fe2df85c51002264a4decabf155a214455249b9ab9a50324dbc667067d26d6333924a9237246c5b449b3a6a245aa4d8c667068526be0858932935b020414c46b1872e1ab435849ab919a3de24d4c7390ba122864ca80491141222e04e888a934f1acc7ff49a58aba002c32649a38b1602ca4d0c50923f1267e0b48167035926768208a6d1591266e283864b0a5a19ba4ccc1f70359265e026915b0f11265607080df00c9264e33380b493230b34167805b12f9263653b8ae502162d7a4c4d3730559261e3918504930b00a405a82d10cce15c412449838bd200a43948885016925fe1c9837692fb0754124497b816a0754333824892f3114c3f649778fda115c91249758b2a1ab42a24973939619a42a2497189a22c224b7c9bd069e282a4b6cc3b186e2344613496b949a28445258a2110a228b24b4c8990b01259e33b88ce8d631ac42a24965809653a24b0c44d08ae3d0a4acc22d23f123ce76d8edf08963b72466c8cd08a6115483f48cda0f2115c84e466b88a23de2333c66b0cce1512433c88f030a12b2181c2990a7a0c0a431c72300521a1c34188988b3f167c05a47db898e4c423c2c6870d1a02d23a0c07d059915ee2cc854482af043c0ab451f8dfa0dcc1c9c6890d2202d2155c27112990a8648982d0844f1ff44854225825a3a32101c1f5035506e601d854d107504562ea86a30a8902ae442869280a3057c0b28064800f014414d800723ba089c2af8114800f02ac10180510536001c08a855f10c60b448b58912800f0a6c02882030096476c9ef8007044a06e214fc7390e061752128c57310010896ae394e8822b080c1c982250af60aac8698115215d06e6101829f04a206e408a90390542434a128ceb305423a020dcd02f054242ba055c1b90496080c13f851f053601441019355015630fc2de822510ce0e4c12887db0af50e4e75982ab1c9509461c98251006a3c6a055c04b015515ee79281151e35147e028855f0536080c014851f22fe110c414451f80a20a6c2af915d0032) (q (ReplayFast.packedGroup 6 0x96e7d3825504fe00fc4a784170bea4eb494e90231c8a27145108a75011613dc7978ef51e8a252c7284255969600fc4a7824f04b6552c12a96e11cfd2d2e01f847904fe00fc20b8fa71f523e8c94e93ad0b4e001c5a54fa99f4e09fc01f894f049e096c12a929b1cff09fc9d68e7f253a0fcc8114fa784fe253caa596c5081613dc16a85bd22fd3e8e0038b749f2b280c0458b00811328ec0448b229ecf33e4b688cae929f00fc4a7841715964aaa638c07500a1305e638893306a2305a7b2d459223d3cfe74a80db1e113bc6499835118293a86750831506123d92750cf8f060e415a74dc28d22fd30166028b569d3330241a88bca9cef011401d8e5c9aef200436c4c71868e0d6c6384b518cce4a725a5cb5713be2d0c5ac81ef1eb12b2e0b2815f0b15253e01f891922d5252620b89769283268495b4907978e0d445fc48f781520284474c7fd2401236e4738c96807f104c01f48cd95960d6c54d470b920e25ba14bc4650e1502ae06d8eba807f00fc14b88cd0b8200a439485c7015617244d248cd818a00fa14bc27f000e00fc3948417005205646cb897722fe1d040eb8297128200945ad954b1911179e20280648bcb00a42f285e712d1166ea2589ba87830e2c79f43a78b3646aa12ec58911ed016646d825c807f00a401f805904fe21941d385c10b8e199c96743a7807e09fc43293ad259d05ce2da847e80b309fc6bb803f8bea552c1e08059053605cc01f8e97119a3c2a01fc54d074e39dc01f8e98874f15341d380db0f063bc21d3c03b0a9a06e44a4900e82e73a848098f15210a036c1d3405982e60f04205954b04fe105c00389df16a62d5c5388b490e3245fc2cc85bd05aa086c4a78f151c923c2c7788f0d1e320164a5388e9274d253e06d8e9707ce3a6a1e0d17f04fe05cc043954b0b4e105c2cc82b3029a570c058804926aa45ac0bd81cd000e35f44ef8b5316ae2d2c0f887190a26206c3f381af0962086c1fb918d07822d642748b50929b27bc4e789f523b227920b9cf6702e63e548bf41739ece105c0b9896522fd05ce205954b000e45fc7f884170bea01e42de8d4f1efe2534903894f20f63f3c8398173289d3dfe0d492aa929f0f9484790811eea253c7e84f67aa9617d47b34abd8d2e27ba54bc9ef2d7a27d2466c0db152e2af2335c8cd1ee219ac7bf49e793ce20aa152c0db05493e8637f88809f3f45dc1d64f9d940e0d944dd4f49849648641274f139e923c4c1f883f321353c4e78b83ef1e253e56156840b0b793e460d9874d0dbd3dde9b194b32be10fd689a8f1b215e0fd48554f69aba632b27aac4652b71353e7b48f5507de353a7b6c6ff0ae53da683e909b07c642427b3d06d1d2a418c805803b2d412536843909f20fa3a8c7eb894f1ef90e961d683a51299017e0e9805e82e705cc41c4f5b815202844404f55a0f20fa483a4f4b8b1602b27a4d07d20f20fd47854e7bae12240212ac25504da39ea7a3c5e911252a5e74b82572019240654b8901278d3d0e5d1835b16c5036606c82189e831b542e94b7596ea452279fc5a10d693cf60d480b09e67104c2e94f31a88a418a795c66704864a7278ecb45168606ec5a348a5805222920eec20f009201e43fe81dc9def18a45ac4e45a84e27ca12dcf1d1c8a09cc12d8ef6867b199c19e40ed87f203b2790c54d0aa6427a78fc03b008a396a2d6c5ad15753c7678a8e4904be3bc2782c389031118fe072926c8c7318fc291863892030d644804a9786ae0d841a68a968b5b16b455f4e3b81fe0e52126c24d1f99383e714830093fb38ec1ab8e0e8383070426489fc9dfb0c2c8264e678cc621a477548eda1de23b47fe4d1f9a3e2ae22c7c4d30b1d145e7aa95d889eb145c73384f49de73bcc7f6453f8a7e2cc277dc185187d3bce879830d20b53bae729814e9dd304440878a669a27308461d8c3716161a6c2688d129dcf283c16e8b5e9b47368c7f14edf8d9e1b244c94edd83a2592a76dc185095d3b4e0ac95c69d971c1416748b5916a11fa763c159059d3b0e02292669d2338a40184e839352174a733c88f016925de8b586b88fdb0394091477d841a0ccc3be444992ee1fb422a844890171b240ea880a9cc309946cd4e55821e231270cc69716c537ae5ae8e1916c50b568a082d51bd60f8c7874e5384860baa727c54f25ee0862719c00704ca511267ec3571c65128e2518cfc9c772a041b08b429c6b4a4c8be4e3386c22a62714c0ff01f60192713c59b07bd38760038e1c9a13342427b4a7b8d2e29ea70ec261050936e639186929b3354bc6cc8db88b3f2a6c1b08b608b37166c2cf42f785ee0d0a40bcb3d102d10f6249843c9c332da48ec8ade9c1f0d645384e079586560a46ec9c711ba38161b295609bff261c1b74dfb8052053a6fbc643029d37cea4d88288b3b16842ce87849bdf198c39c4deba2823c2a6f3c5cb01553666a978d9908a644626f1c7230155377e39186da9bb716f415e4817902e02d26ebc159250d36c627481b297df0a446d84b5b97de2d6a6e9c415005536862b48da09b9f074c1674dc98d2e2e4a6e2c98b0835370e16f8caa9b8345849e54dbd95d62ea45d091d916f136ee43482d09b7343dc22a90ee9353157436789a89b6714b4b164db1848615126d7c6671101230629e88c09b5b1c141a146758cea2f8a6d1d05306163e2a6d0c2652815) (ReplayFast.packedGroup 6 0x58448994a7b897e29ec50b8ae185c2311a53dc449020e131c53d8ec912220b84a14931114152b567e88b3b06e52aae1708cce94d71a5c56a453580ce166415982b1041e106c6e2949f292a101435383930a3e0de41b8816102ce05a437e804f0bce12845a582410a69147e107827b072608e411b83730a3e059c0278ae0897f30bc1e1c2e1141d089eae2837881f7083c1618239051e3a4204ac0a1015200c2033c09500ce029c14e4067812a0ad41a2806701f609ec61283c306f21a3c27b9325044d0f0e1a2816709ee381c113c06115de2b4a07dc09500ce230414e8227290203fc07d8994844f025414d82b500ce381c1139325053a169c2118345250e1c041c88d7109ee344c535937115a5089e0b481671c0e11cc27b88c1053a037c4ac84491ade2e72080cf4715a5019e04a829d014a027c2e5802924161e1c94383c30e0221a403385cb005221a40808239046e4f5480b41018b9600a4434837906de1a3c120901680cf029404f8029056a0a6c113816708fa2aac361885300ce04042778b9d08bb117425f4b9d99c23e7a555c029068a0dc4120806709de36f45558b2f097f3cd425f4aab89de351c5c58b9d155631426dec45d29d535b6a0883d0812b0a7415b80950abe3ffa04ac2b70abe0a74a7681c9012a1a3c4858ff8812b0a7490d809494f72a7c9888c1894db11fc4618e4506e502567f39325053a0adc2af80d105360d143c3928704ea557c11584b1002e0f0c6de809514da0b7ca75871f14f635b470c40959ec23b647c08c05012936f6aa0869705be2e4a6ccd44500a743740298eba90af00bc6cc8857152e0b846de485784ca09c442b4d879a963eac6c38ef329063b0280cc697186d405e351955f00ce13ba80ac16729b9404e1b383691185403e2288f80a01b3e3c22990b09187230c23f500b809a503c30f5009a99e47a407983429fff567c9434ffd80223fee0e981cd03553fe61bc8373043e09d417bd6f305ed187e166882905961c14380865301ee187a7fac653059d02fe05f92ac9fd701fca4b4fe99106048c3ff80f706850bde41482cb03ae0bdc3294fe7a4163f040fd841a9f834b8c14e4f5d9f8240e4740933b206103367ae91331f760f9c794830d209d032606480cc9fbf249c39c4fdba88a3eea772c2851f7539a677294451e351db637c876c918f231c1b84ce1a18a3e2422690aa98d731ac639865b19c12b4673494b6925710ec8fc8ad10445179e49585e69fa313dca47816704053ca6b858f289ce706940cf8064967711dc344841b0be6262c1c987031675220e00b88829c8b39149c346198d9a1864b61425384a639ca7e3c56b10813ef601485cb10021b6a7ddcfd9209a0c34858461b8c364d8a7d7c0290b963eba7dbc0290e4e1b6c128c6ff04a13ed63ff83429f334e5c7cc4faf8db6094638082508a6b1a9c92a8127094e1ffc0c28535292d3eb635396dc9f5719542ac854f21ed3e667f3828521613ae66b78f9e8a1b12ec2864d4b9d72352c7cc4fa99d923ae41358e429f4f0084a4348ed9e8a23b27d1c50923fd3e7e5978fe1288a42aa760d1171d812bbe57784d709aa2e1a577caef09a62b927cccfeb1fe53b06875844721ed24a649490ac9d7340047fc8fec9c874464877844b22211ee63dc90d0986b390c75c84471d8112de61d84b718693a6e61a84b5184d311661b8b0b099e309a259c4b30992311229fce9b185612cc61644bf88ba14fc25f4f498df22daa7a3cf47098e132c5844f47961a13546164ad395a63e227a2d0ef1e8a0f9c8834f35897e12ec26a8b389e5b05f42544a6b94d6312cab58b0c96832d0425e8b389deb1e4c7ec4d6f9ade59a2778c6a90eb53af664c82e114693a6e26384bb1881391672295909cff134c82e8ba49c8b52cc8be4e3da9664d1a6a5c451088a3fea634d5911c7a45f2602ced907ce3e125ebd4f720392dbe8cd842296d71bfc38289729697165c2028d4a84a7094c75e49c7938e3012510c8b522f1252643692009287068c4a145b79f3e16da486c26704e63ff2370c93317762eb44558a808b433edc91f8fad08963e6212ac5a107162434370424f911e12ba01fc03f08fa00fc12a8a21049d23de9eb961b1265093e1278255007e1fde014825b91ee22ca127c03f04aa00a44a4825b0b8a16fc5a8824f0ee209f49ef94bb1165093e20b803f04aa07d44a4825b0fee046ca5d827d02be250c12780290b8a16fc5a88b4b23e24cf40038f1c969700fc12a894f0fef00fc12a88b3007e09544a4825b03ea246490b87f71e924f7c13e921109d21b543328e6b000e2d3212dc25b129129d6778835b068e31a24a4c03f12920954510c11b02323d1a4a4c03f04aa2524908497797025afc5be4949929225dca5d93d3049e09f400396da92ef00fc48c841704fe25da4a4c27f129123ce479896192c23cb479a4949807e25249d6929d0ee1253e08c811b1297067c32980509293252401f825511661924a4e824f17ae5b6a4a4c03f04aa06a448c894884ab09fc01f8255129617244a780290b8a16fc5a88fa2938b007c0c6494f84fe095401f80292a96252c2e485c50b7e2d4423c8007168a2d4c4548b4292975a7c12a425b8052208a12ac03f08f22d2c13f803f082e00a412a8fa704b6169c2e085c716a2408c72289c516de288453a871303e6022c9518e9b16d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ae40098b9d175e187c5dc8bb69a3757141b94bb98ba61db48a194bb224e0dcc11b8342973b004c30f86b900262e725dbc0072a052ebe00985d30c3e52ec27586b9173a001ca81912706e65a5423f4b9da976110cae291508a1b2ebc5db8bb1176a2ee42868bac8dc32a045dd9311175916d611b85b48c3f004c2218ffb0c3e157c2e885370021187e30f83730c3e004c2e981b309d61ae41268013000e1b8230fc61f06f2004c7fd823702b20b424a3c2370595187e0098ec50d710bd60a982410e0a2202009c0670026230417a861f0abe50f415a89470022145489c4b6b8abe3ff24a3ce890c3d19560fa8029224e0934a7f80f722a2046c0bd890f0192106a30fc65509ea004c46082f5224e53fc07b9151051a0adc9b181cf0dfe3d6a27ac655049b093473f89471ea1004e03380130562482c15a82f50b9600a427a94d1009a187c11c8889083607e427581b089eb06cc275841a8027172c17a84f50fee046c08c80130566073c30f40138232046c3298479056e004ca4a894f2abe255227ac2f50eca172c27a8b6b0e4e13ac7db8fbd0eda346c11d93612bed2dae32a82f50eca449c8be915507ed13d617a84f509d6557c0d982b316a302a46fd47e791ba56fc55044f589ea195614095f689eb0bd401491270836482c15985cb0b8606cc6d88edd0da611fcac88b6a898b2bbc6b742f585ea0ac415a84f5098a08061008fc0898b0bd415882b509ea3f9a17ac06705ea3a44afb912718d200bc52e863124390fde42b841a85eb169c27a80671d220bd446084c523ee53fc8938dea85eb04842e58eb90052170c3338e9109ea019c4da8b511d4203dc634824305ea049400b85cb0caa3d940a580670b4e00a48fb82b7058a0b0c3818051031224b41df83f72bee297401786311a962e74a148f1887ef32747a181f30fd6492440d87e707ee29841ad95f69d77449cafb4eb99d2213d40338771098a47dc9b08e188c5318a452e4ea18b86172c79588969d3b3cc47e64e9189ea019c1408e8985620a7273fc31106263e3a733ca270a3e29d261acc351d912e767528e9708963a7227cc28f173913d623c84f500ce237473344f588d6019c23c84f9118250f40148e8904420ad4158959f27d239fc98e866f1e1241c427a9141272d39fe73f8aa09d13019c14048679d424e4a262c8f9051a4aac15b43eba0ce41ac78483eb00520adc79f821f10ce13126c3cd87147d2c2e508808b161539a6026850289f3019c7348479024239fc74495bf09f13a2673480672b7e57da73fc0672b7e237273ac365153d39be16a802a9cd311e40338aa11cce019c393851504fe08ec7de4e67824257dc27cc01d005e297408784f89cc338a417d4d1b9f7a090c7d74cf19a3633c2186d04f21860c347ee44c5948227542628a389caf3e247f0831721a139169b195729c6b29041708cb29bf738b416782e9015927b65cf82e113d92abe898803094bf2abc52f8ba8988f08e46234dbd8472193a6c3c2e1196135c600c8d47a90214e4a43451b8a361cb2691c455201d19567d586551fe6152c7f74b6b96d611a211ac373202608d423f4cf59f020c5c8584829830a093a303c28f18a1085e303830d27de085a175c2eb1bf50be641482f918a133c665784c319d1232e46582fc99c311fc7e48372801f33840078d2307c63932670c2631b3522d61b988b5118530964e182e1157519ce9aa841a865b3094196867291eb23d480282711ce92b8e5718aec991b4e1c71a88b493c327845b14c459e8e3112628c6530595311e162864e93c32d844f08b6925021324b724b9d847200c24fac9e113ca27a44fa91cd13dd094e1298b8d84e20994738425399ea094a5a5c22f1a312cee74480db1dfd28be59d8f889447296c5118851145d2ceeb72830f20a12b5663e8851195d1c6600b822a8cfb1c6433e4a6195da022c4f943778a2a1122033c06708f20dda494c27104ca39ba479ce5f01b623ca3dcccf105c229821bbc9290f7209ec2af83770b9e23044144a7b9e5242c2437d4a710dd1ee6033847706f21ee40334a6b8566013c07d437786ee24a6033847706f1215e905949513150dde03385cb08ee0ddc13d87b9846e5482252c03b008a395a1bbc2b11ff1019e03382b306ee0724a76890b00ce0ddc90d84a50b320ac41a287b91182560c535885718491ee603382b306ee1034147921b094a53b4158820f0b961ee4347868906de4c947338eeb009e0b14a93901691db398447647b986f212963dc836d094a019c158827b06ee1664460958310af0ac414d921b051a13dc0908eb9191a108c08047b980ce0ac4159837704f653b40e4890b171914d6107823b058a257a252c067056209ec1bb82c50566172c158827b29da07242cc820f121608dc11d895f06e5014e02990ee86ef48240338dc5292a14d42cc9583010a4fa415982b1051a5ab425294390b4e24a41bb8393093e1ee21bbc34506f20ddca52885692533f4459d83788f7300ac0178d4b0f7224467d482651d811ee673f87b88a3f3b2406d891086ef059c396847f06ee4e1c07c8296894b019c6e280852d5a08dc125828d0836101429a93e90a8e52542cc958311820acc158829b068a2b5428f82fd094a127c37e83730ce224a4af48ebd090e39a41f88fba9253352c93282190efe1de43e7873514f6121c6c38929186a) (ReplayFast.packedGroup 6 0x237400b801907ba323449291271c311aae27684890d5627d45678ef31235258e140821f05620ad429f85c10b8e040c01485ff0bfa104c23f8f4912e625444b193d913c252cc510845d154241aa4f0cacf15421d6c75c8f3f10ce274a4b1c1b31dba122430c846892a3048c9e48ea08a7f040c009448793c224ca100cf3f0c7a2af20a4c0db1e45040e0818149022f172403341038402121c08181170b82171c014872908fa11dc4428471029219c42fe85c7068a0dbc6ce853f243208ac0d98019134211246ab88ed9ade356a29fc42312a206cc29f47938b42187c6028516890f080408181170b82171c014872908fa11dc4428471029219c4441812106de53442e083450536169c2fe840b1f460f746ce8f2d0efa121c15997071b92236c4b1879291b7159475d4487890e3b9c2b288ed16c108060a48103022e00a423b84ed08fa0dbc2e385c10e5217f44c98e53111d045e0338148820708040a4806700521ca423b865f06da0da433888db056a019c15985c7068a0a6c01485fd04f6045c4a88423020638f42248cff11ce331c64b84c119a5239e66688e692a30acc15a8b510a7d15962b28c371896134c61645658aca309c2648c328acb131c2668c3a822f02d434a85a7096213b42448619111e1d6c2b284231a5e30842d08517022e397a46dc14900ce236c15888ef84ea45fa46dc2010292019c014872908ee197c1b68369068a19c415b85fd016a12cc0d9853f08460e2c3ad453f8536311467f44b3816a1a542d384b1091218643ad84231a5e30844798d2a8403052403385c100521ca423b865f081611c41b6836904960d14338829b020e048444183dd040201240d482b5056640549e48f2d025212cc7ed8ef48403019c20585c111060f742e38345005217f410082b120150806090810704960a6c13d8fa304023cb44a88129090e12ce60a853f186e4c4454d4487890e033446d41299a9604a42598c351dc9080605a84ed0476223a0a4c02911de3b3476081490052371423e84771dfe0ac490c82009dff0934afb4ecd88ee3b0423e81490052371414082b1056a08060d982009d8311f4090847708e205240148dc5054e230420d91ff1c26215a0a4c0291b8a052275dcc21186d37162e385c109eb22140cb414988ee05246e293e90abe13d20a4c4f709da23040a482a708e247fca4541499182165c9f4855f09ee06a415b85bd08fa11c40d282810bce03cc2c084ed0932048c00a81490a0a3aec96f94fe9c8739747c5826b1ea1379e38e88de921b243476682691ce123be1538d031bbd1df6094877d186a23ba182cfe120a20c148354dbb9f123f841859050955f0bcc5574c4181d655ec093967e980b153cac5857c896f30147c044b3896e12cc62584bd188107e60fc8ec099d33f4c1429078825304a46a54ccd896a13346664c35898e12ec2698ce8825330d4721933b21ba04a48804d2b943a18b45064d038b861b4c6f34c21987618b4610493f8b7e24fa144c259051133c69b0824c897312e46784b418b7a3dda287c17d0a1d2c460148dba8c33165430c479780521e5a49dc211127515ee107857a8833083420c4a4b802a340a4dfc1f71621266e37c899a876f02741db494f8e4a26fa49fc20d127d0ce610883388ee71acc3b9486b809221aa45bc07b116d2246014889090870d6469542ab8e46292a0e0c03b0555024e04981c1168117764a7825a8bb7176c2ee8774896f12dc61b4639908618e2242c485181d3bce1269151224d14ee29d8eae9d930b44762c74103a647f2055c0ab1e5d246e48d89329d8322240d847938f263eea646c47f191a45e271dc2ff1c760bf275ccf6f20d6063c7844c8d991a11fa750c0f308d13a4607b8e909d3744dc83f4e91a2a2186c17d4e89800e4f926f9d47d17c5256e581891185c227423edc4c316011df64888d4a84ab095405a42a1940605361708c068027004c35c8013054252ec0a6865582ce0a020a6c2a1029a0482150c01305421ae230fc5a10a2e09ac72f42a18542004c5db84790886187c32a855f04ea37ca32ac4430846106c5d780ff019e1bf230fc479049a24642af85d11226165c4aa42a180260a8435c433b95022ed45dd8bb1175a40fc3ed42d385fe0bf407f91f28543004c5db801305a6157c8ae80192936244c22186550c3e157c8ae80192936110c2e9823706760a8497583008cab2a841b982ff2725187e13a82cc82e708dc0b9433b846e0cec0eb82a0865f001c54942d380262edc211824d225a09ea0a6c0130886174c30f93df12b60124aa4814d22c64b34169847908e606740d18049015e01d4487832f0a1914fe29f8e9b186d0cbe02480af00ea068c32a815d10d50b4e0098bb70c3e256c02480130886174c0a693df259a53fc89381a3009251bc05780750352557c47283730efa0b4a163c1f527be108c12682ff06020cbc19892cd02f61c1c0d782c70e0536c61b38758975f108c126836705fd256e00986b90c3e004c4ad93df08462eda4add46f27be110c4ad461f8026174c221861f175e3a249ae81f51b6244e4aaf81b102f206341674e898232046c3298bb89b63187c4a78bae977353fc8a8813b0e0d2ebe009861f0d723fec76e870703ea4dfc22183010ba606cc3698db1116611cc1b38b9d0abe1744489829f0a6e19ba5cec4230a1b001c286461f8026)) (q (ReplayFast.packedGroup 6 0x368406b85e303d2207a094c55f016a36541258345096647fc8a880071106041c34a85a709e617042af830d09124674094430d8abe47540c684811eba0c34066873a8b83159437044f398362fec5448843176912ce00384b309e6003c72b833a89e712cc0d944c18d12094639c85d4822717a400681130e4a171401484c109e609ec12886db0016504a279c00d02261c942098101068a09d449f84f302ce1254211842704763632279c9c106e5130600681130e4a104c2e285bf020200a43668993098209ec8ae8019124a3b22260c7250d9a4f4c1a2827503aa3634426842708fe059c2118495800e13ca19cc47f04762132089c5ff001a040408981672976346a198cb3509a6302a089c5fd02023ccc006840b1b2a50fc9ab81131a360d9c23996170cde001c05a816102d20d9c1a28331067211244ac919b1342074ca37899f0b810ce65fc8bf1176a2fec45e8bf4866313b424a88cb2cca2ebc2794113820236549ab85fd1e6650fc00685a7068a157c13a91db0baa15ec8ae801906620d9c239811305fe47e47e8833908921aaa198c23506e60cc445a44a991ce334c2608cc6865b02c4024894284a71e94254400d801a1a3c006847d04a6003401485fd065a16fc2e288851dd60dba196c40b0826003423881010d12365494d85fd0e5219c4b0b832d02423e8c30c8f2d000e32243be89fe8c3304840d4848929fe001c6be80cd2d710cb61b780072d720cb464445dd8886192a2e0c423000e2dfa279c69717750d7608085d2801b040400686b8858f1a5c5fa400d801a102ca1a85fd0bfe104c08088e528de02c490c802906f211cc0b4816709e616fc2e282c70d924d6c76f835c858f17142df89a1068a0dc44a786670a721c0c1638449203113ce2d385dd0b820d1427945dd82f62504ad644f3934218dc21188db0c3e3862006c00d04a7040435c400d801a17f4129837086bb25f4762898484a717142df8029129e199c1218572801b04042e984f30826102c2fe85dd2c2e00340d9816706f100361a281010b4e094c949800d01265b1454b8d9b1e8a001c0558e331e063bdc5ab42538b4e359c129400d81260d740068007140e28249d78a028663269c198919c801b001c00645dd9fa20de22e0c55d0c8913ce08085d3020248b400a855f0bfe17542cc8fdf22fd13161ce839f21b112ee0ec8218897313ec27f8501197510e644183dc867b13442678a4083f327644ea84cd13b9040601481010aba10e42e485c30d921b3c25d864b12ba17cc03781f909720a0419e41f9805212e4080855d0872170c36486cf09760cf43f3864b0daa25742f985c9056a087c014827f083608e426281f9024113160d98f6f1e7e24e219ec029020210e42ae85c30d921b3c25d833d08f21724325920912b912ee44c88850d050cf621c84b90202170c2e4855d005212ec76f88dd0c96184c19e89b7058a04fc27982b7098a14fe024812289e710e408085c90b8600a42ae84bb1dbe12e432586110daa17cc56888dd056a39ba25dc10108721b54014855d0d921b3c2e484b910ca192c29c861112ba17cc568892d09e625f4aa5802f005641ac25d89ec89e7192c3098865002a00841158123098b5674afb44b9822e10e2251c47d0c9110e621c8e070201121e17089c288731704080855d0c9251a4307898287233ac412b901c812712e4049400d89e60032081d1b11a89040608181010b92004a149c38f0526248a1aed1a704c609c406d8eec84a713dc26281491299003e6b78cf91a72347a006c253097200340078b2284a7094c6cd82651e8908fe26684d916190806a758c2c829305247574101840211cc11f853f08f217042e38103005217fc2fe8101068a059c1b88667132636741ae921904563f4419c801913421124476806086bb05840b48167068a169c21c8423067202a4159970711b60d740d7844903a6128a1aed48f01ba186448f86528203080429f823f08f200a41c8891904b613dc1ae824d23ee04045b043918a7e00fc20585fd0bfe08fc1008479020653448fb83911eca0fae08c81ce87230a6c15b85bd072213dc7cc848727ae29ea1c8c1650052177424391f12bfe06c211fc53f081617f42ff820108f2040c239823f068a0d9c0b3816907d60e4415a9459124a10e21c8c3450c760ac413a8391084e35cc37f8e3a8723246c1c886ff0d5a35ca48dc4f70b4e1aac0808ad3167e33e4691933f14451aae27b8d131ade28bc4b5463b868a09ec15b8a6b087313dc211810112d90fae0b4816706ce17042d3922307ba0ce415a827b07d606bc0e9817b02fa19943ad84490846236a1f5c0a90566171c014948f09da23c411d8ff510fa10e4414433982ce3f440d9423f840211cc29f840b0bfa17fc23c85c10b8e040c014827f05020ac411f833904b6485c27b83eb087e38f4224845d14ea41aa1f5c4f70b4e0e3c433810111b50ce6014827f047e0a0415a82b12b7605947d1833909ee0494281917b01ea3fac11d84a908ba399c1f5433982323fd211fc9b5047e0ce2100c20102060de429f82010c76040c1588275082629b231dc53f0402040c01485ff0bfa104c23f827b06e608fc199863a840314fc08189630d56486446e841304011aae29f810312c623742e085c7005217fc2fe8413081647dc23f8f49016a1aac48d8951049a15944d58b609237) (q (ReplayFast.packedGroup 6 0x14c00080df0893039429f43ed8782014a1e3c71f11890f060008120873f1c8caac8ef10a4102fe0038001160a2bcc5328d191601014e05f83c12aa202fc029839f04f60f040008373082e174c221872305a60b143448254878302fcae280bf08460e7c0298001082e174c1b984b31bbe11c435486a70a190e7e029841700cd0cee000841726ee000420b85ac82532f6c5ef84bd17cd014e20a839f0d221a2419d80e101be02fc13d812901460274106840d0ac608e411d80311112205c029822d2d1e20a42764129873e0da41e080bf0002001c09443c1867602fc1a2839f0d22029c14d86710002342436f800f19fd0e7e05f839e8677105405f827b2242001c1cf8369039221840008129868a1a440b5833b02520b1a1cfc0011a350e2e6c585f911950cd626786aa817f09d476980bf055e09d43c343319c1e0d0a171c46712b108d621383c1016907ee1f98eb283bf0e7c02b8732817f072443080be830b1c0c2778465032905ae28a8d08817f09d41a28001082a103405f816b0d22122c68486df001e43340ef8ad31d5e21bc80d416b84ea000420b816b088636cc2af857b14d905ae0e4800104ea230c45a8ce1046a29b41c585bd255e551cae340bf881a10541a28001082e019c15e85bd017e1a4468486df10e2003c1008ad3163902fe20b8067057a087ca7682752a4e105400088c306e621e411a40b7a3ea15f2057c27523b9000623e800080ef01dca5a4001800207ec0578e59114a02da057c1fb015e0004453816a816f037c43540af82ce0b8c06f8001015e058437e8177005230f4a93824106e102be057800129620a0434e804d023202dc05f8139187902de0008119023602dc45080bf817e1b8205bc001014e1df2057c415081a11cc0c2816102ce0d9c0008417016e0cc431080af2e2a037c4ca80dd0e0e05f48dd850d000e2474356433180020d9c0fd82e30146037c4ca88890e0e05f4a938e610a1a09d421142e3ae2a00020c2c1670002029cb8a407989ee434203bc3311835014e01485631aed000603b8001005207ec72c809f014a014a02fcd0507d90006206841700ee019c17182b90b7a0584160899501be02940148167000211cc23e847903f603441b880790946150402f94a108ba19bc6dd853a80f3103420b807700ce0ae42de847d053601e436f891d1f324e5c47a407988fa0dc4206841700ee019c15c85bd05820294014816108f213bc03c84970309017e2de84ef00f2017c162833511a50b8e03b800105c6582c9e242e39cb2037c00085e3081a14bc8d881fb08e600042f1853112b2105c03b806702ce0d1423e847905c61b7c2248a5085c707ec03b82af014a058423c84ef09ee1d14acc8ff4830b0614120805e83bf3c6c85690af214a5024753400180ee07ec05b80012b76396404f805381be28b41e3400180ee02dc0fd840d049611e414d814b082e03440b3816100ce030cb0586c325c6242c42981851df608b4277845d071a3fc402980010136077a000c6a10fb61dfc3bd924d0e8e1e6400082e30bf23b3a1c6c275055e0b2a0efcfc31ce1014e0298fec81673d1479d81de81031b546814079893a13ba03bc47d1cb2037c040838d009607ec059807700f2243c35d438d871a02048fb800716ae11e45a987eb2ade2d0a1c6c0811cb2477420b80811cb2037c0b0816703f611e4239840d0b1626540038ed326d2249ca3b8345058e18dc6a381590b420b3c1c686f70a361254277849711a6187a24ac4950a82129c8fd845d04ca493224ac5650892110c49540819cb20204140804b016601e46eb40819cb20584040804b03f6268a040c47902c207ec13d836702ce0d1420b8473081a030c4858dd70b7a0b14040800711ce125421186491336234c057891c91cf2f845d888a91785236e94494df17811e7ea758be0871b0e343cf48d38da21b2c3cf438d871a279a465c8d320c2401c1858fb8917b41a4838844b20c514ee85990cd0a763f82432c2df17c5210e60d83a399f20cc45f04389921a2b12181c52d0745088e35382228103020471483890605159636f84230aca2b4c80c430f861e435240fcefd1fb11ab65ee8be12e3a2f9211fc81f047e1ab240fcc3312e230b23f3c34706b631ca1cdc39b18311f6ea228d9921dd1e4e5a182df1779126e24d8c3e817f082c05f477d805202fa370c27b041a02fa357c9c928a102bea1d8443015d19be4878e290cdd1ab658984cf18951aae60187db17c119be0408f04894f4e948f782990d5e129a322ce8b1da918ee42994ec8c6f2d2456e863516a512be42980e280bf12bc02f8eda8c3342c4826830f1f01178e025822a8bbb12841ed45c18db23db46bb407580ea489a2d0c929162d145e1f783e51f490fb675f8eb707da3932279c6d5002513062ae85dc891324ac568430d846e4d52057cdb30cde26a2006c0af0aba0034080868f0bb902be057830d001a040423b84890d524d3a259c6cd091305641c9430d801a004a094cb6f0891044e5ea8c08815f0d74006c00d022602bc2e285bf0d1200a42fe812904f608ec4af42eba8de14fa094c5fd0b8a09d417540af8202365408986890d1e11c40068729081611dc1b683690ce2169c2fe84c10abe585c05a812928de14fc49291f91c5a02bc0198695000e13cc21185a10a2e397c5d989f717762f0454085650f26) (ReplayFast.packedGroup 6 0x16240b984e30a162e24833450b82e60a6c0d9908d292a45549e4804d0aa9138e0b981991e42074425881b309c6483ca4a839089c71adc0c5848122aa138c28593c883b7106c0ed83dc8d1301341604555871233a21f0c06d257e310c97941d183a2029cb8a81d1033207dc36f819f11fe075c49a41d1817206641718db908fe0f8439286df2ab200a435695db0396075c3c781450aaa1a244ab81d110091ab61f0872501720664aac86df05c636e423f841b08ce1ab435d80cf01b91aee7fd895705791ab60cc80cf09f10f8690d81992ab21b648d486df01720f245c483e08d13220c9114173833205cc55087232dfa05cc5508199120219043218873018e00a44348723235a4e1434485450d3b08ec13f46898d4a4af20b9c0b90d1205cc46e468980521c8c33186930c861a2436588010486198c7ad914300491a2639186630d261904321802910d202d2337c8cd1aa60d94499462d88d21556014878f1db914de391880b1bc5146e48082d48a2f184c5dc94dc89f339cc36f44ebaab25a721e4c98b2d3e106a171c6f92df5066690d81008173104c05c40d98aaa036205cc40901721474275846b09f2455417183c909d61c9c0cc86dd0d4602e428e81af02f6074c2c392612aea11e469e84770a2e0cfcb4981948a2f11dca908aa11a9d13e60cc872709d63eb436e43038dbe1b74181856110010b8e2758727033211dc014851708f21474b2f80b91ba60b8c0d981af0b0e20ac0bb80a909f2224a28bc5370a5e4c3436b42e3833202e428e84eb035e161c6e7427d9f36145c7cb83e91f2508f61b9823d06f1066620984150a3611dc2608012817302e413e8597227e14742758199286a06c20ccc0b904fa165c89f851d0e4e13ac20781990a72110c0d88fbd2ca250020ccc0b9080600a413e8597227e147439384eb0332172c0d8940122aa1a9c4b991fe833302e4202840f04fa00b405c827d0b2e44fc28e84eb00ca0b8c8aa81990361176e171806487c3482c167807f07c109f6393827d0bb646b490745db81721c9c2759155116e455405c851d0e4e13ac0d8926102f2389a29dc813076109f627586de8333500436f40b98172146c05c853b014206740248477033200a48b1851d0e4e13aca3886df0dba498490783030a0e1aa440094ff0ac2358c13e88f11c1509f613e8771072114ee23b80b900521c9c275853b0dbe1b7418188010ac20b0229dc0b90a37105408041d1809a0afa0ccc4eb03321a3c08b86de8333059c28e872709d606640d88049022e51c436f85070246504c07282b906f20b0c13d41998e4e13ac0ce811728e21b7c28381988173105405c81d10bb6059c28e84eb05d606c205cc5db0a761a3c18180b90982002c6c640b98bb6059c441862d0a761a3c986829922c60cb428d967308d610240b3832d068a041c28e84eb03623b840b68a8717be27ec5ec8bdd09fa07a405c87f08a77176c275853a8c5b0cb49ac461f81e626522edc51b082a104c2d6c2810d711596382955f1352161a29dc00d0dbd146e3a684eb29761b7a285c815006651b2248c68f26b510be9ee8c432cd50f268de8c3f035902ee07480370ad21cc43f985db0eea522421783c901760ffa247c4d5099e2fd21e5c4d9099e302a1d1c5310a5a3e9ca404391a0ce41a48358ceb20c50dae08082c08663057476e419587960cc20bac20d1bed02fe05f851b160102fe1b580bf14ca00044e881f109222c1c0ba881b10922074401848f16062bcc58380bf14ca00044e881f1032a2c141a88659284a2bea0cac0bf14ca00041c88af3160e1c4c28581592772169c1d1866115fa2bdc266862d032a2bd21d1c0bf14ca0db43948b0702b202d40cb86950c420e8c35f436b817e299400081590a762c141b58663263e0e4229dc0bf14ca00044e881f109222c1c0ba88250f865c6c578449189222b7405f8a6500025b5a248c48f16064b5c40e87ab0e4a05644648491160a18042df85c50a7615947a4866715fa2bcc99993a305ca08bc76445658e4a02d422f88010476588a29dc35b15e1123e05f8a65000224420cacafb11aa042420e964f15fd02fe0ca8b03017e2442230c22f2b8d107e331931e87470e8c57d41958b5a2c1429d85650b5a2c1428d8b01091e2c1c0f68729068a065432886e90dde1a4c3108afb0746332c2d3841713a2146c580848f160e1c4c2058af7016213dc57c8c9b26890656205812f0a362c042478b070e2607b4289881d1006118420e85ad160a2064394841713a213ec0ac8af901722bec20f8aff0e7a05b40ca961724c516b628d875f1601159628d86971601123e05f89d105ba2b744ad851b1602123c58284919d0a254a247c51b16022bec96b881d10aa0564464848f15fa15942df85c5109a3d2411d84908acb1c946cb4563825a0d24b2e40bf8a36105c581815905be2b742b195c7045e08dc05f45638ac60d6457845638a362c040f6841716061c7428982df15ba20743d581592b8e54e41178af3274614ee2388afc8a37104c58182e1082a2742248c45f2c4500b62cb84908037006c01681228a1b33f453b835916bd12f673d88dc896707cc0f58ab8894f000420b9671179912761a783591825125601c940487db105c0064391800e5b5c56e419383c6022c0c940c1818222b212cc39104e2096473c405387da07dc97183ed03ee)))) (q (q (ReplayFast.packedGroup 6 0x1d1428d877d0f1d0ede0618745033207dc28d8599041e4dd4aaf95c3076e0b423c7d47b03ee083cae183b72abe571a3bec7450332110c061947b2b86028c06e88e3295647f23a2d21b0ba5146e2ae851b293514de0618b108a370004158806705020acc2cc96672b06170c206810329da146c46e82d48a371664ac196670aba083c44285370682146a39ec27b06f11cce03380808c7b001c6f945c38b92019c080863d2962092c00080d10b92172c2e1829b050209fc15a85372d0a3a548368f090a7e418a31ec10103320004286863d131a1c360908f6e8e13030c439470781d624ea37cc0071af11ad638f8715196511069fd84930a7a4cac2208e21045903b601d85f90f2a03b4241453f8a9a14fa355c3f3038114fe81e80091b0512ee023854f000e099425d44838a9a09c4b0c9488880f165c24990df2b6e009c22087090a621b4c2ff93e8866b015ca0193cc80bb4c9ca4584070dfe591a02dd3ff00b6017406e4229817e1aac19a8228888f06cc05f42eb85d63a6c84e42eb85d64254225907885d744dc2239076859325940e7c1cf28de012416481cf23ba09d462842c98592068c0ce81cf23ba00a413f88f105d631c443642eb839e0baa164c1cf01610aa688c81c11da1073e0e7807504ea088415782b520160b34a888f7f0b0e518a149c1a90dbd01d603a8acb0052073c03a92ab01421b0c4364075855e01d490582b500920a4cac981a9033a02840198e3527921e9448e42938526564c02481cf0d6e068c13f86490fda5834164860f07650a4e0e782af00ea0ad498e920b2b2606a436b82a91541073e0e7926f00ea0ad4149848303521b7c1b789010dae297a241c1cf2b250a4e0e782930a7e237424180492b2606a40ce80a126924f249c28390838300ec0e0453f8526073c331848380925374ad58d628527073c1bc86630bc614c4297926f055e0ad4014804929ba048429f93c92b563fa40d4819d03465c1c07286df24160b2412986b50725073e0b381cf009203dc15789790bc614c417f8125009202849b183eb1f41073e23e815f02ca162c9378075055e0ad40148049010e041c52e81cf09c60a4c02880e505960b3c0b6819d00620904aac87712bee1c6c6378ae2852749bc32995f701f200bc1ad88bc839f0a4c065850a80eb1c3403a8049007e0fac1f040758e0e0124386807501420ad49d68d632bde1ccc01981a3033a06a41578aa122fe073c07c80e50c92384c37c86d726564e5c6549093213a120c84b4733856a031203ac2af00ea4aaa386c167056a4eb40148049018a0dcc1bc82751fd11c1e15782b50052012407b870d2bde20240ae81630e0e162c4bc803126c64ffa386c0f700921ccc38683e08e6703dc8f4870d839e00fa383c04902ba058c15783671d223d2a37ccd4f080a1e92377c6f90dfe1c1404c46e1a0c6413418490b08daf41c483586bd20dd1ab614782c50e0a40cc10f88808d133ed41a180a529d90d464998351183918e641589ad035518de0f791d08b775a1c92c45b98002014c1bc45b780a60a022c9c00106f116162c2932115bd161608591ea8aab14dc2e6452585be2962285ca1b2405138e31e84e184de09b475844958e46342a217c00100550fb636a821b1b2a50fc2c99433022b15741d9859502290f86000816502be3d2a1e4d175062a18e43e643bd88ae22fa1ddc057261107662a781d92ad10e962a7826b00ae12521c4c41702010c7e1f68066838317e42a48007038214942db41ff8e4a1ae20daced3000e06d41a28dd70b3220ac16192e328ce07fc31b41d196a65594a7541b58002001c5a38dd70506166441582c301c653b4a3381ff017e2d4c3db869705ca2d6cb3c8b6682e7389c0138708812f09d41bc4033833200a40b981d10066025c78982ad09d21b2c3688b892b6e0afc2b08099816a0ecc98681b4812f026401981d102e6066414d80b9014e028418f92611a9e076c1fc83890ac2178c04b907b1d2e41cc2b4948922c2507a04bc24b1e420fbc84c8e9f210617e404b4389874a0fbc84c8e9f07123f4ca7a9082874b41ec74b90731ada3f3a18fc0b903a2029c0cc84e90d960f243cd91ab07664c3204cc173033241ba04bc56900ae513c418873129120ef41fc845b0836225423f403383a205cc0cc829b006641f484f8f21012e02643c08ea3242a0f443e48fd70e6a15842f1824b210e015ca2782e1207902663e892151d45025e0cc8173006641f478b80411e42541c0cc803302e6062c78b829b012e036c751403382e6418c0e8817303323c8401980992d3e0e948fb817303a2066479080992d3e188414d80b90d6e0a1418f43a58c4202e435b82130ac2178c125831f8bf230bc65583a5008a0c7c777911c813305cc836403382e60664790829b0d6e062c0198f1500820f84847842f20562e246c987c70fa21f343e587310ea2205441e8099012e16ec00485250b0a525484c86b7031612048d684e10e1a4d141dd90848067066415e817303323c8414d86b7031615542dd883f0f9e485401983e11c9100ce2aa85b903a205cc0d98033241e142ca4a84e3088a422a019c29b0d6e45549e4803310f515562c48173033207442aa85b90366142c22286ad292a455434493c88d5b458c907908a8b7305cc14d86b717123c3c356883f0bf216e2356c04102e60664790941a8aab) (q (ReplayFast.packedGroup 6 0x28ec1788a3e89c70b846178c9919560bc465841fd80560a04000863d242e4c1c48c802b044221cc271861d0c26185c9618e6105f607d40fe94590a660f0c2e18c97115231522e1c8f31cd60d1c50f4533947a23cc64c44e3800218f448c802b044221cc29e9217260e00a44da84e3185e31fc0dd8c5c89c7000431e891900560884439821f242e00a41e184e3241617cc147842f0ffa312443344e3800201ba217cdbd112500ae299842f005619c473e85330b861a5c27145c39ba614ce29985c3082e35f4209802b082e5b4c39286f705ba2904b8b89d519b21e942f096d48b87105c6be8413005619c464e8b810e4a2e1c37b96c519b22ddc2f08b7c8a67105c6be850d8202498a271cdc317010aae5938c810aa232d2015c02b170a0aac16e8a3e855700ac5c2841705be32c2015c2ab0056105c271850d08ee14cc6e185c305be0d84659927d1931170e16f8b248a67000420b82df1575143620b800724362192271c477005600040618007169224d428696c4805700ac6be838782020312155c2ab070e105c39286010b9235f21c3c2ab0b8600ac0038675250e0a0c00080c30e464bb449a850d09c62e0c53b8ae516ee1c7c0f0816f07321eec3d8838707021a542828b6d05ce2d7a271d2ed018624d427182df164a31fc0b782df250e0a0c61783930d2a1a9c1c38ca70f6a1dac2998c988be31904321820f06dd0aae2f482ab0b8732c416f8b84855705642e185f10bda1c0415548398316048441a93970c923e3a41ac18b106a2acc7748a98906b042c0868c269067105c08093ac901300641798d628fb71aa44f3479584fe1a3c43044ad895a024a3c6c473087d1e0e11d8974874709d41d1822a89eb012416480010186048c09081a301c912de7c08035806a39721dbc55307ca1e344274289906a20c410dc7f922be0a2201ac21b1ea200d47c6855300c63e2c35585f903823b641f289651f0a0edc3c18f5f04ea0a121dbc0351f1a3e2c3558ed903820f947c2807b2d5a00d4031821b1ea23e347c586ab1db207041f28f850f363dbc4b285f9050a0b3c11b8919128a2aa2142c5e30a5e1f6a10dc0071f16084c72180351f1a0f44a0c8f8280c7034472e8f811f1600ec01a8f8d0f2a3e0a01acf810f3200d47b78e1d1ea2001c9ef8ed91cba09b406d853f1f1500d610d810101a2105c72e82851db2089c01a855f1f06015c27a80630e9220e47c08799096e3e2c1f88f6f27d215341db88091f1d13d613680671edd0a1610d810101a2397415a8f811ea2098c003855b0f3220cc42f8f6e843700a410d8f810f323e2c73b8f83050a0fb47c483e31f0a50d4205802c850b3dbc7c782850cee36849ef8f50850b4f7c126421b896e165c72e8f8b04e23b6406d800700523e043cc83f11ede3e2410d8f8f050a19dc7a8855f0ba213d420b8a06850b3e041429445096e112c2038f8690bf0d641b0836500723e0c42f8f8a90f3042c435486f81860a344a34395851a0b3c16582390e0200c4699839485f30a3417c450b8b9213aa1c7c28d071e074c285403180520a3447c8395056e05fc10f803104723142435c3591edd2186029827e907f279c16292c890574b7c93148298bd2482240bca63022229ca19ac6d51c0d01ae035833486d7089c1b540b795420004513405580aa00ec2a6856b016d177641e85dc90271b2c36881d49017157441683b2901319dc13994828fe7178c15e43bb99de0eea3f8c417000229f23edd20b236115b61388b9484af012c157938e8467015c2b6825704651ede5df921c8f4b0b74515479f8e7200320b9c4932b6e05ca3ccc00d0f1f105c03387398182375a2a2c54510021ce436e4629805e18a452f407f80fe03241ee477d81ee4cb409194ff168203245dc4745815a1d2c05847338ac2536a30fd0bf07ca42b228cc5190da213da1f0c04903520f8408f80f50c3e51621f0c1a900920f8219dc33b0002105c9bc4023803e008a31ac705133517762a99704898b1534a2741dd80020772114c7270451020e04185dc87430e8426240c1882e03022e7c6ff1ea9006e00d8fe8852f0a5c4d0455983ee222a011c0231495085e2ac82168b2700a46bb420f841e2fba29bc55d1dbd146e2329430891729c400089de876f1b547c442298d4e563a113c4170582030415b41d1801a18020dac5c9091906561138372828f0004029836e818310540ca851b0002083c2c980c10b96051cae3853707f6557c39984ef08fe10ccae4414781820acc2c982b1076e172c28d80010b32083c162840d0b86019cb0e8de311ba0b5436686d303aa22444e5847e8183001c0ca80bf02b2164c000848b076e030400f8153031a1aa44bf8b5b23ee0742060c59309160edc6d980c10392030c0ac82d1000e065405f851b000209240a391f711622d4c5a48b670c69051e6d98159000e06541a28927290e1c0c8fe91ef24f608a43cf80b3171a06d45aa40c1818605641688593032a146c07080c11b66051a2c9c5d300ce0acc971828d0b9e065428d80010b4e164c8b6823723ee37ac090824c8b270a342e781950a3600042d38cf1050237ac4809398876f146c2db4147a7be16dc06182c50492570c354898701c2000423f8593028d06560008745033202e43be83b70d9a110c0ca8703130e2dca0cac0c303ee083c38282c5032a050c4df92e28efb) (ReplayFast.packedGroup 6 0xc3411b92e70d021e5c8bf96a903a6075c06380930b8e104caf784ac812712c433389b122fa094c049872b0469003e209823f070e26e40fe92e7001d07f620982ab070e17d4003820125ce07f2100c387047e1c6c1e38b2315723da42d78200878f0aac11f85e90bea001c1e3875f13862ab42a8914f157d0f1e533836529d50aae080882a847f143496f806f005608fc141917f04ea185a11fc38700de19d428687250e560d142fa800703fa0aac1e3823f04010f1e15d861d10a216a463e42f995aa30b2178c0290cbe031439485e90d26141c34e887c857700c4594419b84ea088410f82f881ab00c435b80d5072200ac0cd82bb09460dca15dc28d046e54fc8ef827a833700c41c886b7264a066a0ddc62b05e20b8451f419ba72e3af40888f8e81ab0e44033828d00564a9c16681d3046e09d41cb82bb28b224941c9837308f21cb2018c02b0376066c06a92ed0d5223e401885e9015a0e4410f80672b8103560cd81bb01aa28ac17092e718fd066e0cd819101aa00ac1ca8697082a31f20ddc19b032203540158c83196a0794146957d0f7e1eac0dd8e350f0e0f1c11b8c6083770a34015802922fe489c11782370476074c63095cb05ca0e5c35886f72601066e06a802b0052066c0dd8c83051a0f1c71a85e90e52031432f917f016a171c3c143c7851a0d1c0f2841700024aa43c38cb30d6a2afc380822f2afe042c3df87ab06460b941cb816d0392021c63741bb8056581c0dd8395000231fc55683858e3e08921c0c6430c821c221bdc2e118fd06ee015960707220db41bd8c2483371ab40158c5318c2581c1ca8607143d03560dd80d503361ab4b038607143e0c640008aa48633066c35696070c0e287c24e8318833706441c2814b03360dcc18c92e707210c6634b841518b5066e08581e1032205bc015824b046e4b9c1e3904505ca0ffc38d957d18de1bd43df87bb01b61e8c3d8831d06320e04317819a87ff064465882e1147e1a5c20a8cac878f042c1ff8cb1078e328a1ffc1e10bee55f465087c105c2208451b9529082a327a1c2c1e5032205bc0158029070a2a942d882372afa1eec3d892e7184a1e1cae38283051e1c141c082e50d110e160008675143e4b9c3034191868a01bcb4240d58a6607941a380d508220b9c0b7800703220e1451f86591ed655f49db916903861f043dd822f0dd61a7c3f787b126aa0e04519873b07fd104620b80010e850e160b7819105ce001c37187c10f7610443f787b103860e049a1838505061cec37486eb24160c94117917f05c20ffc64846e385ce05bc06a81912666209cabe8cad0b6211bc651419185ce1ea43d387b30f760e14371839881ab0b9c0b7802b04960784085812d069e104437287a903221ecc06a86ed07091b9619386e52af114ce173816f0056092c299806f12a60e44068874303c2042c096834903220c9c374934a83230b9c0b787ad0f521dac3d087b303222e3c18c95d507011d0e173816f157607941a3957f0f7e1eec3d587b107020e1414186e90f0e08bc1924533864200ac1b6837b0a661e942f487428f4b00ac1b685332c0a1d0e0a38c248a6700ac01486430c8221a4384960518490dee085802b06da121a0ddc16f06f600ac2998cb50d5a31841a382e703760db455f810b025a12dc208933d2af21ad420b8dab01aa29020ddcc6106f601bc0dd8abf267a21e2356c02b06d2198c968837d072114ce0f2816f0ce21c6c1ad83990f7e1eec3d587b10a66318441c867580560d9c03745338ce20dec19082e7276e1d0c1c0822f0a660a0c000917f1c69187658a8b271632214459444b3882a18721cac0c300520e521bed31d046e1ab4ae341cf872201bc0e78675243612cc0fb80c3005600a40038be3150e2f847698bc30e3a08bc11c834f25c615641be8bdc8ceb10541c841cf805608dc0e7461d800e05645438bc317c22f945a595c68c2f040415c460785c231721c8c391097d17ce17289a6890f048425b43918c7a121c0378c2506b228f438f863d001601d4abc88790f76564c3d8839100560a0c1468a2b02de0e041738a1f0b8708dc13f4487801601d40378c2506b221e4ac98f3e8723040415e4075964a0b844ea400b80de00ac90d8033001638d403a81cf046e12fc24385c31d7a18cc1c845c380de486c0058c25021e3af21c8ce5b1f1e381c7be8f7b03823dc20e7c27f005501d6015827f00560a04015806f0016486c0e782370442087c03a8883085e4f2407985c3058621cc73988bb270a0e44243caa9093a121a2e1c00b00de00cc90d835d0579073e019921b058a0a0411081cf2b3e0af2005c02b00de00cc005921b2d0a19249cb90a120fe3a940e081012145002e01480c50cbe0a040cb800b2c1914ce4de8a9880df00ac03782808557314c58a8c5b21ca31820feca3f055632b2037c02b00de17a4014800704fe08bc11b823b082611f40fe966f17862f945f0853317ce208c4268bdd27461ebc96b4533800e00044fd806f03de104c5f082a9aa7a2f6a0fec02b00de11f4205841304fe08e42f480010052453c10f8101085e57bc0138137129202b432493971bb65a9cade809321e60aa488d406f800207f403744e3804e181a178d457185d07f60fe80010c7a482c147802900564d5411c886d019e0594734828083fb11e400081fd1c6a11f42718a0f146a))) (q (ReplayFast.packedGroup 6 0x8dc340815322fe06440e6828d106626cc13d821f12ca21d4446400b801e002c04f84170a1a00c41a2809f001e1bdc3958cd90d2e32b417c8c5a813f0474018802b001e073c90d8d87013e30940f58373097e0c3411b81912d5a08043df876103fa38d40dd8f5911ae17e475e86490266055c12e902083fb02e420d411d823a00c400781cf2436361c04f8c2503d60d1425f82010f7e215433f86311d790476018800f039e486c6c3809f184a07ac1a281fd023a010c01c8567040107f6007921b02663af20e3c4b12755064600b84e2826700c4007921b1b0e027c61281eb097e150c7778200823b15ac015800f039e092c00383b50eee457c118832106e5027e015800f0062073c90d83450496001c33a84bf013e1efc3d187ab10aa064471a81bb038e181c170811d19623dacb3d95cb0636196409980430cf6153c7e341c7806200ac00781cf243612fc0c88e350376027c3df88550f561e8c33a83450496001c51f8a3d143e196408e867b064e0c94b3d831b0aea15dc0998043108106460078031243612fc04f87bf0f5619d405c8765032228fc50f8a2b276e20a420d822f2669064600781cf00ce1d94018921b097e027c3dd87b10f7e1eac33a83450c0e0b8408e8cb118fe572c9a1822f194e4d543cb84e922c6161cb0e409f801e073c90d8345223a027c05c819103de28ea04fc02b001e073c33a803124360d1435a839903de28fc71a8a3d0786287c03388511456024e146819b057100c6007921b013e024c1a2803100ea003c61284bf03d64d9c71a80b9032355fc88e8caa813f024c1a2803100ea105cb03911d032207ac8e8809f195d06464e18637157d024e007802b05e2073a018c03102fe01d4007921b184900c601887bf0f46003c049817f24363af425f810f0c66047418e417f882e0e1a08ec2e505ce0e3c0fe40938062024c04f8caf0e42451a04fc413001e486c71a40938f761ec400780b90eca066439191ad012631f461693431949024e3df8761012630ac2b18c9481271eec3d887c11042416463c9343184d01d6015836d00dd00c63568031143e0e1c3034031a436003e0188075001e1ab458a8c610126027c7314093801e1ab424e8092813f024c03a800f0d5a2c540f0803118c21efc3e087a30ed6027c629828d093a304c0858c550c661da418e85f318b1027e3b5803100ea003c3568c61162a024c0b785d918a9003e0498075001e105c01886b5013e04740c881e102de05fc6308c5f26de315c34d971309fe195c3e087bb038e4f0c3d8928e82ff024c0078417006201d404f811d0322078435a802b02fe1ec43dd8399068a0df2100c3652af905fe007802b046e1e1c141811d082e00c403a8093013e064496c817e83231ad40158b2516522c545938b1f03d60c341b2957d09fe195c58d93890f75047603a800f0056047458c886f1629047604f8093001e00ac08e82370f0e0a346408c7b0bee307a08ec075001e00ac1ca8c52813f024c03a800f0056064408e8395013e00ac58c8c8118a6398c11b90450f7e0b943d18c1f021659ea08ec1910126027c03a800f082e00c435a802b023a07ac1cc8b150f7608dc82287b124ee1e1a08ec1910126027c03a811d001d0646018817f857630ca08ec16f0056398c3e087bb0ed61ec42ec92d905061e1c11b8c54813f00ac1a285b51241024e03a800f082e00c435a80010056299c55d8aa5157e0c3411b86ad15621e1c2d885010bbe0a0c1468aad0d364b643d887b30f7620bc7318657068a16d455a4075801e105c01886b5000201d45338abf03ca2a641a3957908221efc3e08aad0f461dac1468a99106a2acc3198769063a17cc55b4075825a003c20b80310d6a00ac0f5834f07321efc3dd87ab0f6201d404f828301263a3460f92d91865027e015800f082e00c494385ed013e035615e82b70442173204fc34f001e105c01886b503d60e643df87ab0f0e00ac11c80750052029404f885301aa0d3c20b86b503d60e643df87ab0f0e08bc9d180c3000200a404980e1023a019425b85d7021630a206ac34f001e105c01886b503d60e643df87ab005601d400080f5096e20d4049407580520a3495487870e0208bc11c832305ca0e5c0bf8853039100c603a802b001e0e5435b809300620c840008a99093a079420b8c2f0e3e0e643df8761025a3b8c61340938642000420b8a67164a2c6458481eb093a04b4abf82e70f7e1eec3d587b106460c9c11786e907061e1a03ac02b001e0e54000841700ea08dc35687872b8e0fec0c8828301821c140498a67164a2c9c58c81eb2afe1f043dd88210f6254a49508b231642388c11484e52dbe319a049c00f00ea1ab40c886b70002105c0188c2f12662a640f2957f0f822084a948415185901d6015800f072a00046298b15154a0c64609400f8126003c03a86b7006212fa049c00f012608043038075097e1ad41c8802b01aa0db41128c2481ab003c03a8391068a38d473187bd1092080417080930c0e12fc0dd8cb108b2214465380d518fd080600784bf012638d41c8834500ea00ac50f8e630f7a21241008c2506da06ec51f845910a228e451580d58d660352100c00f00ea28f40498a1f070a12fa0fec37b1455024e0078075005619d461284bf0216571411b8797005208843339009096d003e01580290bd20aac0fe84b1001e) (q (ReplayFast.packedGroup 6 0x1b1419091e51c36165c2e88e2f0abe36047068d0d0ad24ff413587310c110b2e69d91e5007633ca145cded056e019c18d828b0aae13fc165800d1a52350469a896719e50a8e111843a851737b4033831b056e155c28084fd09f60c7c2cb83210ba6174435b855f06320a2c0608415081a32f45f6849305450a2e22184ff001a0c8c204828b092638dc7088d1112ce371a191c41b1fd611ac28e89588643140427d84170552102c2098c8f011a291218fcded0636155c3628dd88637019c6f6850109fe13ec7008df11a0e152c4b38dbf001a014c20a840d25362e2c1358d7a863313f427d867907e21144aee430d82b2001c28084ff09f617442ea85ff00520c34353897317d2103c5fe430d8a0213f427d8beb081e300a137c557036e467c3e485270fc9019e6e8826f1bda019c0208de505b23752137c2b7063e34a46988ded1a8209bc33b8d351b824ff217cc9730932262a033cded056e019c6e842f1844e0402033c45105e234fc0058451089638ac16380f907ce387c033826d8bfa17fc14b40679c22019c6e38d1104da036c1dd825c85e3112c1788d3b080e34dc17c8d2507aa1f843ea8d3527fa350217cc0c102010bc62258ddd080e002c16dc3e71bb10b660db82bba3024ff2134c26919f609cc6c4426984d2099c68a42b7856e040415b82b50576140427d85b7082a103465f82df17150ade15b82cb8a0213ec20a840d000e2fb2163c45108ae359215dc00705510ace06082b3056f00349ef80070b5a0aa628084fb082e104c205810117d90a2e27e84fb1806295416d8ce484ef154ca3f425d8a0213fc145425387ca0f3210cc00704c60862120c007008e140427f826300ae08649f883b8847f17e425d4235881a0402118c0070f2508a689f805083cb53ac60541939da240041d29100828300a4329828f0ffa0192017c063005d03f63b3819281ab0504429406381fa000406a8415018624d420b822900c607945998c3911363262031c00102422cc461b810b00c508a65638a9b14d2226c55941ed958e595c59841e585be035607e80d503ca10545c941e596fa030c000893515ce29e40f58417172a1c7c2678511104a1f0c1cc835916c103f606a8417000e2fdc16f8b4c81ab000406a81ed000e3b4c0ac8a89045e08ec11b8bc701fa10545fa8d1917f21a140ba40fd800e2fec0ac92871da608dc5e3800103ca08bc54480c3082a2fd468c8bf9045203f4a3385a9017d08a65fd8001151218843c28bb50d2a306ca6c42258ab2519a0f6c0d503d904be0978aa7068e2a6a0f6c001082e105402982250b8607b2112c2c70d2e0b6466741ed800e07965e3834f1511035690d80d4825f0d64a7c40d5825e03542db838128c60a020ddc8710015035609780c3044221cc32e81bb04ea105c23b80d51b72160427b88c11ade4a1c15790cf21563abc86686ab1e450356097847701860884439853d0376087c000812104720a6c20b80290702560c307861109ee35bc49780d504ae46ac8558063206e433c85e8045076d0356061822110e614f410f841729da07246248c4701a906ee3ca812f800219bc20a81bb045e08dc34b812f158d06ee01480012b8e064438281e506e606ecae241e581860b2c06080010cde09dc157906f20c63c240e7c3f3001506ee110821f00a64d6c7da412f98ca14ac66840e380021fb402480e2817707b409786570e2e3c0423192cb103a206402b88550fd204bc32b81ed08c6109438b93832092237c96586050aee00dc05d953082e3522402b8f6282af264c492409f8476027a0aac1e5017d04ce8fb8007169a47dc0038a71168a04b40f580290c4205645a1810f02aa1d843b187bf10b24d9c0b88b5916ae1c8c41186430c821a141d986b90fb600c207ec28101fa538a094c4d103ce465c8da92e8823b18c47c7409fac262c4203ac2dd05be282420b8c0e80df0904440403190d24a1a015c599018204042ea400b8016001c0378bc3023a2a1c0968075013e2f8c018834502b200ac31e81eb2afe030cae387bf045e08ec3d5852b00a6589c0ba8be4823b027c00580010c7901d6005800700ea2f9404f806f17860564543863d08c214aa03ac00700162f9c04f806f178600c41a28159005601d431e8a871762571c0f591d1045e1efc02987ab0c421a1c346878506461a5417394d917a64674094409f882e00c404f81158e4a0034931409f8016001c20b841317c227ec0f7803117ce027c5f2800d0189027e005800700620d1403782a9178501be0058159005608dc16881d700de0d0c17280311da618f40038675150e07ac5d8836917ca0d1403e8be723a218ac3df87a30636084cae2407d859a1c9422f807d24c501be00580310056001c1b48be50e3619d454381eb176219b45ee950d17b500c60058159005600c420f802b013e104c98980310052002c0ac809f005603144a9943f022a1944003806f150e105c4fd81e917ce2f0c0968be10e26144c40e87ab069e0ca208ac115032d027e003800b00de2a1c5e1812d006205640e7839117c602fcae381e1045e1c7c1a7957f0f7e1eac9d18bdd08da2f8448b8bda8063002c0378159005600c41c895c7046e12ca018c00b000e00ac01885c3178500c6005800717ca01bc543802b082622ac5f0400f802e009c217400b813e17a48a7809f0bd2105c007802b0016) (ReplayFast.packedGroup 6 0x387a00bc0990812005a035c64707b9005e04c806b002e0be428084ff04ce04842378c8a84cf008c04c80b908f22b0c21c409980d6005c17c850109f60264647413d8046188428081bd0dce13ec23984711582559c660409980d6005c17c82cb0632008c27e84fb0806101404c813d241e4e1c636413d8596041c01186210de206f40e286e709f6316c9c39179093e12841d98051068a32b489e8ab881331014201806b002e0be40118099241e127c2508107004618840de86e709f60ecc0288cad2ace2ae204cc06b002e0be41658107004618840de86e709f602642348661195a559c2398ab8813301ac00b82f909f6041c16580230c4206f4373813d1572559c2388cac802f008c2cb80ef0aba01ac04c861123fe483c24f84a1005225cc201882d167a244c7f5959f002e01440cc8c408133008c0358099081608d401640ef8aba1b3c2ff85cc8133165c2ae8ad1134a1732035c515254a01ac202840304ce041c0338051063e0264077431f8046188427e81bd0dce13ec6528ab918b61264ab383b3195903be011880d0632374418f806680d7008c406831900ce3744020839d0a0213fc27d85bd0a2a260464783f30132385c7188db71b4e38fc68b80ef00d50c962cb83212b05099e011880d064a4e1c033850109fa13fc65c84b909ce099a192c023101a4e1c18c8dd100ce13fc27d840b0812103464f826d063f0fcc70b8e311b6e06de0db831b8fea1f54041431980ce008c27e84ff09f608443c586132a020c64406877d002e4e7418d8403081210349c38c9f19b6293c0458b3709d20ecc324431b89360f742de92f08633019c04c800b05f3374403383f307e238e215bc51726590aa60c784dd102a1f341d5428b81162952143d39d076509b636a835c84cf140427f841508122cac645808b1485057620484e707b503ae2ae82a92d210266011855d0b2e0c8470385d1046a04041ec83dd0002143c0754083a7fa097468a40679a62019c68e80231a6a33cc01d825d0fba1d24041814b02ce50bc694824b04ce49bc69040839a82008c00580831a860fbc69f8d3519e609743ec87370a2a154c0338d1d02ba34ec04c847f270e1e2c69381b78c1603bc2184099804613fc338868f119e34a2041c00b0046020c4d28e068107020c011855d00ce347436a86c90d9e34fc01483e3088a34dc69d85972d3250b490780f912e617bc250826d12263fac1ee8051022e00cc0754083804615740338d1d0a0213ec04c942d0c22119414386d50d921b3c0db8d3f016a00a41f1875d1a6e3fac65b80830a3a176a143c0671a3a008ca16847127d906de0118d3509fa13ec35b86d51a7e136c67983251021026600580230aba06dc69b8597050e0a2c36486cf15a200a420180988517008c2ae89a527d10a1e011855d0a0213fc27d83350a2a1b542fe85ff131e13b465b82f9198506de011855d0a0213fc27d83bf07c634fc19a85150daa52342fe85ff131e13b465b8cc30b2a0be20b1c3e30015019e6a080671a7e34d4698845302a1019e6988067089a34ec6a0815d8a2a008c3088d3527fa1f5c3f193d11a86094c69b9153092650c401384ed08ca1b44713406780ce33ca0a8c2bb2829019e69a8d3104ba1cc43e394151a8100de056815d02c6162a011cdd100460a1c1938dec80470c7c011803b006e0a1c6f040379bda019c18c8de88047008c14382b700ce37b427e84fb1a62380c6fe86bd006e37d403d81510eee204426f818b075202b40588d5500960a6c14541518e620c7c12e8df0806f0fa46494023850e0c6c143803702a20adc69880071aaa037c07080e500ce380c6f68dfd0d7a000427f80290c7e067449a8c3d0dbe23c40118c0082a337b40a881b7064f11446f041b7807637b418c8e1104ba46040db43198aae0c62163c3ef001505460338d6b00ce0adc6a180071bda38e4228804901be038400084fd09fe0544718957b033a24d42ed8bf308662fc20a8d63f1bd900de1438ded020e0c7c01b8151058e0dec1be8383064d054618f832902a237b418a8001082e019c7018e010bf22a7a194c31f082e0a1c0338ded0652380c6fe8dbf08aa014c70085f90ad90ca66f6832906f60df41c1c3ef1c210df60338e1686f709748c083bc865300dc6f68107058e155c03383b10f8e1cc412e8e17064f37b42ab83b10f9a2054b198e10863f0a1c18dc0671a0e0b64005431987de14ecb1942d99a220fbc68b4287850e3742145c8471af50a1e18c83e1063237b418f91e5050e37b418f91e50a2a0b6414584411ac10a2e22b83bd06360a2c3e343258e62097216ccded063e14542ab80670646115c16c428b8e620a2a191ccf71ad6357412e83e500050b660338ded09f60b6464b861f1c7d0a1e28a80671bda35647068e1708ae0c6c1438e08863f00ec0228cf6863713f427d8493198d0a1e12987df050d0c6615b8d2c859713fc27d8c9e856f019c15b8e031be23804a048d06856f0b2c15b8ded0aae1b1402080670632389470b82d908ae11446b58e3901f2124c28a843d265613b4277846709f10c662ab86c500820fcc13b87c70f9a1cc440a93fd1c120c64b1a8e10863313f427d84930a2a3292165c04100ce385471f8d1504ee460412e42b79bda01048f280671c6209dc3e387311c1a0a2e9fe8e2e80cf37b415b80670636155c14582cb0082))))) (q (q (q (ReplayFast.packedGroup 6 0x142c05c8151819e106a0a3c09d020104f62758133813a0032077c2a71bbd0276a3d80a70e7203bc36f802901de00040fb965f28f6037c04e80a3014e105c09987ff00ca05dc444856524c20ff47da8d63048e05d411e4133a8f6028c05380ef000207dcb2f80df013a04cc39186430c8204f444492610a8a1b7441f8244827b51ec06f81f701de038c0d7413380024c341b98aa100164f6c6a740efa8f6037c04e80a3000202e406e80290bae11fc05c947b0352028c014809d01be03742eb87ff09d2029c077813d0d9600043218641026621a43c24133a9c60a044808132827b00040a382e31b7211fa077c41701821b3436a93df1c8a110c1698b9c81d7030c16440c99a46403204cc4cd0015020e0ac86b903fe0742004c345000e020c0f0810d0012280c7df84cb249206fc91c400980120564b8c80090132105c04188fb0113001c0448b528133105c0ac97190461020e0038067099601761a294ea80130d140ac800700ba0024041806701321ae42d480750e4a074204cc007082e0004048c2df1521020e003834500ba00240418a03082e022616f8c068107001c7df812d13f2105c16f8bcc80bb0174086814b0316121a02ec00700ba019e5018001151d0176003805d099600041b68a072ade27da02ec4cb068a001c4dd841715221c7445c88250f8655e2004c48b16a6411c5a2400580520014004864100471b244054009871200142ae87290d0a0942002c41707122394394800d0d260a9c33193df050225f401f40039baa001402e8df9000636042ad82411a19000e002805d0006386c0048e311a1a097439888312a3238ba004c009004615842cb82b50619000e105800500ba37e40048023000638c415a800b07da0f8c71540038a0213fc2a983e504a6000c3e983b90f8e557202ec05d1a0e09743ee873f0fae1f8c0338e030e6220c4a8c8e0080cf008c30880090566367c11983d51b2237d410694010b2e58c424f80ef03a90176033805d00461844004864b0d1e372c0418d150fba00ec3a48089285e4f8c0a58d6900924f22044c0090496178c134406780ba008c308854d0ad24ff439888310c96019c338868f0afa09a46ba83751a01019e00480230c96178c338824b0af9017601185470ac2017404187310f8e1d4c42e8cfa80bb0174011855d001238fc30f83ef088238da02ec0230aba37a41f283ef1bb24ff439888310f8e1f743c087490ad2008c2b0855d00121bc40de81c50dce11046c280471b1e0b648c1837504d64e44a174017805204041f640059ba20014222844d083a06dc00480170076097402b87dd0e621d243c0883100ce02246a68d65042201740258d4904d60f44a5e84c480bb145412e87310f8e48542a680090a0213ec04893870132032402e813d18c50326011862109fa06f437384fb18da11cc2388acd2ace339a04cc51504ba1cc42b48831004613dc36a941f1ad501761eb81a700ba179c03d85d681231454004802309fa13fc27d84b919b6102c206833519ba35ac19185ab00f6337c8aa80ac81130024011850109fa13fc02483e11b6a08443c580f72a020adc9c393a5019232e2033c0091ad20f8471b4017801233dc1f08d10800b00143e387310105001627e84ff063610b421580050a460eba004c0090a2a02440338dd1008213f427d809907e2022415480171ab102260338dd107e2005c0448d6900ce37441f8804109fa13ec1544099802e35940488dd11c6e054470840919ba2008c0488453089a38ac3088e111c6e022417c93fd0aba1f743a48d1111c251946e34091802e37440338d6507e235646b480899ba21534033804105760eb2004c4fd09f600240448b390a0232f4033840d05163292044c6f1037a071437384ff09f6022464f83cf08e611c455c8cad272230b2044c067013202446e883f30112099c6f480eb0045099e03382db1ba10266004850109f62cb404c840d13b102660338dd109f6002459183f30112005c01180d104ce026413684931ad6385c9d981511c7d099e00484fb0a02102c59640898012019c04484170816140427d8b2d191e022c522408984ce0a6c28084fb04ee323c27d8267053609dc0338009081a022213bc023059600b417c426784ce00042068009002e3744033850109f62cb46478ac12c720fc40868d6484cf0c64004806709f609dc08082f904ce2c8a18cc067039e374213bcf9517c1099e00b80671ad6063c71c4009802e06cc13380230632099c00b8dd100ce008c27e84ff09f61034205800919b632941f980991ad6100c27686cb0da2331c05a846527650026133840b081a002404c800a801313a4133840b0962062c00b80671ba2010428084ff09f6124c18f855307e609dc8e587c705361cc4a84800907723564b178e0c863f005c6e880230c421bcc37686e709f635ac70b93b302a2333c66985fb108a1afa133c0171ba2019c28084fd09f632f41338c8f07e60c7c24984e9196e0c849d98d6a8643019c1928022863f140427d8c8f09fa32f40be801700ce0be44cc83210835099e27d85011ba2019c0118c8f07ce0fcc1658e2506420cd200bcdd100ce005c16d826686331b54206840b06b9099e133850109f6323c00b898a8597374403383e707e2387a133c0170a0213fc2048413082a02642358c8a81333744033802307ce0fcc1f88e2504da) (ReplayFast.packedGroup 6 0x132400386010b4e332c31996b882ff001c0bf8b590df21ae40cb800716ae277c0f78c85104a1f0cb8d96b882ff001c0bf8231034105fe0bf836300ea55c437c423188261ae2108c007168a0b744fc41978826068203ac00700e905fe16e8336818b104c23f4005868a065c062883325a2001455040c5865e001604e80c5000a14f4298817f0ba90016062841702020014062809d287d00160628345042200140cb8b6b050108561a38a8284230d140cb80c5071252ec140420d8a2a52320cbc8dd0e52498c20b8101068a2374394809d1202198c6f7893d032d04265468109151502d636586d10169008e44385bf0b8a14e40118de2840b030494341fd90265a1a0fcc60f04090786026960d013a04920eec4ab024e5a1c44741d184c20c4410a40e3800204840fb80e2838b39fc7ab831520010356a76814501a906f60f7947283670f9486141b1800a0312028c4170b92014405841ad923a002a0d4c2f30129069e3cb8dae806f012401b9592833f027405841998b7a0ae4aa4417b8072575a027c0a9009d05e60fc833d2b42296a0bbc4ed086a52320abc5bd244d05460038237120d051e6a7800a827b0a345db4133800212443218561022f44b439e409f805221a204ec13d00a304cc028855d013a4d7423e935a813b051c02886d5013e045c04e95c302a20ba40ab4151828e04cc08b809d02be0cb20a3c13303ea014436a809f022e027489c81b123e205e40c681568267014436486cf013e04cc1b783791bde218a099c0510aba1b2408b80290dde04cc320880b135104ce028809f022e157409980b908fe4d6c8fb800722f24d7478e413d813e045c04e81592d3a1ae2099c09f022e4c2c028409f822e014404f86d502661d349ef81b282670544028809f0daa045c04e813303ae0cb4174413382a204f40998051013e1b5408b9227028e068c224415180a2027c36a913902a23b2c028809f0d921b3c08b815901690546028809f0daa450c0d9855d022e0274014859926ea07d40a886130f1615ec29b86670ade00341a04151813e166408b935d11060a620a3c55d05d2244c167413380a2027c36a81330caa4842099c133013d04f6028809f0aba570c9ae86130af608ec13d400380061d5204fc13d013e05dc723409f82a2051c08b805100521c8c3218641260605ec352809f100105ee0288147076505de0a8811700a2538c7c8415189d2215c04e814701725a7420d4147822e056209ec117027a051c2c3815102ee07741674177823604643294151827a161c028811703ea06bc174817b24220db49868639059d051e09e81171f2204f432a81b2827b045c02886d1027a051c1408151033e046c08c813d03ea0cc4329806482a304f4028811703ea3fec92f88b30d1e4c3431c8ec6828f1d34459941302b2141a09ec051013a045ca378f3d03ea02e409e836706da4c34a9d935d0c725a7c14e413d822e0144a718280822f0274080813d022e00cc0a381ad02a1051e014813d058202a408b80330e961ff406e81a9123104f608b803300a200a40a3813d24de096a09ec117006656ec04e8029027a096c08c82c9188e0af209ec27f022f014408b9413027a0144368809d017220a4283411782ee045c04e80b92d3e19ca0bbc13d022e0b040d380a905721d2c02886cb0da20274014881300b60a4416182c510c606f440280b5046e18d209ec11700a205dc0cc81ad032a045c0bb8051033206b415c86430b3a04f20d6c2c10572161cb4e809d017207d41f582e9035e05f4a4a89548333158413a940f0bc606ca0bbc11702a103ae89c80eb05d105462c3969d02ed04f629a85f0827324ec6b1405180a204e40cc405182a204f402886de827b06640fa8151005205ec96682950f8a06bc892886c80a3071402881512abd031e0fa9217035901460cc813d00a200a43a082cf0472075c0638948838b06640fa81510b32570c9ba419982a2557c0a88199038a57bc8c441c582a204f401981990e4a1f140288953005202e419c8740833304f40a8809d0dbe1db46dc801282a313a404e80b9105205448a783f682a313a404e80b902a21c941fb4151813a014405c882909d204f401481510d9a0fdc4a985c50b7e25cc140813d017252ec9ef88b308fd054604e80b909d21b64af783f6827b04f40a8809d0332071400986de838b13a442b4199813a07f20bbc09d017219ca0a8c09d001a014439181511d0e164caac8051005208ec2e041518e465214391809d0172365c9a740a1ab8a013400d405182a204cc00380a1033201440a8809d005205dc35c815903fe002c2e285bf019e032c7f582d5007e1b344bd417780a2075c0508177013a0cb2028c09d014201440abd2270d7101460a880a102ee0274014859900a21aa49ae80f70d7205640ff85c502ad01460a88599014205dc4d6818d00a2220a0dec2c3083106de2b88249138a26420d0ca0305ba2d4a0ccc9fd08fa271a0bbc0070142054494d809d2d72020c12641518142027427586b8814304e4019836f033205dc36f95590a16027401480b9036e028405481a1034e1ffc0a88064836f027435d417783320b8c36f8293034a0b0415e804d0fda0b0c00d4139813a05dc080811b0232194caac84f90272193a0bbc50b013a02e40a386df2ab205dc7fd82bd171225520bbc09d0fee051c36f81a10dfa)) (q (ReplayFast.packedGroup 6 0x24028800706e608dc34081d700ce02846058bbb14062a3c31593670f7e1e8c08a82e52cf6042408580be822b0d0c32881bc8213001c0508bbb151e01441b9806718164d9c3de88490f7e215400480bb0d02056411b82cd068a04240e39138814300240c08345022a028442d87c323a102860038345022a16a405f815900a20dcc11b82cd00ce0d1400480bb0d0207340e980a1021206aa050c051046e001c145867d0ca2028208ac067000e1d7c54a410992ca09ea05dc0090176019c14940bb801201d41a2911d03e61f044108c852be9028e00393951521019e004806726aa045420d4075800e0a82033c009001a001c004809d017e0d140ac969d00ea052cafa808f029a019a047c4cb29d501d6004805102b25a745db8275046e08ec04e8373011e0e7c03a408f8d0e05d2004c4150146001c047809d017e034400440a382b20144b8c80a30002001c04793e5013a4a1c10282810016095c4c440a382b24a1c02895c7047600a40478205014602ec071c2a70a4102ee32186ef02e9028e029859d1131023e02880a3082a023c0ac95c7047208bc06182050052018c05d8001000e2a54005833b151e132411284f7219d02ee0008007152a002c19d8a8f0992105c54881f30a22206c424876f150a20743d588031516042409a865b030e1acc19540a38186038c031808f025a01440ac9719040a028c20a8007108602fc086841709ee3ecc8e587211f62245c2fc84a6814701440ac841503ee030cae382390052519c61e822d014622241129287081a16f4b4784ed041a59344eb408f82b20144b8c8007011e00041bf8a82811f05640289719000e2eb4003815900a25c64ae380c3250e08ec0478bcf017604ac071806a825705640289719000e0004aa18a828177001c0288417179a0004541815904ea014c5d686210d1a1a1c3c280e304aa05d434a8da317a217e4360408f800e0564028971900022a0c1b28417179a1c5cae38239018600a420a80bb1792089405f812b011d02ee003815900a25c6420a8bcb00022a0c0f58365082e2f34481890501a2092c38b88df017648ac227842482570004541810d178d023e003815900a25c645e5800702b20144b8c8417179a240c068824b274e070c0df812b081a2f14a9485df250a20643f492950802002c43b83c5011e077a149c00709090a2e46d8790831f041c258818f088d09de34586d127d9078625b959d06220c1c7e240f981f218440f0426f82ce048404e946284db0494091809d094509a633b826e84cf12dc8368311060e22747f1408d8116023405f401381021b5413388b10025099e01486d30d9a1b542e292210b7e05644c9408181821b3436a85151c8a020413385810409099e000803108fe2b3c74440818a2a00040148267010211fa133c0c10d9a14547228001006211c45678aa0830b009448040318a2a06142e580290102099c000803301821b54277847f0242018c73584330061099e08081858daa09a436982672c4a0274009846b09de0f040318e6b080e125c0ac818484cf0274136847d000e099a136c2690daa004c000851508fd09a62e2802904d220b46c687030ae200fa134c6d50d9a48840ac8539013a16fc36a86cd244200a4369884d0826142420596170f1213bc0e9964d135a489a133d5050e1909760909505152601aa129c0010c2d094649c82e11339091e66a835b1871091602384a480870114021951c8487410424342418582014211ec2fb0c360bfa11ac977046741745d284d3172508c66ff8378842353cc09fc13f0c7507fe04e85d2837313cc1ae41b7977623445e0415782ae4a620b1d409214501ae7b88f7b037201ac7be8e5b036e3b5c0b1800b01b609c41f38f750b2e599c0ff968b00ae3dca0ffc16300d63df42038e6a837306dc76b8e5b0bea036c13881b91ee506de0db8f4f00d63df472d8f7b04d6156c1408007032e03448c98f72836f01ac9ef8f7c80d73c7c72d8f7b00d61f2439a95191ee506861f8800a832f0404028416382c63b5c7bc800b07e23dc20b1cf791ee2065c7b88f79036e06842058162836f08d40b1d43502c63dd20d0cf711ef2174c04e800b01620f8c20694351ee9065e1638f7c82ff067c2e940ed800e09c429f409183225ab2035c553075a0ebc0488f8f1ee20fcc1f283ef1dae3dd47bc807b273a1e6c1d985151ee6396c7bd85a70bf203b4241969d07f201aa048c6211ee239ac33583f307ca3b5c2208f74811318cc7c7407d82de2d3c0054075a64a108a028c00700a2105c03e8075011202445aa83610d2d0246028806300fa07ac16f8051082e01d40448001000e3c04048800b1036021c263876722ce02fc04e8c8881230b7c028841700ea022403e8ed31bae0b0c0039467017e23ec5a140838b56002a03ec0510002105c003809114e10026004806280eb1054028c07503fe1ae401481590c0216fc2e28051129e090c333807c80a301d435c81ff02b21804041815900ea1ae42df840b2c3a104c0bf800716ea1714005805103fe027401f82d50d9a1c0c0ea81b70ee613ba0bfc07503fe1ae401481590c02003401140758df21ae400381970e4207cc28988250f8601d40038b5902fe11f453893672d7101d60bf8075000e1c840f9851305ba20743d58259034208bc108834d274611c450041a182b21ae439485050d2a) (q (ReplayFast.packedGroup 6 0x1e8c18e82e5018603fc1bc950d22f22e6a061c47701822e545b2806514fa400c5d040c197520274032824314f901965ca8479174201945cf806f13e203045d4869908fa22bc07f40c181860302032c06f13e2030c5758479174201fc0fa809d175205f40d58b95099200a416b8b55244602a43fe806529d6032c1a28948818703445cd80c301fe195c5ca806f13e2078c5b2863106b651ca061cb6501de2e540688b9b08f62e840c5813b175231340618b9f028b1074b27413b81de2e5423d8ba1099601bc4f881e324e6001c40d8b550ece474c0b6930681df2e5423d8ba109962de45b28111003d03462378b951742132c5b284752ade03fa061d1970ff61c3a060c09d15d501be0378b948103020436f406f8fe201bc5d0847701fe030405c8ba916ca16cc5c140c18fe201bc5d0847701fe1c6c5758b83030a16bc5b2406f8fe201bc1ac8b6480df1fc45b288fb2ae22bac04e8ba8803f490c8da9272802b005400f806e814317e4003805c80ab4c7414781a6805b1e3c000841701a203bc20a833500aa174c741802d013a1a1423f845b0cda119474494a108ba077c10c405581de105c3c78335082a1034060800101a2381c367809d0d9200a4061889703aa09fc0a28489044611fc22e867100aa028471d4055827642ac808909900aa3a7a0a2c6690d05030e07784171c0e00a420a80010c1a190430880c308fe576c21b81cb028903be040841701de567c10240ef810203bc3c7800101a2157c1408415030e116c238921b23ee13dc0ce88dd0431061e20a878f000208142c0847e81031e3c040955f040903be3c78417030e174c04080ee830f1e3c0008187000e097210cd0991d3e420c7499078837f161440b4145828a12ba08fc3a3002a35c202ec05100ba047c0df836704862a420dfc05100ba047c1b38a91177a0864606809d181e2f8c2d98bf6823f014402e8159001228140f7931f0dfe19449948bbd043230341ad889f181e06f431081be80bb047c02e9521180d047e08f8a9100ba11e4603411f80ba301c5e6834f029608a405f8bf7021a01ac006957b023e03d423b846b2ad62ffc6358c0f1afe59243a7422980ba301c5e68bbd144a0174603809d181e11e454893670f7e07ac38a834a8433543c02ec22908fa08640288bf72a2e08a402e815915220d3c20f8bcc8453303410c835b17790866a7582192aae02fa10cc09d2ab6303a0dfc6d900621b6a0ceccf91aa206fa0c2c185013a06720dac07f03ea06ba0cec19d046606d4269841314bd06d61198413005d06760ce8184834711dc07f419da43601420c2c18515de2b9c26c8b98830b1fac0c284d51726061426184d5172210544f482d705c22d340da8b94830b1fac57484770fd62ba423c8a6301fe2b7c2c2812106be0de4035415f868a001408dc07f04b5033e0c288dc818b01fc08d80cf03620312067c07f019e057c164837900fe391a0afc11b00fe050620a847e819f1a3c06780a700a60142067c47700fe068c20d8049019e1fb208dc049202a01fc238969506e50466187905280ff046403f82530431046603f82190232046c0fa8141033a0daa03fc1190236252c005815f023608ac29794d100020b2408c802910e201fc114421982be014203bc649051601dc8684193832644620afc15f043108961a8834706b631da10cc0290d861852108d2892dc9083641885788417105c46c40a38012028a0c7c087031d03b606d80ec8403005417a405584be01520e8c00703a100e601c821882f7011c0bd41ff804e20220fbc1eb0401077e125805083934a1c6fd41c784160c0a0d4c46b0b9d05be0148aae82a7115c1e4413b868a12f207fc13b14ba03fc20a8ba2827703fc2098ba281ff04ec57680ff1756054c5bd816f174e1a6c0f381a882df04ec576815316f605bc07f8bab0e26105c0ff89f282a703fc09d81df082e07dc4f940ff82a62974106821116ae04ec0008225071e4c1c0e3837901fe07249368f6e844b000446e421182a61892106cb8502762bb45cb84cb16f6054c5d381e70a22206c3b3820d14c2180a106cb9716f604ec5768001248e29fa0a9c13b15da2e5c265815303ce49cc40d87671266553c5bd85e925d907fe5a78b8482a7001c5ab413b80a204ec0a941a9970a13347e54153a436297209dc09d175623f45c285e911a200140fa89330ee2054c09d861503fe2dec1c781a924bd07fe8e68b9683ef014406882ab14b9077eafe8415174e2eac5d182e113e6000453f8d5f1c0a23420e3ca7f135e2bb20e1c90902561c1a0dfcf671add06367028adb06b62a8a01ac311006903362e9800d013a049404e8051037e08dc058844322a2002c5db94bb000e02fc01380f523fa0634763920b1fd60484afa84d5019a1b54260836d060906fe0ac800d112603dc7644187882e07fa0c0ce05153e0d6c56b41758fce0e6a095c04d0255053619982c300c904d62de81ba801b0134006812b80920b04006804d00920bc2006c159000e0134083812b068a00240b39325013a06541c98695001a028c4dd8a8115122a549dc81ef0c66169c687400d82b201441b4814d026a0034149414d82b22edc006c00d277104d638a80072702295a095c04d022b0a0402841098242027456140a184220092033c79f000e019c60480bb068a0564b4e8c1111a2002a033c0bb068a) (ReplayFast.packedGroup 6 0x1c74a82610ce2004c75380471c9e15a475440ab839e3aca053c30b096d0246048824b002600043cc8eb31d4e17e40ef80a51d020abc0e78e4a814b3acc14182bd032e0b242b084b71cee3ad422b9423050a3aaa048c01304ca39b2042c7250103000c931407386ae0d6c07f4057823600ca022c54f0a923f92016c0032759008e26b9166802f428c05090a08027004c836879921a601cc0228f248027002c00990ad07e6008c7924013a1a6000c8568013096e00041ae86b7005a005c0dc90d50ce20c54425402d8002000c1ae806f005a021486640138102004c8698001059201cc7924013800202041648f2500ae3ac41a280290006157c856827f01b60244866800b07ce42fc2cb93e90aaa004c513409180020b24042cf25034242b2040d10d00af032c02b80450481015e06590d31d6200041648f2509c242b485a83f300ae036c6764073839e42b2022c023215900b6016819e80470004005807307de433430f807b1efe12dc02285530b4e001c043802321aa110404890c720da11341d787d10f0207440428fe3013a02040d886488047008c10e8fe281230004005807307de433430f807b1efe12dc022939d0f36154c2208785218e11341d787d10f020214046c09d0c9102160568eb1009600e47f140818002433403d8f7f096e021c01190d50882431c22680e90ac2012c056809d031655244b28045273a1e6c0ae8ec3075e106c3e383f9032e020439890b504ea2f5a040c3b304cd01ce8698071800600040404031800205fa011cf250016008c9ef90d2804700044b282c9096e012c310861f07de01ecaa490cd015a4e749b18023062a046483680310121008e000807b015a062c25b84570aae00a4011840501ba1ffc4078ec320a603a49f590c68047062c25b8045237a12042498023218d00fe00182bc806309d408f402b8006174a011c44d01d21d5c7614003881601bc20b85f50f32169c2fe85ff0196092c14096970416001c00584130062069c0528085016602fc011802b0baa0f2c2c181550006280c504803f0d8e11f4145403f9f3a37bc2cd40038742001c055808d1676153479b8e511e72081c03980570ad2131406b803b106220dc3fc87310eea1cbc038874723c64f3417684290262000c9f180f08047001c3cc82810416069c04280bf082617fc2fe803f082e00a401189c1127e123c003815127ca24c4239851f0a120a8a018c00b000e01bc3cc828104165a5c01f8417005212c414f80170ae2029c01189c1013a00c46c681512c2e24c427780bf1d320554284808d049e49244b0816d01fa206a053c79900de5a5c14f86ff050236542ea859709ee06a4a4784ed275200648ae40a58b2e0824a5b94970baa049c0138296810b031c002408180de05fa02ac21f044208dc02a40538002037405840098f6e12da000c00924360004029802d0376014c004802d057a0204042840d07b902060298009005a06ec2d182bc80a7002c029802d01024f6c48e40818012029c000c415000213da029c009005a43d429e852f0012037c43985e28003014c040868f00a60204099800900020dcc1bc80292e3208dc09f8dac8103002400080330102029446e8001082e0484082802f00d60b7c0df40a580a6190c320809f0002002401980530c82190c040802d082a065c0f489010d2e061a040c00900a60e0404094b10002014c20a82810ac20354052864b0c22576a06ac0010281029606a80088103014c040860d18620a02040c68500a7014c1a2802d000202040718aa0810300b404e8415092a00b417180290002014c1a28009082a237409f833f2bb645f421f95910102228a029c40d00a502066e6917903fe078c10f816e80a7014c004802d0002105c04085bd0dbe556415c92ff046200cc052849302420402052c3d907b614bc38c4081813a00b404085b9082a1252040c00b005a56ba029c08100a5018e851907f07ca424a029c0090002014c019802d0242002c03582ad01be038405280631cca5564116842e810316f4004800100a600cc04081430926048473580628287002401691bd057904fe0a1813e830f0484035818703d908160d3800a83e3187c6d241e9841e571a06cc54922ca03620f1c02910a6089a0eac5f90a920a220e5c009176d031e03f80c6835f40a477c83f32059069e78982d50b2e01bc02881592d2e174420596168113043c04441a38b3e0d5c1ac8a78832f1fcc15c4187a74204340878b0c829f190404f814e82771e6416041378da21922021c0431ea50406735802e81cb04840b280e481df03bc080847d048d040609b8cd502021f04410813b08f203ba09bc47d01df03bc090899d096d040638d80ef2af22cca077c10101de2b2409b847d19a904de0318a4901de2b2423c8ccf03e2061c258871324ea20943e1971b187103be0318a49026e333c05c8cd7187203bc66a846b2b4a3312077c0ef026f002c09b8c38830f11e4667807f0016061c66484b529d60d14908418780fe07d40be81ae82774b5c6674137a2de0402082c121133a01aa080c09d19ad03be23b8cce81a300a408d40cb805a065a061c121127201aa060c137020901be016810080cb03040328a7d172a030c5b8812d16ca0d24a788ba100de27c40f4810f06aa068a061c0c1172a2d94319806514fa043c03789f103d21c549b383590f7e)))) (q (q (ReplayFast.packedGroup 6 0x6402880451162077c2c08663002a04e423e804502e604a400e401980a20a9c2c08019001a0084022817301ee0114028803580ae00d207bc2cf2c3e14b48e48cf080433364146917b1fea060c07b839680331604153805100420a3495381d32c3e0e5c296853905fe0064115847d008a24048fb8040804301140b9802110cd04b623e801c80430bec17e8021293104a6044802e82132d745b48adf02522d8a082c2e101a9030e1708104808b1ca4040404182e6019400e82e1018602740ef804101aa55c4017404180ca1c7c170846d023239540174039803a01940b9805101fe0de446e871705c200e40ef809d020a042c74685f700d604b408c81c32d2a042201cc1eb11ae17e47ac403580820a3c0378065002617e40188173058201147f280390eee1dfc8af87cf0b1a407c7f290af0ea6061486781b900b612dcb668035061607f4837948720a90106032800705620abc00985f9215e3c9c020803101b614fc35785bd216e0fe40b8421b96ba2d8c5b485e116c104e6095864f004e04e20bcc17929d5036613583d125ea036210cc111096d05ee1618872819b2aac0664043848a05ec02142178bc204ca0edc2dd03b5076623b80548137026c13e956903b21dec86e90fb0bba43fa107c5150105083620984f680ab482c0414029805201520a7c029029d0006000870a841300043a240c38002030a0afc02902bd01d60008074840f000414941ff800209420ccc001033100de0008036827b000409e41dd8052077204ac029012907ee01488e883db000441441e9800218a20c1c0290305016e000805a83c700a437741df8002297a0edc0010a4907560148fb482f300040bc41d180523b6a0e7c0011e9506fe00087b8837300047bf41a980022af20d1c02912d106860148972833f00044b74197800225aa0c7c0290ccd061e000893883030004955417f8002297200ec001003905ce00095f682df0004a37416d805221fa0aec0012381054e00095f482a300049ff414380521d720a0c00128b102b600080ac81630004058413f80022842099c001141904c60008a1c824f0004505411f8002284a08dc001142d046600089ea821300044f141058002273a080c00113ed03f60008a0281e300044dd40e9800228c2073c00113c9039600089cc81c3000452640df8002296206bc0011431035600089ee819b000452340cb8002283a063c00113a502ae0008a28814b00044ed40838002106a038c00114a501b60008a1480af00c41388012809b30d425440478142004a018cea70062392c02387990155011e0038e95008e39b402b80a50a2a013404184b701663a3c0388eb500da13da038c30900e1020e0038057014a013474a80311c96004c00093d90d6e01b475a8677062a2c2c0a9406d8062020c725404d8a2a011c73680130a9a00c4725804d096e115c2268eb51d5a158413b93d10c22032c75986af2d463aac03680c6809b14540238e6d005201348ad81251d5a009c07a80e508963ad42b086ef0f12000427b840503b502960188e4b03423aba041c00b0daa07ea038c0311c96010400986771c81015e0238e6d014a12dc0598e8f00ae0134014807102363a549e481231d5a03cc0418eb50ac204244db812e8107004c33b83091536020c1a982ee816701340574057808e39b405284b7009a00a4038811b00ae3ad422593c91d59015e0238e6d014a12dc026802900e2015c08d85610c92583407c926f28561bbc091868b1d5a222407984451d5e06940fc827e814b00a40388057008e39b4052844d08ae3ab475a86112c190296014807100ae062c74a80471cda004c2a680a51d6a1ccc74780e7060e3b0a052c031020e3b74014811b1d2a004c33b8315126604bc0d1866326d501c60038e95014a12dc0388eb508ae0c545da4071814a12dc0038e95008e39b42b0807101660c1c74786130e66192c04e847d2a0901c60238e6d0ac200c4725818f1d5e145402080130a9a01c42268eb31d5a0fcc30882772d461f443a880cb1d5601b49fb818b018d032e28d8172818f16243e387cb0fa620f41e992bf090213c2059c007176902be996807f29b902960188e4b0156000c048c0010199020e00980311c960104225826880e3000c22b84531d6a3d047574047842600c4725800b07e63acc3cc828106d60142018c013006239b40388eb31d4e08fc75440318106002c0188eab07ca3a9a018c0471d2a012c0188013000200a4aa4807b015a17e408d815f0301011e000804712ca3a02023c0911cf2011c3cc8eb303aa004a048c7991d66004c2fc8007000209d405780bd1d4e02947404047800e0242018c013000219c40d880310f323acc02380070bf202841578e810166092c0528ea681671e6475980130bf2152403282751cf215ac10d820c808f39b400980310f323acc2a481b10ce2000400382650bf202843a582b9008e3dfc25b86272ad1011e00980310f323acc0d882650bf201941b48671008e1a3c75a40479d5e004c75980a10bf2099400386210d7a1b7c10b8c4f051a3a3c18b933d096d00c633880131d2a00c475a8ea7008e39b48fb8313282e3aa2023c001059212dc0238083a7be3aca023ce9500623ad418a8ea708ae06c4338884b010603ba018c1b1008e39b40188eb300163a9c1f283ef1d563abc3cd807b050d00c615a8030808f) (q (ReplayFast.packedGroup 6 0xb4b3184790016027415a803d06f2014c07e88dd00c500f60168515001d00b600182af00a90096001802e801f003c27a8090801f000c00282b50dbe03bc007802914ea1b5c00dc2e101c1003e00182af01de0884025827503360bdc1708196800b0abc02584f508fa001407581c9071a1602002c0c90007002c00d8005001e000c02f81f1002a09c404280050036000c012800f11ee0462012c00b0036009400280030559009600d8005001e000c012802d04e621c400a808101fe19dc05f8622805b006c002810c804b001400d800300bd006e20580250b7a00fc002c005001e06c400d8378804b003c028401b88f200140b48161004a073c02580b10536003c0d8801b029602140ce84f703262cbc47b4025800a0584001840b004a1bf406e91bb035900962058025001e46c429785e30b7a019a012c00508f202140b382e909da06c400d814b068a01e4a45878d001e000c2c8800b00ae386447b81b30c31006e04284a2800b06c40428649004a003c2f48e2d00a202140438413003600f411a80050256013c27b81c5005a24649538108805b003c46e8024800b02b402380048037003c2f48e2d00a2012c00d40258bd238b401280f70062009400785e91c5a02142098da900c2060427b866a804b003c2f48e2d00a2000c0548047005a0114ae085e91c5a0092022c00f00a202144998413021647dc10d4025804a449a016c00f00a202a42f482af09ea3fd40e48085001e01d403c841302ee11fa007c02d001e02140d88045009a0a0413f820b055e012c27a80d1082611fc31685e90392016c27684350129013600780850006104c27b804d009601ec0d6404d85020116007804504160abc47740458006003c01d80850026092c2fa840b082601140ce80b1041a0a6c15c8ff1001616f404d40458006003c01d840b008a0ba403c8157000e003c20591bd010a104c02680031fe200ec009824b0bea026c0054045808a0584022800f04f6037416180678226005a022c00f04f6104c0d8804501ba0b0c0898066808b003c0d895a706e500ee062804909ea082200dc15f0159003e0168129001e01142098067010a09d410f916b03a6073400d84f70252003c001827522fe4d5409a401b817a06ac00d8372801f011404285e90826023c01d811b001e2a84add8225182e011c00584cd016e089425184f7042229d201dc0310496000c2fa800b055a102c2de81af007641f41528f0a8077000c00582ad034e102c3ce84930b7a06bc0188013049617d41ce8f210076036c7868f171e2215a4a278831106e1cc429487cf279a10841d740db8076000c7908013049617d435580db1076421a094c2810006011420982c100cd046e00389368233518c311411380060ae2086c00303e101ee03d80ac821701e466c41058bd6169207ec07b270903de02580ac81e302740448723002211dc6854089813a0222067cae10235030e16f8104809b013447540bf8d1604da051c017014500de0628036817b01fc1014093802a05fa047d329010101e600195ee80ef50d40cc4075817a0a12033c01700cd01663cc809280a700540f4404780fe07ea00bc00700a2056400b879906da011c209969d00a601640da817d00ed01663cc81592d3a0d1400380bf00b2002c05883cb0291014e00b816700a6014400b8799008e0564b4e836d0826001c03c405982f203f2029c01702c207d425880170f32014402381592d3a0db42098367068a001ca31805324be080c0be81e500b253ac089405380a2001c105805302de09ec00582c3047a108c0db4047802e014405d83672a41005e23e801700a2033c00b80070006104cb4f8078802f11e400b8075000e027405f805104fe08dc0a98937011d005e0e58479040e05743158051000e004403a804700fe07d432480c3002d011e1038007017e05540238a6e819f01fc900828104163b7203cc4a310860a2c03c40c983fe12da061ca931b6224da048c0c915a500460378003000e0174170800700de004407880cf018602fc0868003012212da008c06f00a21e6434e80030886000c02887992d2e00440488918805701bc01540cf80de000c0a940c3813a00aa000c19f06b2000204fc60f054d022623b808909ee1a143478477016a05b42f2808281131a1434584770112027c32681ed0a0d027e320814f013e15cc11d8014811311f4090855d08fa12dc0ff81b100830fd40054025849a33c400682011275006600980310bf2036c7934015808a00bc00a801908fa00743cc8051004a13d401a82bc804b01140b9810f096d006623e8019008a0054347801d02e602740ef879900a200bc04480c505810066022802500ca030c0b98045025a042c0228065002a0d1423b8471020a379c00c4025802a00942d08045005e4c9422b8e42804b1a3c47a401985c2046200ac019002a014401286850d160ecc34185ed058a068c02080cf24de0ae2067c04502e611f400e802f021e21aa020c0451c0d009623e8045003a05cc1ac804508fa0964020401988fa0114380801904b20b440eb80cf0081006600c80150dee11f431080510b7603dc0228695003a077c0178173021e4d0401240f78e021bfca158139049100960358477153900860618064803311f4022809d024200740b981ff10d500562c08045002a096416881d7004a11f44808040802b) (ReplayFast.packedGroup 6 0xe605380390bf2004a01bc2130502004c3cc80230496012c01b8007004600241098ff7008a00c402180a70d4200e43bc85f90e6a03642bf86b70ce21922025c799042604ec00680a7014200e60049054806b056c004c00900a2002401c8799006a011a004c0390f32002410995c527c201543478017022d002601180390f320024006821300ae004cb6680498bf20192004c0070426092cae2800d001100e6003800d0071002601182130012511467a4039804600e4018806b0026084c8fb8e9d021e0e9483240458426207c25b40098046108c8cd800880770034035401d831e0752006c01d001a00ac0258114803f00ac025401d807600740068280803b009c006810700560044ae0801d00fe059c01091f7004a035407384cb003d0076006802b004e021400e803b23ee1d7c06a403b8022003401d82c0804f0b7417080648037311c023400d80560032001c25904fe0054001400d801a003e9aa800e801b00340b38275002a0de2006c0110046009c27a800d002a021401280730c6200c484490a102c63c62006c045003613d4102800d02420594281812501ea003c2028996808b006c090847d046e010606282e1016d006e00880b30046009c27a800d013a01fc9e4812301e6010473983f50036004c370803101da0704022401b8dae0bac00d40418082262c0074041880a003a013c56103c603e43a684f5001a09b4037802701ea01040ee81bb1c4e0f7c345930c80830034137856103c609b407980f524de09fc3a680bf0082193425181f9034a0482020c06f016a0b14023402b8a2a0124017802b0081012623b802f00b6017432484090a2a1474017802b08ee11ac005805f009213d401d8077050201346a7405f85d2598c332837680bb102428a802f005602c400282b90522040c0d6405b88ee11e404180051c8e009202cc0c300e901360398022808b3c1c1848f4c807f219c0114039862212da016c1e10047013402c802d007e00e4017806100f601143e0876b00be022c01180c8808b00e401780610e2a01640a5803f03de07dc1cc8045126654e404340598072013423c8062809b0b8401f402d807200b401f82e100be1c5401f81ef007211e402c893301260e643de884905ae017402680790b1e032202cc4770071013601c8477007e0b8402f803f007211e416e80651266024c017864901924a242698059122900fe01c8477007e00e40178131027e134c065403f812a00e4033802f026201bc09f86492512568c2d580ca807300fc09f8039000e01341708100809b004402a804d013a016c4998091007e085c098405b807e03c4098805b012200e40f98511103621240088047051a04cc388800a809b013401c82e1018d016e04884c70015013602d803905c2013449980cb00d203c409840698122079c01c84cb0a22206c42486b70e220114099804d126601a40938475026202440f380390996144440c8807103a200c0c5811f238a23540a2806c80b700e4170818b0242061c25b4055851a011a026c09103ce00e42658511104a1f0cabe80450ce202541a2803f016e08dc0148278807f0b8401cc00700ba019c04880110e4200fc030809d00f600e403e8078807f013401f807a809b01140268067000e02442d48551068a031403c80a9263900fe026803f00c6024403f81f5013253ac1a287590189013601f847d00c500fe048806705ba019434b814b068a170c04340398152011a017c515007200bc01c806f009a00e401a80f10e4e071c9308055009a00e415f83a708f200fa02ac0f10e4e1e640e387270f321b74351930524c2013401c80f10172011c160874b02820c040c48371118e14740a6404d807203c439380b9009a0a043cc8059008e0b043a5827b02820b0c0c486fd032901360788011038d011e02382bc807300e439386dd091a02e420480b12be206ea01cc0b901621e64078820508f20cba017c06f091900b623b809d003602ec23c808f007204ac046802f031a02bc318838f20ae00b4173805b0cae01c4170804d2d2a0152038c0ab2d2a01c202dc1bd28e607ac0724039813a192404e808f08f200bc00d80390239006e00d80c8807300e417080e5021e038201cc05b021e0322017c02f00c1000e00180388193000c077406580060192050c00301410176001805c8147000c05140c5800605d205ec003019902ee0018206815b000c0ff40a9800604f2029c00300a5029600181de8137000c0ed40958006072a049c0031ce9024600180ce811f000c0df408780062aa2042c00301250076001801c8107000c0a9408180061cb203dc003161d01e60018c2280eb000c06f40678006035a031c003153d01860018c4e80bf000c617405b80062b6202ac00319c501360018c748097000c05d4047800a0ae2022c00302e500d60018034807f23740a3403da416003a017c2e1026100b600180e905c2321a007c003010500161578005001e000c04e81d90c91003e025807b001600142b082af056a247428a800309ee13bc28c86cb010605040a881d1020a513430881430341001600184f5000a0324007800509ea000c049802f02e618c47c781110043008400182df05ba0292010c0030041003e002804b001e09d40c880ac801f13d448c8005055e0ad416786fb02d6003a002c003005a005400282af2416083a016c00309ea))) (q (ReplayFast.packedGroup 4 0x4bcac085f920dd003e0018015002209d423b800e8023000c3478003002a0da4011806f0d2209ec023842300aa0b143ad400988fa000e0018345004601cc14080290081000e0068009002201ac03780ad006601543248047007e31a4015800308fe020416293870eb5004600483790022087c110809706e601bc0238291051e00740158c69238500460ca8009801a004c010827f0012087c110806f242e004406986130c22030400d40118042009401780110d2e02f2012c00d0012004c324802104fe088423c8081007a05ec1628427007d008623c8009002609d40074013802611e404e8027004a0294ab880588027008c23c80850042009c012959b007100260378013001200b413d8023013a01fc0fa806f0946013c02380fb084500b603780130012027423c802700a6128c47a81a8802700c401a80371b520a040244009808609ec1b3802300de11cc32a8169008e015416282c31cc2108c25186350a8202d400480c9002617e40164043804600340128219004100e604d81a8801300248fd403780123f5201ac0091fad00b60048fe4802300fc3c68e6a801300440068213006a00240164035806e00d40328023008609bc01c4043801a00dc01a806500460024109838a806b008c004821304c6099401a826f0c8900d613182650069) (q (ReplayFast.packedGroup 2 0x8c13f8237000600ec0878082800700041bf82148003003400180010112003c002960d013e11dc0f683b2800b000c00a800f05010006001800f00de038c0018015001e0024a9c8281000a11dc037800b0022004c0008019010d004e73581a727ea0ab2008c00b00060054007953905020014004806f0192) (ReplayFast.packedGroup 0 0x1800100a1000e00080170002007c00080a3000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37383 : (runProg 6 (evenMask 217) (s37383,get4 s37383 0) p37383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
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
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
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
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h30 h32 h87 h88 h90 h94 h96 h100 h102 h104 h106 h108
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s37383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,Z7289,(R u1 Z3 1)⟩,⟨(R Z810 u96 96),Z4793,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z2002 u40 40),Z5407,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z6559 u98 98) u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z237 65),Z3958,(R Z7652 u99 99),(R u65 Z237 65)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),(R Z4938 u90 90),(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨Z2295,(R Z5678 u102 102),Z2295,Z2295⟩,⟨(R Z3096 u44 44),(R (R (R Z6782 u30 30) u68 68) u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4260 u90 90),(R Z7793 u99 99),(R u65 Z450 65)⟩,⟨(R Z1286 u90 90),Z5084,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5983 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3254 127),(R Z6943 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4633,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1468 u30 30) u31 31),(R Z5281 u102 102),(R (R Z1468 u30 30) u31 31),(R (R Z1468 u30 30) u31 31)⟩,⟨(R Z2673 u36 36),Z6211,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3496,(R (R (R Z7118 u30 30) u94 94) u98 98),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3762,Z7376,(R u65 Z25 65)⟩,⟨Z903,(R Z4831 u106 106),Z903,Z903⟩,⟨Z2086,(R (R Z5525 u90 90) u106 106),Z2086,Z2086⟩,⟨Z2965,Z6616,Z2965,Z2965⟩⟩,⟨⟨Z281,Z4044,(R Z7686 u116 116),Z281⟩,⟨(R u24 Z1080 24),(R Z4977 u90 90),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2339,(R Z5804 u102 102),Z2339,Z2339⟩,⟨Z3149,(R (R Z6826 u68 68) u116 116),Z3149,Z3149⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4376 u90 90),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1341,(R Z5160 u102 102),Z1341,Z1341⟩,⟨(R u49 Z2510 49),Z6035,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z6986 u30 30) u94 94),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z706,Z4692,Z706,Z706⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5307,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2744 113),(R Z6312 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3564,(R Z7144 u99 99),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3817,(R Z7451 u98 98),(R u1 Z42 1)⟩,⟨(R u87 Z960 87),(R Z4875 u102 102),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R Z2134 u106 106),(R Z5577 u90 90),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2992,Z6712,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z331 79),Z4114,(R (R Z7710 u30 30) u94 94),(R u79 Z331 79)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5032,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2356,Z5833,Z2356,Z2356⟩,⟨(R Z3199 u30 30),(R (R Z6847 u68 68) u98 98),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4444 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1392 u95 95),Z5189,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2537 113),(R Z6091 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3351,Z7023,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z732 15),Z4739,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1873,(R Z5339 u90 90),Z1873,Z1873⟩,⟨Z2783,(R Z6456 u98 98),Z2783,Z2783⟩,⟨Z3618,(R (R Z7191 u30 30) u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z158,Z3869,Z7632,Z158⟩,⟨(R u24 Z981 24),Z4903,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R Z2212 u44 44),(R Z5624 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3050 127),(R Z6742 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u104 Z394 104),Z4188,(R Z7744 u98 98),(R u104 Z394 104)⟩,⟨(R u32 (R u24 Z1202 24) 32),Z5060,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2372,Z5860,Z2372,Z2372⟩,⟨(R Z3229 u94 94),Z6902,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4592 u102 102),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u32 Z1411 32),(R (R Z5228 u90 90) u106 106),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u113 Z2576 113),Z6147,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3434,(R (R Z7071 u30 30) u94 94),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z759 15),(R Z4770 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1923,(R Z5386 u102 102),Z1923,Z1923⟩,⟨(R u63 Z2820 63),(R (R Z6519 u30 30) u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3663,(R (R Z7244 u30 30) u94 94),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R (R Z7296 u30 30) u94 94),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4798,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5413,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u49 Z2929 49),(R Z6571 u99 99),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z261,Z3988,(R Z7659 u99 99),Z261⟩,⟨(R Z1046 u23 23),(R Z4945 u106 106),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2313,(R (R Z5789 u102 102) u106 106),Z2313,Z2313⟩,⟨(R u108 Z3107 108),(R Z6789 u68 68),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z463,Z4268,Z7813,Z463⟩,⟨Z1292,(R (R Z5106 u90 90) u102 102),Z1292,Z1292⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5992 u68 68) u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),(R (R Z6971 u30 30) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z669,Z4648,Z669,Z669⟩,⟨Z1490,(R Z5285 u106 106),Z1490,Z1490⟩,⟨(R u49 Z2706 49),(R Z6223 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3505,(R (R Z7124 u30 30) u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3767,(R Z7424 u98 98),(R u65 Z29 65)⟩,⟨Z913,Z4837,Z913,Z913⟩,⟨Z2099,(R (R Z5553 u90 90) u102 102),Z2099,Z2099⟩,⟨Z2977,Z6628,Z2977,Z2977⟩⟩,⟨⟨Z290,Z4058,(R (R (R Z7691 u30 30) u94 94) u98 98),Z290⟩,⟨(R u24 Z1089 24),Z4988,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2343,(R Z5810 u102 102),Z2343,Z2343⟩,⟨(R u127 Z3154 127),(R (R (R (R Z6830 u30 30) u68 68) u94 94) u99 99),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z512,(R Z4400 u90 90),Z512,Z512⟩,⟨(R Z1366 u31 31),(R Z5164 u102 102),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u49 Z2518 49),Z6055,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3295 127),(R (R Z6991 u30 30) u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z715,Z4708,Z715,Z715⟩,⟨Z1729,Z5311,Z1729,Z1729⟩,⟨Z2761,Z6348,Z2761,Z2761⟩,⟨Z3574,Z7151,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3847,(R Z7486 u116 116),(R u65 Z66 65)⟩,⟨Z967,(R Z4886 u106 106),Z967,Z967⟩,⟨Z2143,(R Z5582 u90 90),Z2143,Z2143⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6719 u68 68),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z341 79),Z4126,(R (R Z7721 u30 30) u94 94),(R u79 Z341 79)⟩,⟨(R u87 Z1174 87),(R Z5039 u106 106),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2360,(R Z5844 u106 106),Z2360,Z2360⟩,⟨Z3208,(R Z6870 u68 68),Z3208,Z3208⟩⟩,⟨⟨Z562,Z4460,Z562,Z562⟩,⟨Z1397,(R Z5199 u102 102),Z1397,Z1397⟩,⟨(R u49 Z2542 49),Z6103,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3359,Z7033,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z742 79),Z4748,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1885,Z5346,Z1885,Z1885⟩,⟨Z2794,Z6480,Z2794,Z2794⟩,⟨Z3633,(R Z7224 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3876,(R (R Z7637 u30 30) u94 94),(R Z167 u36 36)⟩,⟨Z985,(R Z4914 u106 106),Z985,Z985⟩,⟨(R Z2241 u99 99),(R Z5636 u106 106),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u127 Z3061 127),(R Z6751 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4206,(R Z7755 u98 98),(R u1 Z415 1)⟩,⟨Z1241,Z5069,Z1241,Z1241⟩,⟨Z2384,Z5865,Z2384,Z2384⟩,⟨(R u63 Z3237 63),Z6909,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4602 u102 102),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1429,(R Z5234 u90 90),Z1429,Z1429⟩,⟨(R u49 Z2597 49),(R Z6159 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3454,Z7101,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z763 15),(R Z4777 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1932,Z5391,Z1932,Z1932⟩,⟨(R u127 (R u87 Z2841 87) 127),(R (R Z6527 u30 30) u94 94),(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩,⟨Z3680,(R Z7249 u98 98),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3742,Z7339,(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4819 u90 90) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2065 104),Z5417,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2946 113),(R Z6587 u99 99),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z267,(R Z4016 u102 102),Z7665,Z267⟩,⟨(R u87 Z1053 87),Z4949,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2319,(R Z5793 u102 102),Z2319,Z2319⟩,⟨(R u108 Z3116 108),(R (R Z6815 u68 68) u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z478,Z4300,(R Z7837 u116 116),Z478⟩,⟨Z1302,(R Z5113 u90 90),Z1302,Z1302⟩,⟨(R Z2478 u40 40),(R Z6015 u68 68),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3266 63),Z6976,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4660 u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5293 u106 106),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u49 Z2719 49),(R Z6255 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3521,(R (R Z7128 u98 98) u99 99),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,(R (R (R Z7435 u30 30) u94 94) u99 99),(R u65 Z34 65)⟩,⟨(R Z939 u23 23),Z4848,(R Z939 u23 23),(R Z939 u23 23)⟩,⟨Z2109,(R (R Z5557 u90 90) u102 102),Z2109,Z2109⟩,⟨Z2981,Z6667,Z2981,Z2981⟩⟩,⟨⟨(R Z297 u102 102),Z4076,(R (R (R Z7696 u30 30) u94 94) u98 98),(R Z297 u102 102)⟩,⟨Z1109,(R Z5021 u102 102),Z1109,Z1109⟩,⟨Z2348,(R Z5814 u102 102),Z2348,Z2348⟩,⟨(R u127 Z3165 127),(R (R (R (R Z6836 u30 30) u68 68) u94 94) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4412 u90 90),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1371,(R Z5174 u106 106),Z1371,Z1371⟩,⟨(R u113 Z2527 113),(R Z6063 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,(R (R Z6998 u98 98) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z721 u94 94),Z4724,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1737,(R (R Z5331 u90 90) u102 102),Z1737,Z1737⟩,⟨Z2773,Z6420,Z2773,Z2773⟩,⟨Z3589,(R Z7167 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3858,(R (R Z7584 u30 30) u94 94),Z88⟩,⟨Z973,Z4891,Z973,Z973⟩,⟨Z2153,(R Z5586 u90 90),Z2153,Z2153⟩,⟨Z3018,(R Z6727 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z353,(R Z4156 u102 102),(R (R Z7729 u30 30) u94 94),Z353⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),Z5051,(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2364,(R Z5848 u106 106),Z2364,Z2364⟩,⟨Z3215,(R Z6880 u68 68),Z3215,Z3215⟩⟩,⟨⟨Z579,Z4484,Z579,Z579⟩,⟨(R u32 Z1401 32),Z5203,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u49 Z2546 49),Z6124,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3380,(R (R Z7042 u30 30) u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z747 79),Z4752,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1894,Z5351,Z1894,Z1894⟩,⟨(R Z2802 u102 102),(R (R (R Z6495 u30 30) u94 94) u98 98),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3641,Z7230,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3881,(R (R Z7642 u30 30) u94 94),(R u1 Z211 1)⟩,⟨(R u24 Z989 24),Z4921,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5648,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3071,(R Z6760 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z429,(R Z4228 u106 106),(R Z7764 u98 98),Z429⟩,⟨Z1260,(R Z5074 u90 90),Z1260,Z1260⟩,⟨(R Z2397 u106 106),Z5872,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3242 63),Z6920,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4612 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5244,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u113 Z2635 113),Z6172,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3463,(R Z7108 u98 98),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z767 15),Z4781,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1942,(R Z5397 u106 106),Z1942,Z1942⟩,⟨(R u127 (R u87 Z2850 87) 127),(R (R Z6535 u98 98) u99 99),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,⟨Z3688,(R Z7255 u98 98),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R (R Z7345 u30 30) u94 94),(R u65 Z21 65)⟩,⟨Z887,(R Z4823 u90 90),Z887,Z887⟩,⟨(R u104 Z2076 104),(R Z5518 u90 90),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2955 113),(R Z6600 u99 99),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z272,Z4032,(R Z7682 u116 116),Z272⟩,⟨Z1074,(R (R Z4970 u90 90) u102 102),Z1074,Z1074⟩,⟨Z2329,(R (R Z5799 u102 102) u106 106),Z2329,Z2329⟩,⟨(R u63 Z3127 63),(R (R Z6820 u68 68) u99 99),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z486,Z4304,(R Z7850 u116 116),Z486⟩,⟨(R Z1309 u30 30),(R Z5129 u102 102),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u104 Z2494 104),(R Z6024 u68 68),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3270 63),Z6981,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z696 u30 30),Z4676,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u32 (R (R Z1629 u30 30) u31 31) 32),(R Z5297 u106 106),(R u32 (R (R Z1629 u30 30) u31 31) 32),(R u32 (R (R Z1629 u30 30) u31 31) 32)⟩,⟨(R u113 Z2733 113),Z6292,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3547,(R (R Z7134 u98 98) u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3800,(R (R (R Z7441 u30 30) u94 94) u116 116),(R u1 Z38 1)⟩,⟨(R u87 Z949 87),(R Z4871 u102 102),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨Z2128,(R (R Z5569 u90 90) u106 106),Z2128,Z2128⟩,⟨Z2988,Z6695,Z2988,Z2988⟩⟩,⟨⟨(R u15 Z309 15),(R Z4096 u106 106),(R (R (R Z7704 u30 30) u94 94) u99 99),(R u15 Z309 15)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5025 u102 102),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2352,Z5823,Z2352,Z2352⟩,⟨Z3188,(R (R Z6842 u68 68) u98 98),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z543 79),Z4424,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1382,Z5183,Z1382,Z1382⟩,⟨(R u113 Z2531 113),Z6072,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,Z7012,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z727 15),Z4734,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1787 u36 36),(R Z5335 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2777,Z6444,Z2777,Z2777⟩,⟨Z3613,Z7172,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3863,(R (R Z7588 u98 98) u99 99),(R u1 Z104 1)⟩,⟨(R u24 Z977 24),Z4898,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z2159 u44 44),(R Z5620 u102 102),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3025 63),(R Z6735 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z364,Z4172,(R (R Z7733 u98 98) u99 99),Z364⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5055,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2368,(R Z5852 u106 106),Z2368,Z2368⟩,⟨(R Z3225 u94 94),(R (R Z6890 u30 30) u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z590 u44 44),Z4504,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u32 Z1406 32),Z5207,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u49 Z2550 49),(R Z6135 u99 99),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3417,(R Z7050 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z753 79),Z4764,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1918 u102 102),(R Z5382 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2806,(R (R Z6503 u30 30) u94 94),Z2806,Z2806⟩,⟨Z3647,(R (R (R Z7238 u30 30) u94 94) u98 98),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3885,(R Z7648 u98 98),(R u65 Z226 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z4930 u106 106),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R (R Z5673 u102 102) u106 106),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R Z3092 u44 44),(R (R (R Z6768 u30 30) u68 68) u94 94),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z441 65),Z4242,(R Z7768 u98 98),(R u65 Z441 65)⟩,⟨Z1280,Z5080,Z1280,Z1280⟩,⟨Z2401,(R Z5960 u68 68),Z2401,Z2401⟩,⟨(R u127 Z3249 127),Z6934,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4620 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1446 u90 90) u96 96),Z5255,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2669,(R (R Z6192 u30 30) u94 94),Z2669,Z2669⟩,⟨Z3489,Z7114,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z788 79),Z4786,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1977,(R Z5401 u106 106),Z1977,Z1977⟩,⟨(R u24 Z2872 24),(R Z6547 u98 98),(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3703,Z7279,Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R Z7290 u116 116),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4795,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2006 104),Z5408,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2912,(R Z6563 u98 98),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z238 65),Z3970,(R Z7656 u99 99),(R u65 Z238 65)⟩,⟨Z1023,Z4939,Z1023,Z1023⟩,⟨Z2300,(R Z5679 u102 102),Z2300,Z2300⟩,⟨(R Z3097 u44 44),(R (R Z6783 u68 68) u98 98),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),Z4261,Z7804,(R u65 Z452 65)⟩,⟨Z1287,Z5085,Z1287,Z1287⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5984 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3255 127),Z6944,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4636,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z5282 u102 102),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2700,Z6212,Z2700,Z2700⟩,⟨Z3498,(R (R (R Z7119 u30 30) u94 94) u99 99),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3763,(R Z7395 u116 116),(R u65 Z26 65)⟩,⟨Z906,Z4834,Z906,Z906⟩,⟨Z2087,(R Z5529 u90 90),Z2087,Z2087⟩,⟨Z2968,(R Z6619 u116 116),Z2968,Z2968⟩⟩,⟨⟨Z284,Z4048,Z7687,Z284⟩,⟨Z1082,(R Z4978 u90 90),Z1082,Z1082⟩,⟨Z2340,(R Z5805 u102 102),Z2340,Z2340⟩,⟨(R u127 Z3151 127),(R Z6827 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z4388 u90 90) u102 102),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R Z1362 u31 31),(R Z5161 u102 102),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u49 Z2511 49),Z6036,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3291 127),(R (R Z6988 u30 30) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z708,Z4696,Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5308,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2745 113),Z6320,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3566,Z7146,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R Z7465 u116 116),(R u1 Z43 1)⟩,⟨(R u87 Z961 87),Z4877,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2135,(R Z5579 u90 90),Z2135,Z2135⟩,⟨Z3002,(R Z6714 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z4116,(R (R Z7711 u30 30) u94 94),(R u87 (R u79 Z334 79) 87)⟩,⟨(R u87 Z1167 87),Z5034,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2357,(R Z5839 u106 106),Z2357,Z2357⟩,⟨(R Z3200 u30 30),(R Z6859 u68 68),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z555 79),Z4448,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1393 u95 95),(R Z5194 u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2538 113),Z6095,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3352,Z7026,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z735 15),(R Z4742 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1874,(R Z5343 u102 102),Z1874,Z1874⟩,⟨Z2788,Z6464,Z2788,Z2788⟩,⟨Z3619,Z7200,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3873,(R (R (R Z7633 u30 30) u94 94) u98 98),(R Z164 u36 36)⟩,⟨(R u24 Z982 24),Z4904,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z2214 u44 44),Z5628,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3051 127),(R (R Z6745 u68 68) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4190,(R (R Z7745 u98 98) u116 116),(R (R Z400 u68 68) u88 88)⟩,⟨(R u24 (R Z1205 u23 23) 24),Z5061,(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨Z2373,Z5861,Z2373,Z2373⟩,⟨(R u63 Z3232 63),Z6905,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z603,(R (R Z4593 u102 102) u106 106),Z603,Z603⟩,⟨(R u32 Z1412 32),(R Z5231 u90 90),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R (R Z2593 u98 98) u116 116),Z6148,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3437,Z7081,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z760 15),Z4771,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1929,(R Z5387 u102 102),Z1929,Z1929⟩,⟨(R u63 Z2823 63),(R (R Z6520 u30 30) u94 94),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3665,(R (R (R Z7245 u30 30) u94 94) u116 116),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3737,(R (R Z7332 u30 30) u94 94),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4813 u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5414,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u49 Z2932 49),(R Z6572 u99 99),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z262,(R Z3996 u90 90),Z7661,Z262⟩,⟨Z1048,Z4946,Z1048,Z1048⟩,⟨Z2314,(R Z5790 u102 102),Z2314,Z2314⟩,⟨(R u108 Z3109 108),(R (R Z6790 u68 68) u116 116),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z471,(R Z4288 u106 106),Z7814,Z471⟩,⟨Z1296,(R (R Z5108 u90 90) u106 106),Z1296,Z1296⟩,⟨Z2454,(R Z6000 u68 68),Z2454,Z2454⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z6972 u98 98),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z671,(R Z4652 u106 106),Z671,Z671⟩,⟨Z1491,Z5288,Z1491,Z1491⟩,⟨(R u49 Z2707 49),Z6228,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3506,(R (R (R Z7125 u30 30) u94 94) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3769,(R Z7431 u116 116),(R u65 Z30 65)⟩,⟨(R Z914 u90 90),(R Z4840 u102 102),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2104,(R (R Z5554 u90 90) u102 102),Z2104,Z2104⟩,⟨Z2978,Z6659,Z2978,Z2978⟩⟩,⟨⟨Z294,Z4060,(R (R (R Z7693 u30 30) u94 94) u98 98),Z294⟩,⟨(R u24 Z1092 24),Z4989,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2344,(R Z5811 u102 102),Z2344,Z2344⟩,⟨(R u127 Z3162 127),(R (R (R Z6831 u30 30) u68 68) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4401 u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1367 u31 31),Z5166,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u49 Z2524 49),Z6056,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3298 127),(R Z6993 u98 98),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4712,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1734 u36 36),Z5312,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2767,(R (R Z6407 u30 30) u94 94),Z2767,Z2767⟩,⟨Z3575,Z7159,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3848,(R (R Z7567 u30 30) u94 94),(R u65 Z67 65)⟩,⟨Z970,(R Z4887 u106 106),Z970,Z970⟩,⟨Z2144,(R Z5583 u90 90),Z2144,Z2144⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R (R Z6720 u30 30) u68 68) u94 94),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R Z4136 u90 90),(R (R Z7722 u30 30) u94 94),(R u87 (R u79 Z343 79) 87)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R Z5040 u106 106),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2361,(R Z5845 u106 106),Z2361,Z2361⟩,⟨Z3209,(R Z6873 u68 68),Z3209,Z3209⟩⟩,⟨⟨Z565,Z4468,Z565,Z565⟩,⟨Z1398,Z5200,Z1398,Z1398⟩,⟨(R u49 Z2543 49),Z6104,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3372,(R Z7034 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z743 79),Z4749,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1887,Z5348,Z1887,Z1887⟩,⟨Z2797,(R Z6483 u116 116),Z2797,Z2797⟩,⟨Z3635,Z7225,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3878,(R (R Z7639 u30 30) u94 94),(R u1 Z200 1)⟩,⟨Z986,Z4917,Z986,Z986⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5640,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3062 127),(R Z6752 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4222,(R (R Z7756 u98 98) u116 116),(R u1 Z421 1)⟩,⟨Z1242,Z5070,Z1242,Z1242⟩,⟨Z2390,Z5867,Z2390,Z2390⟩,⟨(R u63 Z3238 63),Z6913,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z612 u68 68),(R Z4604 u102 102),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1430,Z5235,Z1430,Z1430⟩,⟨(R u49 Z2598 49),Z6163,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3456,(R Z7104 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4778,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1933,Z5392,Z1933,Z1933⟩,⟨(R u127 Z2846 127),(R (R Z6528 u30 30) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3683,(R Z7251 u98 98),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3745,(R Z7340 u116 116),(R u1 Z18 1)⟩,⟨Z864,(R Z4820 u90 90),Z864,Z864⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z5512 u90 90) u102 102),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u113 Z2947 113),(R Z6588 u99 99),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z269,Z4020,Z7666,Z269⟩,⟨Z1057,Z4950,Z1057,Z1057⟩,⟨Z2326,(R (R Z5796 u102 102) u106 106),Z2326,Z2326⟩,⟨(R Z3119 u116 116),(R Z6817 u68 68),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z480,Z4301,Z7838,Z480⟩,⟨Z1303,(R Z5114 u90 90),Z1303,Z1303⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6016 u68 68),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3267 63),Z6978,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z693,(R Z4664 u106 106),Z693,Z693⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5294 u106 106),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2727 113),(R Z6256 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3524,(R Z7129 u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z35,Z3794,(R (R Z7436 u30 30) u94 94),Z35⟩,⟨(R Z940 u23 23),(R Z4868 u102 102),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2121,(R (R Z5558 u90 90) u102 102),Z2121,Z2121⟩,⟨Z2984,Z6668,Z2984,Z2984⟩⟩,⟨⟨(R Z298 u102 102),(R Z4086 u102 102),(R (R (R Z7701 u30 30) u94 94) u99 99),(R Z298 u102 102)⟩,⟨Z1112,(R (R Z5022 u102 102) u106 106),Z1112,Z1112⟩,⟨Z2349,(R Z5815 u102 102),Z2349,Z2349⟩,⟨(R u127 Z3166 127),(R (R (R Z6837 u30 30) u68 68) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4414 u90 90),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1375,(R Z5175 u106 106),Z1375,Z1375⟩,⟨(R u113 Z2528 113),(R Z6064 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3319,(R Z6999 u98 98),Z3319,Z3319⟩⟩,⟨⟨(R Z722 u94 94),Z4728,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1782,(R Z5332 u90 90),Z1782,Z1782⟩,⟨Z2774,Z6428,Z2774,Z2774⟩,⟨Z3591,Z7168,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3859,(R (R (R Z7585 u30 30) u94 94) u116 116),(R u1 Z89 1)⟩,⟨Z974,Z4893,Z974,Z974⟩,⟨Z2154,(R Z5589 u102 102),Z2154,Z2154⟩,⟨(R u63 Z3019 63),(R (R Z6728 u68 68) u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z354,Z4160,(R (R (R Z7730 u30 30) u94 94) u116 116),Z354⟩,⟨(R (R u87 Z1181 87) u95 95),Z5052,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2365,(R Z5849 u106 106),Z2365,Z2365⟩,⟨Z3217,(R (R Z6881 u68 68) u116 116),Z3217,Z3217⟩⟩,⟨⟨Z586,(R Z4488 u106 106),Z586,Z586⟩,⟨Z1402,Z5204,Z1402,Z1402⟩,⟨(R u49 Z2547 49),(R (R Z6128 u30 30) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3397,(R Z7043 u98 98),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z748 79),(R Z4754 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1896,(R Z5354 u102 102),Z1896,Z1896⟩,⟨(R Z2803 u102 102),(R (R (R Z6496 u30 30) u94 94) u98 98),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3642,Z7234,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3882,(R (R Z7643 u98 98) u99 99),(R u1 Z213 1)⟩,⟨Z990,(R Z4923 u90 90),Z990,Z990⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5650,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3073,(R (R Z6761 u68 68) u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z434 65),Z4230,(R Z7765 u98 98),(R u65 Z434 65)⟩,⟨Z1273,Z5075,Z1273,Z1273⟩,⟨(R Z2398 u102 102),(R Z5955 u68 68),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3244 63),(R (R Z6921 u30 30) u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4614 u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5245,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R (R Z2645 u99 99) u116 116),Z6184,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3465,(R Z7109 u99 99),Z3465,Z3465⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4782,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1943,(R Z5398 u106 106),Z1943,Z1943⟩,⟨(R u127 (R u87 Z2852 87) 127),(R (R Z6536 u98 98) u99 99),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩,⟨Z3697,(R Z7256 u98 98),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R (R Z7349 u30 30) u94 94),(R u65 Z22 65)⟩,⟨Z888,(R Z4824 u90 90),Z888,Z888⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5519 u90 90),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2956 113),Z6607,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z273,Z4036,Z7683,Z273⟩,⟨Z1076,(R (R Z4972 u90 90) u106 106),Z1076,Z1076⟩,⟨Z2330,(R (R Z5800 u102 102) u106 106),Z2330,Z2330⟩,⟨(R u63 Z3128 63),(R Z6821 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z496,Z4306,Z7851,Z496⟩,⟨(R Z1310 u30 30),(R Z5157 u102 102),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6028 u68 68),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R (R Z6982 u30 30) u94 94) u98 98),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4680,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1659,Z5300,Z1659,Z1659⟩,⟨(R u113 Z2738 113),Z6304,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3553,(R Z7135 u98 98),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3810,(R (R Z7442 u30 30) u94 94),(R u1 Z39 1)⟩,⟨(R u87 Z950 87),(R Z4872 u102 102),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R Z2130 u106 106),(R (R Z5571 u90 90) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2989,Z6696,Z2989,Z2989⟩⟩,⟨⟨(R u15 Z315 15),Z4104,(R (R Z7706 u30 30) u94 94),(R u15 Z315 15)⟩,⟨(R Z1125 u88 88),(R Z5026 u102 102),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2353,Z5824,Z2353,Z2353⟩,⟨Z3189,(R (R Z6844 u68 68) u98 98),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z544 79),(R Z4434 u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1388 u95 95),Z5186,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2532 113),Z6079,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3326,(R Z7013 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z728 15),Z4735,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1788 u36 36),(R Z5336 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2778,Z6448,Z2778,Z2778⟩,⟨Z3614,Z7176,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,(R Z7593 u98 98),(R u65 Z126 65)⟩,⟨Z978,Z4900,Z978,Z978⟩,⟨Z2189,(R Z5621 u102 102),Z2189,Z2189⟩,⟨(R u63 Z3037 63),(R Z6736 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u24 Z365 24),Z4176,(R (R Z7735 u98 98) u99 99),(R u24 Z365 24)⟩,⟨(R u24 Z1198 24),Z5056,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2369,Z5853,Z2369,Z2369⟩,⟨(R Z3226 u94 94),(R Z6891 u98 98),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z591 u44 44),Z4508,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u32 Z1407 32),(R Z5222 u90 90),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u49 Z2551 49),(R Z6136 u99 99),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3420,Z7051,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z755 79),Z4765,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1919 u102 102),(R (R Z5383 u102 102) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2808 63),(R (R Z6504 u30 30) u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3649,(R (R (R Z7239 u30 30) u94 94) u99 99),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3886,(R (R Z7649 u98 98) u116 116),(R u65 Z227 65)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),Z4933,(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨(R u108 Z2287 108),(R Z5674 u102 102),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3093,(R (R Z6769 u68 68) u98 98),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z446 65),Z4244,(R Z7772 u99 99),(R u65 Z446 65)⟩,⟨(R Z1282 u90 90),(R Z5081 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5963 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z6935 u30 30) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4624 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1447,Z5256,Z1447,Z1447⟩,⟨(R Z2670 u36 36),(R Z6195 u98 98),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3491,(R Z7115 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z789 79),(R Z4790 u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1989,(R Z5402 u106 106),Z1989,Z1989⟩,⟨(R Z2880 u40 40),(R Z6548 u98 98),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3708,Z7282,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,(R Z7291 u116 116),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4796,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2007 104),Z5409,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2920 49),(R Z6564 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3976,(R (R Z7657 u99 99) u116 116),(R u65 Z239 65)⟩,⟨(R Z1044 u23 23),Z4940,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2303,Z5702,Z2303,Z2303⟩,⟨(R u108 Z3100 108),(R (R Z6784 u68 68) u99 99),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z455,Z4263,Z7807,Z455⟩,⟨Z1290,Z5086,Z1290,Z1290⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z5988 u30 30) u68 68) u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),(R (R Z6960 u30 30) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4640,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z5283 u102 102),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u49 Z2701 49),Z6219,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3500,(R (R Z7120 u30 30) u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3764,(R (R Z7412 u30 30) u94 94),(R u65 Z27 65)⟩,⟨(R Z911 u90 90),Z4835,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z2089,(R Z5530 u90 90),Z2089,Z2089⟩,⟨Z2972,Z6623,Z2972,Z2972⟩⟩,⟨⟨Z285,Z4054,(R (R (R (R Z7688 u30 30) u94 94) u98 98) u99 99),Z285⟩,⟨Z1086,(R Z4982 u102 102),Z1086,Z1086⟩,⟨Z2341,(R Z5807 u102 102),Z2341,Z2341⟩,⟨(R u127 Z3152 127),(R Z6828 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4392 u90 90),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1363 u31 31),(R Z5162 u102 102),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u49 Z2514 49),Z6043,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3292 127),(R (R (R Z6989 u30 30) u94 94) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z710,Z4700,Z710,Z710⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5309,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2750,Z6336,Z2750,Z2750⟩,⟨Z3569,Z7148,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,Z7466,(R u1 Z44 1)⟩,⟨(R u87 Z962 87),Z4879,(R u87 Z962 87),(R u87 Z962 87)⟩,⟨Z2141,(R Z5580 u90 90),Z2141,Z2141⟩,⟨(R Z3012 u106 106),(R Z6715 u68 68),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z335 79),Z4120,(R (R Z7719 u30 30) u94 94),(R u79 Z335 79)⟩,⟨(R u87 Z1168 87),(R Z5037 u106 106),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2358,(R Z5840 u106 106),Z2358,Z2358⟩,⟨(R Z3201 u30 30),(R (R Z6860 u68 68) u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z556 79),Z4452,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1394,Z5195,Z1394,Z1394⟩,⟨(R u113 Z2540 113),Z6096,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3353,(R Z7031 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z737 15),(R Z4744 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1875,Z5344,Z1875,Z1875⟩,⟨Z2790,Z6472,Z2790,Z2790⟩,⟨Z3620,(R (R Z7216 u30 30) u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3874,(R (R (R Z7634 u30 30) u94 94) u99 99),(R Z165 u36 36)⟩,⟨(R u24 Z983 24),Z4905,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u108 Z2218 108),(R Z5634 u106 106),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3056 127),(R Z6747 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z406,Z4192,(R Z7746 u98 98),Z406⟩,⟨Z1235,(R Z5064 u102 102),Z1235,Z1235⟩,⟨Z2377,Z5863,Z2377,Z2377⟩,⟨(R u63 Z3233 63),(R (R Z6906 u30 30) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4596 u102 102) u106 106),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u32 Z1413 32),(R Z5232 u90 90),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2594,Z6155,Z2594,Z2594⟩,⟨Z3451,(R (R Z7096 u30 30) u94 94),Z3451,Z3451⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4772,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1930,(R Z5388 u102 102),Z1930,Z1930⟩,⟨(R u127 Z2834 127),(R (R (R Z6523 u30 30) u94 94) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3668,(R (R Z7246 u30 30) u94 94),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3738,(R Z7333 u98 98),(R u1 Z10 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4814 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5415,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u113 Z2940 113),(R Z6579 u99 99),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z263,Z4004,Z7663,Z263⟩,⟨(R u87 Z1051 87),Z4947,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2317,(R Z5791 u102 102),Z2317,Z2317⟩,⟨Z3110,(R Z6791 u68 68),Z3110,Z3110⟩⟩,⟨⟨Z472,Z4296,(R Z7815 u116 116),Z472⟩,⟨Z1297,(R Z5111 u90 90),Z1297,Z1297⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6007 u68 68),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3264,(R Z6973 u99 99),Z3264,Z3264⟩⟩,⟨⟨Z686,(R Z4656 u106 106),Z686,Z686⟩,⟨Z1493,Z5289,Z1493,Z1493⟩,⟨(R u49 Z2712 49),Z6232,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3517,(R (R Z7126 u30 30) u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3773,Z7432,(R u65 Z31 65)⟩,⟨(R Z915 u90 90),(R Z4842 u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2105,(R (R Z5555 u90 90) u102 102),Z2105,Z2105⟩,⟨Z2979,Z6660,Z2979,Z2979⟩⟩,⟨⟨(R Z295 u102 102),(R Z4068 u90 90),(R (R (R (R Z7694 u30 30) u94 94) u98 98) u116 116),(R Z295 u102 102)⟩,⟨Z1095,(R Z4993 u102 102),Z1095,Z1095⟩,⟨Z2345,(R Z5812 u102 102),Z2345,Z2345⟩,⟨(R u127 Z3163 127),(R (R (R Z6833 u30 30) u68 68) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4404 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1369,Z5168,Z1369,Z1369⟩,⟨(R u113 Z2525 113),(R (R Z6059 u30 30) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3316 u96 96),(R Z6995 u98 98),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z719,Z4716,Z719,Z719⟩,⟨(R Z1735 u36 36),(R Z5327 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2768,(R (R Z6408 u30 30) u94 94),Z2768,Z2768⟩,⟨Z3578,(R Z7160 u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3849,(R (R (R Z7578 u30 30) u94 94) u98 98),(R u65 Z69 65)⟩,⟨(R u24 Z971 24),(R Z4888 u106 106),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2145,(R Z5584 u90 90),Z2145,Z2145⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z6721 u68 68) u98 98),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z344 79),Z4140,(R (R (R Z7727 u30 30) u94 94) u116 116),(R u79 Z344 79)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z5047,(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2362,(R Z5846 u106 106),Z2362,Z2362⟩,⟨Z3211,(R (R Z6878 u68 68) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z567,(R Z4478 u102 102),Z567,Z567⟩,⟨(R u32 Z1399 32),(R Z5201 u106 106),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u49 Z2544 49),Z6119,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3375,Z7036,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z744 79),Z4750,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1892,Z5349,Z1892,Z1892⟩,⟨(R Z2800 u102 102),Z6488,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3637,(R (R Z7227 u30 30) u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3879,(R (R (R Z7640 u30 30) u94 94) u116 116),(R u1 Z201 1)⟩,⟨(R u24 Z987 24),Z4918,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u108 Z2274 108),Z5643,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3063 127),(R (R (R Z6753 u30 30) u68 68) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4225 u106 106),(R Z7758 u98 98),(R u1 Z424 1)⟩,⟨Z1254,Z5071,Z1254,Z1254⟩,⟨(R (R Z2395 u102 102) u106 106),Z5869,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3239 63),(R Z6914 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z618,(R Z4608 u102 102),Z618,Z618⟩,⟨Z1440,(R Z5238 u102 102),Z1440,Z1440⟩,⟨(R u49 Z2610 49),Z6164,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3458,Z7105,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z765 15),Z4779,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1934,Z5393,Z1934,Z1934⟩,⟨(R u127 (R u87 Z2847 87) 127),(R (R Z6531 u30 30) u94 94),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,⟨Z3684,(R Z7253 u98 98),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3746,(R (R (R Z7343 u30 30) u94 94) u98 98),(R u65 Z19 65)⟩,⟨Z885,(R Z4821 u90 90),Z885,Z885⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z5514 u90 90) u106 106),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u113 Z2952 113),(R (R Z6591 u99 99) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z270,(R Z4024 u106 106),Z7674,Z270⟩,⟨(R u87 Z1063 87),Z4951,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2327,(R (R Z5797 u102 102) u106 106),Z2327,Z2327⟩,⟨Z3124,(R (R (R Z6818 u30 30) u68 68) u94 94),Z3124,Z3124⟩⟩,⟨⟨Z483,Z4302,Z7839,Z483⟩,⟨Z1304,(R Z5118 u102 102),Z1304,Z1304⟩,⟨(R u108 (R u104 Z2491 104) 108),(R (R Z6019 u68 68) u116 116),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z6979 u116 116),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4668 u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5295 u106 106),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2731 113),Z6264,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3545,(R Z7131 u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3795,(R (R Z7438 u30 30) u94 94),(R u1 Z36 1)⟩,⟨Z941,(R (R Z4869 u102 102) u106 106),Z941,Z941⟩,⟨Z2122,(R (R Z5567 u90 90) u106 106),Z2122,Z2122⟩,⟨Z2986,Z6672,Z2986,Z2986⟩⟩,⟨⟨(R Z299 u102 102),(R Z4088 u102 102),(R (R (R (R Z7702 u30 30) u94 94) u99 99) u116 116),(R Z299 u102 102)⟩,⟨Z1121,(R Z5023 u102 102),Z1121,Z1121⟩,⟨Z2350,(R Z5816 u102 102),Z2350,Z2350⟩,⟨Z3175,(R (R (R Z6838 u30 30) u68 68) u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z531 15),(R Z4416 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1376,(R Z5177 u106 106),Z1376,Z1376⟩,⟨(R u113 Z2529 113),(R Z6067 u99 99),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,(R Z7000 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R Z723 u94 94),Z4732,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1783,(R (R Z5333 u90 90) u106 106),Z1783,Z1783⟩,⟨Z2775,Z6435,Z2775,Z2775⟩,⟨Z3595,Z7169,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R (R Z7586 u30 30) u94 94),(R u1 Z91 1)⟩,⟨(R u24 Z975 24),Z4894,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2155,(R (R Z5618 u102 102) u106 106),Z2155,Z2155⟩,⟨(R u63 Z3023 63),(R Z6729 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4164 u106 106),(R (R (R Z7731 u30 30) u94 94) u116 116),(R u24 Z356 24)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z5053,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2366,(R Z5850 u106 106),Z2366,Z2366⟩,⟨Z3220,(R (R Z6882 u68 68) u116 116),Z3220,Z3220⟩⟩,⟨⟨(R Z588 u44 44),Z4492,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1404,Z5205,Z1404,Z1404⟩,⟨(R u49 Z2548 49),(R Z6131 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3405,Z7047,Z3405,Z3405⟩⟩,⟨⟨(R u79 Z750 79),(R Z4759 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1897,Z5359,Z1897,Z1897⟩,⟨(R Z2804 u102 102),(R (R (R Z6499 u30 30) u94 94) u99 99),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3644,(R Z7235 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3883,(R Z7644 u98 98),(R u65 Z221 65)⟩,⟨Z998,Z4924,Z998,Z998⟩,⟨(R u108 Z2278 108),Z5651,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3082,(R Z6763 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z437 65),Z4234,(R (R Z7766 u98 98) u116 116),(R u65 Z437 65)⟩,⟨Z1274,Z5076,Z1274,Z1274⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5956 u68 68),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z6928,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4616 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1444 u90 90),Z5246,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2652,Z6187,Z2652,Z2652⟩,⟨Z3467,Z7110,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z785 79),Z4783,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1944,(R Z5399 u106 106),Z1944,Z1944⟩,⟨Z2859,(R Z6539 u98 98),Z2859,Z2859⟩,⟨Z3699,Z7268,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R (R (R Z7350 u30 30) u94 94) u116 116),(R u65 Z23 65)⟩,⟨Z889,(R Z4825 u90 90),Z889,Z889⟩,⟨Z2083,(R Z5520 u90 90),Z2083,Z2083⟩,⟨(R u113 Z2958 113),Z6608,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z275,Z4038,Z7684,Z275⟩,⟨(R u24 Z1077 24),(R Z4975 u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2331,(R (R Z5801 u102 102) u106 106),Z2331,Z2331⟩,⟨(R u63 Z3138 63),(R Z6823 u68 68),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z506 u90 90),Z4308,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1311 u30 30),(R (R Z5158 u102 102) u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6031,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u63 Z3272 63),(R (R (R Z6983 u30 30) u94 94) u99 99),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z702,Z4684,Z702,Z702⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5303,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2739 113),(R (R Z6308 u30 30) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3555,(R Z7136 u98 98),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3813,(R (R Z7443 u30 30) u94 94),(R u1 Z40 1)⟩,⟨Z951,(R Z4873 u102 102),Z951,Z951⟩,⟨(R Z2131 u106 106),(R Z5572 u90 90),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2990,Z6700,Z2990,Z2990⟩⟩,⟨⟨(R u15 Z318 15),Z4108,(R (R Z7708 u30 30) u94 94),(R u15 Z318 15)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5027 u102 102),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2354,Z5828,Z2354,Z2354⟩,⟨Z3194,(R (R (R Z6845 u68 68) u98 98) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z545 79),(R Z4436 u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1389 u95 95),Z5187,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2534 113),Z6080,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3327,Z7014,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z730 15),(R Z4737 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1789 u36 36),(R Z5337 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2779,(R (R Z6452 u30 30) u94 94),Z2779,Z2779⟩,⟨Z3615,(R (R Z7177 u30 30) u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R Z7596 u98 98),(R u65 Z128 65)⟩,⟨Z979,Z4901,Z979,Z979⟩,⟨Z2203,(R Z5622 u102 102),Z2203,Z2203⟩,⟨(R u127 Z3045 127),(R (R (R Z6737 u30 30) u68 68) u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4180,(R (R Z7737 u98 98) u99 99),(R Z375 u40 40)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z5057,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2370,Z5857,Z2370,Z2370⟩,⟨(R Z3227 u94 94),Z6895,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z594,Z4512,Z594,Z594⟩,⟨Z1408,(R Z5223 u90 90),Z1408,Z1408⟩,⟨(R u113 Z2572 113),Z6139,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3432,Z7052,Z3432,Z3432⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4767,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1920 u102 102),(R Z5384 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2811 63),(R (R Z6511 u30 30) u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3651,(R (R Z7240 u30 30) u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3922,(R Z7650 u98 98),(R u65 Z232 65)⟩,⟨(R (R Z1020 u68 68) u116 116),Z4934,(R (R Z1020 u68 68) u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z5676 u102 102),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R Z3094 u44 44),(R (R Z6776 u68 68) u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z447 65),Z4246,(R Z7783 u99 99),(R u65 Z447 65)⟩,⟨(R Z1283 u90 90),Z5082,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5964 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),(R Z6937 u99 99),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4628,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1464,(R (R Z5278 u102 102) u106 106),Z1464,Z1464⟩,⟨(R Z2671 u36 36),(R Z6196 u98 98),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3493,Z7116,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z791 79),Z4791,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1990,Z5404,Z1990,Z1990⟩,⟨(R u104 Z2888 104),(R Z6555 u98 98),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3710,(R Z7287 u116 116),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,Z7292,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4797,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2029 u99 99),Z5412,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u49 Z2921 49),(R Z6568 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z247,Z3980,(R Z7658 u99 99),Z247⟩,⟨(R Z1045 u23 23),(R Z4943 u102 102),(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨Z2312,Z5706,Z2312,Z2312⟩,⟨Z3101,(R Z6785 u68 68),Z3101,Z3101⟩⟩,⟨⟨Z459,Z4264,(R Z7812 u116 116),Z459⟩,⟨Z1291,Z5087,Z1291,Z1291⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5991 u68 68) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),Z6969,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4644,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z5284 u102 102),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u49 Z2705 49),Z6220,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3501,(R (R Z7122 u30 30) u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3765,(R (R Z7423 u30 30) u94 94),(R u65 Z28 65)⟩,⟨(R Z912 u90 90),Z4836,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z2096,(R (R (R Z5552 u90 90) u102 102) u106 106),Z2096,Z2096⟩,⟨Z2975,Z6624,Z2975,Z2975⟩⟩,⟨⟨Z287,Z4056,(R (R (R Z7689 u30 30) u94 94) u98 98),Z287⟩,⟨(R u24 Z1088 24),(R Z4984 u106 106),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2342,(R Z5808 u102 102),Z2342,Z2342⟩,⟨(R u127 Z3153 127),(R (R (R (R Z6829 u30 30) u68 68) u94 94) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z4396 u90 90) u106 106),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R Z1364 u31 31),(R Z5163 u102 102),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u49 Z2515 49),Z6051,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3293 127),(R (R Z6990 u30 30) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z712,Z4704,Z712,Z712⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5310,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2753,Z6343,Z2753,Z2753⟩,⟨Z3572,Z7150,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,Z7484,(R u1 Z45 1)⟩,⟨Z963,(R Z4885 u106 106),Z963,Z963⟩,⟨Z2142,(R Z5581 u90 90),Z2142,Z2142⟩,⟨(R Z3013 u90 90),(R Z6716 u68 68),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z4122,(R (R (R Z7720 u30 30) u94 94) u116 116),(R u87 (R u79 Z340 79) 87)⟩,⟨(R u87 Z1171 87),(R Z5038 u106 106),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨Z2359,(R Z5843 u106 106),Z2359,Z2359⟩,⟨(R Z3203 u30 30),(R Z6861 u68 68),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z557 79),Z4456,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 Z1395 32),Z5196,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2541,Z6100,Z2541,Z2541⟩,⟨Z3357,Z7032,Z3357,Z3357⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4747,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1879,(R Z5345 u106 106),Z1879,Z1879⟩,⟨Z2792,Z6479,Z2792,Z2792⟩,⟨Z3632,(R Z7217 u98 98),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3875,(R (R Z7635 u30 30) u94 94),(R Z166 u36 36)⟩,⟨Z984,(R Z4912 u102 102),Z984,Z984⟩,⟨(R u108 Z2219 108),(R Z5635 u106 106),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3057 127),(R Z6748 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4200 u90 90),(R Z7747 u98 98),(R u1 Z414 1)⟩,⟨Z1236,(R Z5066 u106 106),Z1236,Z1236⟩,⟨Z2378,Z5864,Z2378,Z2378⟩,⟨(R u63 Z3235 63),(R Z6907 u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4600 u102 102),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1428,(R Z5233 u90 90),Z1428,Z1428⟩,⟨(R u49 Z2596 49),Z6156,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3452,(R Z7097 u98 98),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z762 15),(R Z4775 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1931,(R Z5389 u102 102),Z1931,Z1931⟩,⟨(R u127 Z2837 127),(R (R (R Z6524 u30 30) u94 94) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3672,(R (R Z7247 u30 30) u94 94),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R Z7334 u99 99),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4817 u90 90) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2064 104),Z5416,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2943 113),(R Z6580 u99 99),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z265,(R Z4014 u102 102),(R Z7664 u116 116),Z265⟩,⟨(R u87 Z1052 87),Z4948,(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z2318,(R Z5792 u102 102),Z2318,Z2318⟩,⟨(R u108 Z3113 108),(R (R (R Z6807 u30 30) u68 68) u94 94),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z475,Z4298,Z7817,Z475⟩,⟨Z1298,(R Z5112 u90 90),Z1298,Z1298⟩,⟨(R Z2477 u44 44),(R Z6008 u68 68),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3265 63),Z6974,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z689,(R Z4658 u106 106),Z689,Z689⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5292 u106 106),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u49 Z2717 49),(R (R Z6252 u30 30) u94 94),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3519,(R (R Z7127 u30 30) u94 94),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3774,(R (R (R Z7434 u30 30) u94 94) u98 98),(R u65 Z32 65)⟩,⟨Z917,Z4845,Z917,Z917⟩,⟨Z2108,(R (R Z5556 u90 90) u102 102),Z2108,Z2108⟩,⟨Z2980,(R Z6663 u116 116),Z2980,Z2980⟩⟩,⟨⟨(R Z296 u102 102),Z4072,(R (R (R Z7695 u30 30) u94 94) u98 98),(R Z296 u102 102)⟩,⟨Z1108,Z5000,Z1108,Z1108⟩,⟨Z2347,(R Z5813 u102 102),Z2347,Z2347⟩,⟨(R u127 Z3164 127),(R (R (R Z6835 u30 30) u68 68) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4408 u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1370,(R Z5173 u106 106),Z1370,Z1370⟩,⟨(R u113 Z2526 113),(R (R Z6060 u30 30) u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,(R Z6997 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R Z720 u94 94),Z4720,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1736 u36 36),(R Z5328 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2769,(R Z6412 u98 98),Z2769,Z2769⟩,⟨Z3579,Z7162,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3854,(R (R Z7580 u30 30) u94 94),(R (R Z87 u68 68) u98 98)⟩,⟨Z972,Z4890,Z972,Z972⟩,⟨Z2146,(R Z5585 u90 90),Z2146,Z2146⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6723 u68 68),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z4144,(R (R Z7728 u30 30) u94 94),(R u87 (R u79 Z346 79) 87)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),Z5049,(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2363,(R Z5847 u106 106),Z2363,Z2363⟩,⟨Z3214,(R Z6879 u68 68),Z3214,Z3214⟩⟩,⟨⟨Z576,(R Z4480 u102 102),Z576,Z576⟩,⟨(R u32 Z1400 32),Z5202,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u49 Z2545 49),Z6120,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3378,Z7041,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z746 79),Z4751,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1893,Z5350,Z1893,Z1893⟩,⟨Z2801,Z6492,Z2801,Z2801⟩,⟨Z3639,(R Z7228 u98 98),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3880,(R (R Z7641 u30 30) u94 94),(R u1 Z206 1)⟩,⟨(R u24 Z988 24),Z4919,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u108 Z2275 108),Z5647,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3068,(R (R Z6754 u68 68) u98 98),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z426 1),(R Z4226 u106 106),(R (R Z7763 u98 98) u116 116),(R u1 Z426 1)⟩,⟨Z1259,Z5072,Z1259,Z1259⟩,⟨(R (R Z2396 u102 102) u106 106),Z5870,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3241 63),Z6915,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4610 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1441 u90 90) u96 96),Z5243,(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R u113 Z2633 113),Z6168,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3460,(R (R Z7107 u30 30) u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4780,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1941,Z5394,Z1941,Z1941⟩,⟨(R u127 Z2849 127),(R (R Z6532 u30 30) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3686,(R (R Z7254 u98 98) u116 116),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R (R (R Z7344 u30 30) u94 94) u99 99),(R u65 Z20 65)⟩,⟨Z886,(R Z4822 u90 90),Z886,Z886⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5517 u90 90),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u113 Z2953 113),(R Z6595 u99 99),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z271,Z4028,Z7677,Z271⟩,⟨(R u87 Z1064 87),(R Z4966 u90 90),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2328,(R (R Z5798 u102 102) u106 106),Z2328,Z2328⟩,⟨(R u63 Z3125 63),(R (R Z6819 u68 68) u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z484,Z4303,(R Z7841 u116 116),Z484⟩,⟨Z1308,Z5124,Z1308,Z1308⟩,⟨(R u108 Z2492 108),(R Z6023 u68 68),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3269 63),Z6980,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4672 u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1499 u95 95),(R Z5296 u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2732 113),Z6272,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3546,(R Z7133 u98 98),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,(R (R Z7440 u30 30) u94 94),(R u1 Z37 1)⟩,⟨(R u87 Z948 87),(R Z4870 u102 102),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z2125,(R (R Z5568 u90 90) u106 106),Z2125,Z2125⟩,⟨Z2987,(R Z6691 u116 116),Z2987,Z2987⟩⟩,⟨⟨Z300,Z4092,(R (R (R Z7703 u30 30) u94 94) u99 99),Z300⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5024 u102 102),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2351,(R Z5819 u106 106),Z2351,Z2351⟩,⟨Z3177,(R (R Z6840 u68 68) u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z539 79),(R Z4420 u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1381,Z5179,Z1381,Z1381⟩,⟨(R u113 Z2530 113),Z6071,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,(R Z7005 u99 99),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z726 15),Z4733,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1786 u36 36),(R Z5334 u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2776,Z6443,Z2776,Z2776⟩,⟨Z3596,(R Z7171 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R (R Z7587 u30 30) u94 94),(R u1 Z92 1)⟩,⟨(R u24 Z976 24),Z4895,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2156,(R Z5619 u102 102),Z2156,Z2156⟩,⟨(R u63 Z3024 63),(R Z6731 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u24 Z359 24),Z4168,(R (R Z7732 u30 30) u94 94),(R u24 Z359 24)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z5054,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2367,(R Z5851 u106 106),Z2367,Z2367⟩,⟨Z3224,Z6889,Z3224,Z3224⟩⟩,⟨⟨(R Z589 u44 44),Z4500,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u32 Z1405 32),Z5206,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u49 Z2549 49),(R Z6132 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3412,Z7049,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z751 79),(R Z4761 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1911,Z5360,Z1911,Z1911⟩,⟨(R Z2805 u102 102),(R (R (R Z6500 u30 30) u94 94) u99 99),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3645,Z7236,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3884,(R Z7646 u98 98),(R u65 Z225 65)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z4928 u102 102),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5652,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3086,(R Z6767 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z440 65),Z4240,(R (R Z7767 u98 98) u116 116),(R u65 Z440 65)⟩,⟨Z1277,(R Z5079 u102 102),Z1277,Z1277⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z5959 u68 68),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3248 127),(R Z6929 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4617 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1445 u96 96),(R Z5249 u102 102),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2658,Z6188,Z2658,Z2658⟩,⟨Z3488,Z7112,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z786 79),(R Z4785 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1948 u40 40),(R Z5400 u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u24 Z2866 24),(R Z6540 u98 98),(R u24 Z2866 24),(R u24 Z2866 24)⟩,⟨Z3701,Z7270,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,(R (R Z7351 u30 30) u94 94),(R u65 Z24 65)⟩,⟨Z902,(R Z4829 u102 102),Z902,Z902⟩,⟨Z2084,(R (R Z5523 u90 90) u102 102),Z2084,Z2084⟩,⟨Z2961,Z6615,Z2961,Z2961⟩⟩,⟨⟨Z276,Z4040,(R Z7685 u116 116),Z276⟩,⟨(R u24 Z1079 24),(R Z4976 u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2338,(R Z5803 u102 102),Z2338,Z2338⟩,⟨(R u63 Z3140 63),(R Z6825 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4372 u90 90),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1314 u30 30),(R Z5159 u102 102),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u49 Z2509 49),Z6032,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z6984 u30 30) u94 94),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z704,Z4688,Z704,Z704⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5304,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2743 113),(R Z6311 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3561,(R Z7139 u99 99),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3816,(R (R Z7450 u98 98) u116 116),(R u1 Z41 1)⟩,⟨Z952,(R Z4874 u102 102),Z952,Z952⟩,⟨(R Z2133 u106 106),(R Z5574 u90 90),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2991,(R Z6703 u116 116),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z328 79),Z4112,(R (R (R Z7709 u30 30) u94 94) u116 116),(R u79 Z328 79)⟩,⟨(R Z1127 u94 94),(R Z5028 u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2355,Z5832,Z2355,Z2355⟩,⟨Z3198,(R (R Z6846 u68 68) u98 98),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z550 79),Z4440,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1390 u95 95),Z5188,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2535 113),Z6087,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3328,Z7015,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z731 15),Z4738,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1871,(R Z5338 u90 90),Z1871,Z1871⟩,⟨Z2781,(R Z6455 u98 98),Z2781,Z2781⟩,⟨Z3616,(R Z7185 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z3868,(R Z7631 u116 116),(R (R Z139 u68 68) u99 99)⟩,⟨Z980,Z4902,Z980,Z980⟩,⟨Z2204,(R Z5623 u102 102),Z2204,Z2204⟩,⟨(R u127 Z3049 127),(R (R Z6738 u68 68) u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u104 Z383 104),Z4184,(R (R Z7740 u98 98) u99 99),(R u104 Z383 104)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z5059 u90 90),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2371,Z5859,Z2371,Z2371⟩,⟨(R Z3228 u94 94),Z6900,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4590 u102 102),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1410,(R (R Z5226 u90 90) u102 102),Z1410,Z1410⟩,⟨(R u113 Z2574 113),Z6140,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3433,(R (R Z7057 u30 30) u94 94),Z3433,Z3433⟩⟩,⟨⟨Z758,Z4768,Z758,Z758⟩,⟨(R Z1922 u102 102),(R Z5385 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2814 63),(R (R Z6512 u30 30) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3661,(R (R Z7242 u30 30) u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3954,(R Z7651 u98 98),(R u65 Z233 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z4935,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z5677 u102 102),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R Z3095 u44 44),(R Z6777 u68 68),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),Z4252,(R Z7792 u99 99),(R u65 Z449 65)⟩,⟨(R Z1285 u90 90),Z5083,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5980 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3253 127),Z6942,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4632,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1465,(R Z5280 u102 102),Z1465,Z1465⟩,⟨(R Z2672 u36 36),Z6204,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3495,Z7117,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z793 79),(R Z4792 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2001 u40 40),Z5405,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 Z2899 104),(R Z6556 u98 98),(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3716,Z7288,Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37383 ok37383)
