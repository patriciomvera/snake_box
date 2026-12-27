import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s25786 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 89619861667856) (lf 90117) (lf 90117)) (node (lf 10805813393) (lf 1008889885857480728) (lf 10805813393) (lf 10805813393)) (node (lf 1062970472097464516) (lf 1044957718224109576) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1135043461982863588) (lf 882780298319200264) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 83572548509830) (lf 105564055535656) (lf 83572548509830) (lf 83572548509830)) (node (lf 11745452199) (lf 7600923335263932383260) (lf 11745452199) (lf 11745452199)) (node (lf 16711950551) (lf 14965768228) (lf 16711950551) (lf 16711950551)) (node (lf 9445872513900345131228) (lf 7305739396888977145876) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3422724115) (lf 1135012670153392192) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 8265105211006091182126) (lf 66524816023607) (lf 66524816023607)) (node (lf 1153045214564941984) (lf 1062972119954849848) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293461) (lf 1099008059235991588) (lf 3293461) (lf 3293461))) (node (node (lf 6107389979) (lf 112159850037264) (lf 6107389979) (lf 6107389979)) (node (lf 12953526433) (lf 1008926176989413466) (lf 12953526433) (lf 12953526433)) (node (lf 16644907238) (lf 1062970465587028060) (lf 16644907238) (lf 16644907238)) (node (lf 3424599) (lf 891820483057057852) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597579) (lf 1116999919636250640) (lf 1597579) (lf 1597579)) (node (lf 1466531) (lf 918839887300919320) (lf 1466531) (lf 1466531)) (node (lf 794703) (lf 1004411577950584844) (lf 794703) (lf 794703)) (node (lf 9150697582724241866934) (lf 9003074032256896827400) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9887580933094851559428) (lf 927837191689322542) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 837769598262853778) (lf 8043744272225569259548) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003407855819) (lf 127558314950692) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105567) (lf 8560172037099036901396) (lf 2105567) (lf 2105567))) (node (node (lf 10268876947) (lf 1117005970372755534) (lf 10268876947) (lf 10268876947)) (node (lf 136901614297241) (lf 1008906379606097974) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990851) (lf 909834883244310596) (lf 1990851) (lf 1990851)) (node (lf 3260709) (lf 882796790993616934) (lf 3260709) (lf 3260709))) (node (node (lf 85835946946058649289785356) (lf 9297996761853464100880) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1026932878448541828) (lf 9298140911126400680014) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13429788193594314408036) (lf 7231754255613330292744) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490145) (lf 9003056051943247773766) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000343173) (lf 1008895936929988632) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 9150512885654113337368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698602707) (lf 1004393986301149204) (lf 14698602707) (lf 14698602707)) (node (lf 16712016057) (lf 828739301277106188) (lf 16712016057) (lf 16712016057))) (node (node (lf 112710479093893) (lf 112162401181750) (lf 112710479093893) (lf 112710479093893)) (node (lf 4094107669) (lf 1008908577555300392) (lf 4094107669) (lf 4094107669)) (node (lf 139103322218715) (lf 1004418176765280294) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067521) (lf 1098969576328445988) (lf 8658067521) (lf 8658067521))) (node (node (lf 12282159251) (lf 123156241973344) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 9298276008120105762874) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638241477) (lf 1004418178912763974) (lf 15638241477) (lf 15638241477)) (node (lf 3473719) (lf 909820588183748650) (lf 3473719) (lf 3473719))) (node (node (lf 778273) (lf 8265069165716397735952) (lf 778273) (lf 778273)) (node (lf 581641) (lf 1135026961187209306) (lf 581641) (lf 581641)) (node (lf 16040943823) (lf 828737101985251336) (lf 16040943823) (lf 16040943823)) (lf 3539313))) (node (node (node (lf 11208417415) (lf 963859940924637212) (lf 11208417415) (lf 11208417415)) (node (lf 10994736881380117200906) (lf 963856087935942684) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1613973) (lf 990873288258060308) (lf 1613973) (lf 1613973)) (node (lf 2072701) (lf 6567788569145960087572) (lf 2072701) (lf 2072701))) (node (node (lf 11745222791) (lf 102265521045562) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957927) (lf 1117005965339246632) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353181) (lf 882810542271004722) (lf 16980353181) (lf 16980353181)) (node (lf 3227907) (lf 107756703416356) (lf 3227907) (lf 3227907))) (node (node (lf 10268893321) (lf 8043465042451602014224) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311901) (lf 1008911877164236864) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911015) (lf 1044957722653294666) (lf 16040911015) (lf 16040911015)) (node (lf 3260741) (lf 882806686598266936) (lf 3260741) (lf 3260741))) (node (node (lf 1826967) (lf 1116971880479064080) (lf 1826967) (lf 1826967)) (node (lf 129207314800843) (lf 1004403881100640264) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880275) (lf 9002758780282980319240) (lf 16577880275) (lf 16577880275)) (lf 3506557)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837759150552727568) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329817) (lf 8264925054926368129048) (lf 12953329817) (lf 12953329817)) (node (lf 8707854107422429315212) (lf 1098953083654496264) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986896951) (lf 1098953083654209544) (lf 7986896951) (lf 7986896951))) (node (node (lf 5033271307) (lf 119857706909736) (lf 5033271307) (lf 5033271307)) (node (lf 8781505959233624260750) (lf 9298023790048298139676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843353) (lf 108858027065380) (lf 1843353) (lf 1843353)) (node (lf 1139548161054703836) (lf 8560117993903508357140) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10403094675) (lf 117661435977814) (lf 10403094675) (lf 10403094675)) (node (lf 4362543145) (lf 918839889314185270) (lf 4362543145) (lf 4362543145)) (node (lf 1892581) (lf 107758515421244) (lf 1892581) (lf 1892581)) (node (lf 3490073) (lf 8560054953404329705510) (lf 3490073) (lf 3490073))) (node (node (lf 14698127515) (lf 1116971880478474256) (lf 14698127515) (lf 14698127515)) (node (lf 581699) (lf 1117015866581385312) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 1062977068226936936) (lf 7315742763) (lf 7315742763)) (node (lf 3440987) (lf 1044946171204288572) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1089541) (lf 878287699444989976) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 9150449835259330035736) (lf 1368103) (lf 1368103)) (node (lf 6510206993) (lf 1004423672578670604) (lf 6510206993) (lf 6510206993)) (node (lf 13872528070710259515448) (lf 9002677717688710758412) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1206980094170578948) (lf 981880387217866798) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8929061901273685835922) (lf 1008892085954936860) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029609626) (lf 134153237332004) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056415) (lf 8707908119275567382548) (lf 2056415) (lf 2056415))) (node (node (lf 10537312389) (lf 1008923975214694486) (lf 10537312389) (lf 10537312389)) (node (lf 1116998273120780440) (lf 864793390553235514) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7315726437) (lf 990899676537126980) (lf 7315726437) (lf 7315726437)) (node (lf 3326247) (lf 1044926379994873894) (lf 3326247) (lf 3326247))) (node (node (lf 121506572230797) (lf 8265006115321614434320) (lf 121506572230797) (lf 121506572230797)) (node (lf 127008023109831) (lf 1117005965339525198) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639378441600868452) (lf 6124985639985762959368) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3260771))) (node (node (node (lf 13221666949) (lf 1135014318682636312) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174537) (lf 8265123213309972791320) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410953375891) (lf 1004403881905946644) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389615675) (lf 1044912086343712780) (lf 8389615675) (lf 8389615675))) (node (node (lf 1171471) (lf 100066497790006) (lf 1171471) (lf 1171471)) (node (lf 7852204053) (lf 927847081589604392) (lf 7852204053) (lf 7852204053)) (node (lf 14832853149) (lf 1098983323579875366) (lf 14832853149) (lf 14832853149)) (node (lf 8657969249) (lf 97860561813540) (lf 8657969249) (lf 8657969249))) (node (node (lf 14429905047) (lf 1135030262339436640) (lf 14429905047) (lf 14429905047)) (node (lf 1126004372998078634) (lf 112163071852608) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892455) (lf 1044943972181205062) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 828760191998033970) (lf 3440955) (lf 3440955))) (node (node (lf 778263) (lf 8043744265628499492880) (lf 778263) (lf 778263)) (node (lf 7046995977) (lf 107764958093380) (lf 7046995977) (lf 7046995977)) (node (lf 7584194665) (lf 990866690986508296) (lf 7584194665) (lf 7584194665)) (lf 3375481))) (node (node (node (lf 1122313) (lf 981891931620196380) (lf 1122313) (lf 1122313)) (node (lf 1400973) (lf 1134992876326158364) (lf 1400973) (lf 1400973)) (node (lf 16443285653) (lf 1062930883168428052) (lf 16443285653) (lf 16443285653)) (node (lf 68727329366077) (lf 9002758786880050085908) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1187857) (lf 112163072270400) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 1117012562409111592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778331) (lf 1044957721042681906) (lf 778331) (lf 778331)) (node (lf 3318163) (lf 127550328635428) (lf 3318163) (lf 3318163))) (node (node (lf 10805780629) (lf 9297843639466133225488) (lf 10805780629) (lf 10805780629)) (node (lf 516151) (lf 1135012667536048192) (lf 516151) (lf 516151)) (node (lf 9076870068535266164902) (lf 1099000918181838922) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244363) (lf 1098979471933276216) (lf 3244363) (lf 3244363))) (node (node (lf 1318945) (lf 7084252369413516525592) (lf 1318945) (lf 1318945)) (node (lf 8634004080183119200394) (lf 882780300131205128) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16309182643) (lf 801715504489578504) (lf 16309182643) (lf 16309182643)) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 927831143100301328) (lf 1335429) (lf 1335429)) (node (lf 15101075617) (lf 8264961083723387158552) (lf 15101075617) (lf 15101075617)) (node (lf 100949364644899552838074382) (lf 1004384090159480844) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16712130791) (lf 8560181037701221892104) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403029131) (lf 136350381572136) (lf 10403029131) (lf 10403029131)) (node (lf 1581201) (lf 1008918477186793500) (lf 1581201) (lf 1581201)) (node (lf 1794139) (lf 122609103093796) (lf 1794139) (lf 1794139)) (node (lf 1007735) (lf 891794094777925652) (lf 1007735) (lf 1007735))) (node (node (lf 14161207443) (lf 13691543664) (lf 14161207443) (lf 14161207443)) (node (lf 8120639529) (lf 963882482657837110) (lf 8120639529) (lf 8120639529)) (node (lf 1876131) (lf 122610311200828) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 8560090982201348735014) (lf 3490077) (lf 3490077))) (node (node (lf 14698111115) (lf 783705507516235792) (lf 14698111115) (lf 14698111115)) (node (lf 1630403) (lf 1135043459230433400) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 1099005860212703327) (lf 15906726091) (lf 15906726091)) (node (lf 3195229) (lf 1062977062656868412) (lf 3195229) (lf 3195229)))) (node (node (node (lf 4630585349) (lf 837759151089598488) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 981896879154085912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 925713) (lf 1062926485121916940) (lf 925713) (lf 925713)) (node (lf 16712130793) (lf 882782497342259212) (lf 16712130793) (lf 16712130793))) (node (node (lf 10537246859) (lf 107214061568046) (lf 10537246859) (lf 10537246859)) (node (lf 7852204083) (lf 9298275991627431346204) (lf 7852204083) (lf 7852204083)) (node (lf 53332555816989) (lf 801731999512805414) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023615) (lf 801731996492808228) (lf 2023615) (lf 2023615))) (node (node (lf 5838675991) (lf 1135024764781297750) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 112162669199418) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 1044957722250641476) (lf 7852630117) (lf 7852630117)) (node (lf 3359023) (lf 8560181054193896308774) (lf 3359023) (lf 3359023))) (node (node (lf 720662262378037388) (lf 927853683088670736) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 963883583311200390) (lf 981902374027870294) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906676941) (lf 7231790284410349322248) (lf 15906676941) (lf 15906676941)) (lf 3244397))) (node (node (node (lf 4764917767) (lf 878297595318222876) (lf 4764917767) (lf 4764917767)) (node (lf 57728185999397) (lf 9298167903037351002136) (lf 57728185999397) (lf 57728185999397)) (node (lf 2007251) (lf 882786897200971796) (lf 2007251) (lf 2007251)) (node (lf 16980599019) (lf 828743699055018004) (lf 16980599019) (lf 16980599019))) (node (node (lf 3154239495) (lf 864793393975787578) (lf 3154239495) (lf 3154239495)) (node (lf 7852040213) (lf 1135012667535654952) (lf 7852040213) (lf 7852040213)) (node (lf 15101305037) (lf 1004418177033715754) (lf 15101305037) (lf 15101305037)) (node (lf 17249050849) (lf 1044932977064558628) (lf 17249050849) (lf 17249050849))) (node (node (lf 84626873552489231146975240) (lf 138551552344176) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4362575931) (lf 8265069192104676802624) (lf 4362575931) (lf 4362575931)) (node (lf 7986798663) (lf 1098987168514957382) (lf 7986798663) (lf 7986798663)) (node (lf 3408193) (lf 990889780730888242) (lf 3408193) (lf 3408193))) (node (node (lf 1319055) (lf 9298122862643030704144) (lf 1319055) (lf 1319055)) (node (lf 12175256455500754599946) (lf 666607518017028104) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7852679251) (lf 6272640657369000624136) (lf 7852679251) (lf 7852679251)) (lf 3506553))) (node (node (node (lf 2751668233) (lf 107212853608476) (lf 2751668233) (lf 2751668233)) (node (lf 15839084684) (lf 918834390011133980) (lf 15839084684) (lf 15839084684)) (node (lf 12618104422856248573974) (lf 105014500835364) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792889672658288700) (lf 6789203541226405904404) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 9731956877) (lf 963877535526600768) (lf 9731956877) (lf 9731956877)) (node (lf 9076653868811560468630) (lf 136347495825448) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 1004411580903374904) (lf 1827035) (lf 1827035)) (node (lf 3244301) (lf 1044942872669356068) (lf 3244301) (lf 3244301))) (node (node (lf 10805780617) (lf 7600761199080276983824) (lf 10805780617) (lf 10805780617)) (node (lf 1564855) (lf 1008919579919646798) (lf 1564855) (lf 1564855)) (node (lf 8121098345) (lf 1044957723190165586) (lf 8121098345) (lf 8121098345)) (node (lf 3490127) (lf 9002893914660080746552) (lf 3490127) (lf 3490127))) (node (node (lf 6509830173) (lf 8264843990133075312664) (lf 6509830173) (lf 6509830173)) (node (lf 130305886871749) (lf 909832137216704520) (lf 130305886871749) (lf 130305886871749)) (node (lf 13724936103172250681444) (lf 828737102253850632) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3539327)))) (node (node (node (node (lf 1335431) (lf 1008913528579162128) (lf 1335431) (lf 1335431)) (node (lf 319523) (lf 918836588765986840) (lf 319523) (lf 319523)) (node (lf 999912930287337614) (lf 1004403881369075724) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880247) (lf 8560280116893024223240) (lf 16577880247) (lf 16577880247))) (node (node (lf 11476885643) (lf 837765199141748782) (lf 11476885643) (lf 11476885643)) (node (lf 3959840787) (lf 8043708243428550230044) (lf 3959840787) (lf 3959840787)) (node (lf 104576584825608357357895706) (lf 120959097602084) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138689183988937637950) (lf 1044916484390223892) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1220629) (lf 1008919577168183374) (lf 1220629) (lf 1220629)) (node (lf 66524816023577) (lf 8265069186607118663734) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892515) (lf 134155384815676) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 8117396146029278461990) (lf 3490079) (lf 3490079))) (node (node (lf 33537050976269) (lf 7084387473004291375120) (lf 33537050976269) (lf 33537050976269)) (node (lf 1459221259480481796) (lf 9150548944137946316878) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250155) (lf 5460866824533992112136) (lf 16846250155) (lf 16846250155)) (node (lf 3318163) (lf 9002902928456405270596) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 112163273506840) (lf 2483200005) (lf 2483200005)) (node (lf 819750800901554310) (lf 1135019266484961304) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12470512453668972421186) (lf 105013292859412) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 136905641238713) (lf 747674507984289804) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537279629) (lf 1135014320159031342) (lf 10537279629) (lf 10537279629)) (node (lf 3422855189) (lf 1008906378532012072) (lf 3422855189) (lf 3422855189)) (node (lf 1567305453124927516) (lf 122606687060006) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2105473) (lf 891803990382395428) (lf 2105473) (lf 2105473))) (node (node (lf 10268893331) (lf 119857707090010) (lf 10268893331) (lf 10268893331)) (node (lf 32439015923739) (lf 1008908578629353530) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852564517) (lf 1098986069003329604) (lf 7852564517) (lf 7852564517)) (node (lf 3522863) (lf 801734196187250730) (lf 3522863) (lf 3522863))) (node (node (lf 990878240020267148) (lf 1117004867438575632) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 581701) (lf 1135024762163953750) (lf 581701) (lf 581701)) (node (lf 7584211023) (lf 9002677715489687502856) (lf 7584211023) (lf 7584211023)) (lf 3285391))) (node (node (node (lf 11208302727) (lf 864780749122306076) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 837755296490520604) (lf 1400875) (lf 1400875)) (node (lf 1810629) (lf 909808494965243924) (lf 1810629) (lf 1810629)) (node (lf 16846315707) (lf 990873288056274964) (lf 16846315707) (lf 16846315707))) (node (node (lf 11745239183) (lf 963872585778118714) (lf 11745239183) (lf 11745239183)) (node (lf 93694038668630720082395158) (lf 136353133035560) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709890863261) (lf 1062942977796333610) (lf 123709890863261) (lf 123709890863261)) (node (lf 17248821441) (lf 990893079265738788) (lf 17248821441) (lf 17248821441))) (node (node (lf 10330428900450345582600) (lf 7084234350616960499728) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8389107771) (lf 8043744292016778559552) (lf 8389107771) (lf 8389107771)) (node (lf 16577798375) (lf 990902975072010314) (lf 16577798375) (lf 16577798375)) (node (lf 3522881) (lf 9002893911361545863218) (lf 3522881) (lf 3522881))) (node (node (lf 1269903) (lf 9298140877041540218896) (lf 1269903) (lf 1269903)) (node (lf 120410416455883) (lf 122604673597448) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577896691) (lf 7231871349203642138632) (lf 16577896691) (lf 16577896691)) (lf 3375485))) (node (node (node (lf 684626317392527492) (lf 1135014318951071772) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 61026049810447) (lf 837755300114546716) (lf 61026049810447) (lf 61026049810447)) (node (lf 9076798001593970114710) (lf 122607492284452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067180253) (lf 8560090972305744085012) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10805715085) (lf 1008913531800387648) (lf 10805715085) (lf 10805715085)) (node (lf 3825655833) (lf 819750797209681966) (lf 3825655833) (lf 3825655833)) (node (lf 8657838173) (lf 990893079467360312) (lf 8657838173) (lf 8657838173)) (node (lf 3490065) (lf 1044956066809085988) (lf 3490065) (lf 3490065))) (node (node (lf 1269787) (lf 9150287701274697891856) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705601592) (lf 1008923977966157910) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136355080093924) (lf 1099000918718709842) (lf 136355080093924) (lf 136355080093924)) (node (lf 3195219) (lf 8707854095871248138296) (lf 3195219) (lf 3195219))) (node (node (lf 4362346513) (lf 819738698689347608) (lf 4362346513) (lf 4362346513)) (node (lf 130305886871693) (lf 990866691188293640) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104933028069) (lf 8117396129536604045320) (lf 139104933028069) (lf 139104933028069)) (lf 105564055560256))))) (node (node (node (node (node (lf 155653) (lf 783715955024183312) (lf 155653) (lf 155653)) (node (lf 12953329821) (lf 83570400231448) (lf 12953329821) (lf 12953329821)) (node (lf 990904631520952460) (lf 1062924286098661384) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023543) (lf 891787497708158984) (lf 2023543) (lf 2023543))) (node (node (lf 83572548509828) (lf 13691543592) (lf 83572548509828) (lf 83572548509828)) (node (lf 11745452175) (lf 8265006121918684200988) (lf 11745452175) (lf 11745452175)) (node (lf 15101255833) (lf 107764957872164) (lf 15101255833) (lf 15101255833)) (node (lf 1153060609606975724) (lf 7453313349478921994260) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5570207763) (lf 1135014321366990912) (lf 5570207763) (lf 5570207763)) (node (lf 31339772715033) (lf 8265123225404600696878) (lf 31339772715033) (lf 31339772715033)) (node (lf 876645) (lf 1098983324787834936) (lf 876645) (lf 876645)) (node (lf 3326229) (lf 6567806593440074252326) (lf 3326229) (lf 3326229))) (node (node (lf 10537361555) (lf 927820693310341136) (lf 10537361555) (lf 10537361555)) (node (lf 17248559289) (lf 119860458553434) (lf 17248559289) (lf 17248559289)) (node (lf 16644907236) (lf 1062972122370768988) (lf 16644907236) (lf 16644907236)) (node (lf 3490135) (lf 1044942872669356092) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1335443) (lf 1134996725959720976) (lf 1335443) (lf 1335443)) (node (lf 2751766533) (lf 7600923333064909127704) (lf 2751766533) (lf 2751766533)) (node (lf 925775) (lf 945832893937762316) (lf 925775) (lf 925775)) (node (lf 2039929) (lf 666609713080860684) (lf 2039929) (lf 2039929))) (node (node (lf 9887580933094851559428) (lf 927848737299611694) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1089973376620322978) (lf 9298122869240100470812) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956933029675210) (lf 129755190755364) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105535) (lf 9002893894868871446548) (lf 2105535) (lf 2105535))) (node (node (lf 10537312403) (lf 1135020366734786638) (lf 10537312403) (lf 10537312403)) (node (lf 136902151184537) (lf 918839889582620730) (lf 136902151184537) (lf 136902151184537)) (node (lf 1990819) (lf 1004413780731969604) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 909818389160493094) (lf 3309861) (lf 3309861))) (node (node (lf 85837127663781805736280084) (lf 918839886764048400) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 1008919573745631310) (lf 1630279) (lf 1630279)) (node (lf 1639371844329750628) (lf 8117197971152999383048) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3514795) (lf 8707908158857985982556) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 1008913529116033048) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174565) (lf 9298086838244058185752) (lf 31338833174565) (lf 31338833174565)) (node (lf 16309248211) (lf 1004396185324437524) (lf 16309248211) (lf 16309248211)) (node (lf 9445854497302812360888) (lf 7231952416195958210572) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 13758472325) (lf 981884785264377910) (lf 13758472325) (lf 13758472325)) (node (lf 7852236857) (lf 102262098051112) (lf 7852236857) (lf 7852236857)) (node (lf 123709890977949) (lf 1004423674323501094) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658034801) (lf 93462515236900) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429642899) (lf 123158389456992) (lf 14429642899) (lf 14429642899)) (node (lf 102816351084699) (lf 927853686309896256) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443613413) (lf 990900776048754758) (lf 16443613413) (lf 16443613413)) (node (lf 3522871) (lf 990885382684377130) (lf 3522871) (lf 3522871))) (node (node (lf 221207) (lf 927820695592353808) (lf 221207) (lf 221207)) (node (lf 7047012361) (lf 1117015860944175200) (lf 7047012361) (lf 7047012361)) (node (lf 16040911055) (lf 74770817515528) (lf 16040911055) (lf 16040911055)) (lf 3277173))) (node (node (node (lf 13355901063) (lf 963877533110681628) (lf 13355901063) (lf 13355901063)) (node (lf 12550791339) (lf 1008892084880736284) (lf 12550791339) (lf 12550791339)) (node (lf 2007189) (lf 1004423673115541524) (lf 2007189) (lf 2007189)) (node (lf 68727732084845) (lf 6789149498030877360148) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13892706439) (lf 1116994973108994106) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957911) (lf 117655261069352) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053652125) (lf 1004410480989077554) (lf 139103053652125) (lf 139103053652125)) (node (lf 3260675) (lf 111055640952868) (lf 3260675) (lf 3260675))) (node (node (lf 12416393367) (lf 8264825971336519286800) (lf 12416393367) (lf 12416393367)) (node (lf 8389107741) (lf 9150593972437638709312) (lf 8389107741) (lf 8389107741)) (node (lf 16577781959) (lf 1062960569982378058) (lf 16577781959) (lf 16577781959)) (node (lf 3293509) (lf 891813885987225656) (lf 3293509) (lf 3293509))) (node (node (lf 1564815) (lf 1134986279256981520) (lf 1564815) (lf 1564815)) (node (lf 120410416439435) (lf 105012487749640) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577880243) (lf 6789167505832317108232) (lf 16577880243) (lf 16577880243)) (lf 3539325)))) (node (node (node (node (lf 1106053) (lf 864780748316999696) (lf 1106053) (lf 1106053)) (node (lf 15100813465) (lf 783709905562746904) (lf 15100813465) (lf 15100813465)) (node (lf 1062970472097415308) (lf 1099000913752653832) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7986798647) (lf 7305793433487435923464) (lf 7986798647) (lf 7986798647))) (node (node (lf 2885902347) (lf 123156241842216) (lf 2885902347) (lf 2885902347)) (node (lf 1581231) (lf 927853683893977116) (lf 1581231) (lf 1581231)) (node (lf 2039961) (lf 122608834625572) (lf 2039961) (lf 2039961)) (node (lf 1153060609204256988) (lf 8707691946493453205524) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 12013707411) (lf 119860458971226) (lf 12013707411) (lf 12013707411)) (node (lf 4362543129) (lf 8265006136212335362102) (lf 4362543129) (lf 4362543129)) (node (lf 1925349) (lf 122608700391484) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 801731997163995174) (lf 3375389) (lf 3375389))) (node (node (lf 12550627475) (lf 1134986279256391696) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 1135030265090900064) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 1062977062656868447) (lf 7181262891) (lf 7181262891)) (node (lf 3490139) (lf 1044950569250865212) (lf 3490139) (lf 3490139)))) (node (node (node (lf 872488965) (lf 89620398538776) (lf 872488965) (lf 872488965)) (node (lf 30239724216359) (lf 9298023787849274884120) (lf 30239724216359) (lf 30239724216359)) (node (lf 7583948817) (lf 1044940126306500620) (lf 7583948817) (lf 7583948817)) (node (lf 13872496543863466164280) (lf 747674506507878412) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1206980094371930116) (lf 1008901984982138926) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 4094107699) (lf 9298167905236374257692) (lf 4094107699) (lf 4094107699)) (node (lf 9224371956382669815962) (lf 134148203995172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 9003056024455457079316) (lf 2056383) (lf 2056383))) (node (node (lf 702645114753925252) (lf 1008923977362178134) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 136351858475160) (lf 9150449853951027707962) (lf 136351858475160) (lf 136351858475160)) (node (lf 7852597349) (lf 1004423676336767044) (lf 7852597349) (lf 7852597349)) (node (lf 3424553) (lf 1062940778772791334) (lf 3424553) (lf 3424553))) (node (node (lf 88521223348365) (lf 864770300809052176) (lf 88521223348365) (lf 88521223348365)) (node (lf 118211393151111) (lf 1135020364117442638) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980484331) (lf 6567707497755597504520) (lf 16980484331) (lf 16980484331)) (lf 3309923))) (node (node (node (lf 1105927) (lf 89620666974236) (lf 1105927) (lf 1105927)) (node (lf 57728185999399) (lf 9298140881439586730008) (lf 57728185999399) (lf 57728185999399)) (node (lf 8929206034056095482002) (lf 105013293056020) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332411) (lf 1098955282677465100) (lf 8255332411) (lf 8255332411))) (node (node (lf 3154255887) (lf 1116992774085738550) (lf 3154255887) (lf 3154255887)) (node (lf 4093943829) (lf 1008911876090232872) (lf 4093943829) (lf 4093943829)) (node (lf 139103053766861) (lf 1099000915765919782) (lf 139103053766861) (lf 139103053766861)) (node (lf 8657969217) (lf 882803388063301668) (lf 8657969217) (lf 8657969217))) (node (node (lf 7896026202252887867526) (lf 1135030264486920288) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1126004372998078618) (lf 1117004870659801152) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7986815079) (lf 1044957722384859206) (lf 7986815079) (lf 7986815079)) (node (lf 3506491) (lf 7305739413381651562546) (lf 3506491) (lf 3506491))) (node (node (lf 86441664369572614215221262) (lf 8265105194513416765456) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 860169) (lf 122610311200831) (lf 860169) (lf 860169)) (node (lf 8657969261) (lf 1044909887320260616) (lf 8657969261) (lf 8657969261)) (lf 3424633))) (node (node (node (lf 22541666230281) (lf 1008895937198424092) (lf 22541666230281) (lf 22541666230281)) (node (lf 1941675) (lf 918829991964557340) (lf 1941675) (lf 1941675)) (node (lf 1098999269451923604) (lf 1062972117538930708) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 68727329235005) (lf 6789167512429386874900) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1140957193) (lf 112163273834560) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 123152819290152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 105015708975160) (lf 778327) (lf 778327)) (node (lf 3350935) (lf 129749620326436) (lf 3350935) (lf 3350935))) (node (node (lf 101715094446217) (lf 6862891436130552741904) (lf 101715094446217) (lf 101715094446217)) (node (lf 516143) (lf 9298276011418640646208) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 990907373118521426) (lf 1908841) (lf 1908841)) (node (lf 3260747) (lf 7305793459875714990136) (lf 3260747) (lf 3260747))) (node (node (lf 2214830105) (lf 918820096091324440) (lf 2214830105) (lf 2214830105)) (node (lf 8634058123378647646346) (lf 1004410478170505224) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9224480056519836713138) (lf 7231925392399170682888) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 963859940119330832) (lf 1597573) (lf 1597573)) (node (lf 8265006124671490523280) (lf 819738702581776408) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 131405532717255) (lf 76972189581324) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130775) (lf 9002902895471056437256) (lf 16712130775) (lf 16712130775))) (node (node (lf 13624254603) (lf 138549404860456) (lf 13624254603) (lf 13624254603)) (node (lf 12886327440) (lf 112160655933468) (lf 12886327440) (lf 12886327440)) (node (lf 51133398278219) (lf 115461539381284) (lf 51133398278219) (lf 51133398278219)) (node (lf 974959) (lf 909808493555843092) (lf 974959) (lf 974959))) (node (node (lf 12013756563) (lf 136353133387896) (lf 12013756563) (lf 12013756563)) (node (lf 8120639513) (lf 1008918478931623990) (lf 8120639513) (lf 8120639513)) (node (lf 1925351) (lf 127556167467068) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 9002812839971183280166) (lf 3522845) (lf 3522845))) (node (node (lf 14698373275) (lf 9150368766067990708240) (lf 14698373275) (lf 14698373275)) (node (lf 1663171) (lf 8043744299713359953998) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 1099005867393450088) (lf 16040943819) (lf 16040943819)) (node (lf 3244381) (lf 1099005860212703292) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1409392645) (lf 864780748853870616) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360903) (lf 1008918476918358040) (lf 100617059360903) (lf 100617059360903)) (node (lf 7584096273) (lf 1098983321835044876) (lf 7584096273) (lf 7584096273)) (node (lf 16712130745) (lf 990868890009763852) (lf 16712130745) (lf 16712130745))) (node (node (lf 13758472331) (lf 1116988376039227438) (lf 13758472331) (lf 13758472331)) (node (lf 4094058533) (lf 1008901980485435432) (lf 4094058533) (lf 4094058533)) (node (lf 68725718605853) (lf 1004400584578973734) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958079) (lf 828753594659684388) (lf 1958079) (lf 1958079))) (node (node (lf 3691175955) (lf 1135024766928781398) (lf 3691175955) (lf 3691175955)) (node (lf 33539064487979) (lf 1117004870257147962) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693637) (lf 1062957271447494724) (lf 7315693637) (lf 7315693637)) (node (lf 3440943) (lf 8560280133385698639910) (lf 3440943) (lf 3440943))) (node (node (lf 8117288054694580748428) (lf 963882480107700240) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1035941177349128326) (lf 9150566962934502342742) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16980484301) (lf 8117233999950018412552) (lf 16980484301) (lf 16980484301)) (lf 3260781))) (node (node (node (lf 4765048839) (lf 819744752848519196) (lf 4765048839) (lf 4765048839)) (node (lf 57727112224777) (lf 1116976278525575192) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728661) (lf 1004410478975811604) (lf 1728661) (lf 1728661)) (node (lf 16980599003) (lf 81367887282196) (lf 16980599003) (lf 16980599003))) (node (node (lf 5301985295) (lf 878307492936286266) (lf 5301985295) (lf 5301985295)) (node (lf 11363716799950966112276) (lf 113263388508200) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 16980386013) (lf 1004423674591936554) (lf 16980386013) (lf 16980386013)) (node (lf 17249050817) (lf 1098976173398310948) (lf 17249050817) (lf 17249050817))) (node (node (lf 10330428900450345598996) (lf 1135043456478969976) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738222026781) (lf 927847083871420480) (lf 35738222026781) (lf 35738222026781)) (node (lf 7986798631) (lf 1099000917913403462) (lf 7986798631) (lf 7986798631)) (node (lf 3440961) (lf 1044932977064640562) (lf 3440961) (lf 3440961))) (node (node (lf 1564833) (lf 8265123208911926280208) (lf 1564833) (lf 1564833)) (node (lf 12175328513094792527882) (lf 1004384089891045384) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679219) (lf 6567788562548890320904) (lf 7852679219) (lf 7852679219)) (lf 3539321))) (node (node (node (lf 79790579942186610048679940) (lf 1116982328255512604) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1433647) (lf 7084387479601361141788) (lf 1433647) (lf 1433647)) (node (lf 14430134471) (lf 122606686879780) (lf 14430134471) (lf 14430134471)) (node (lf 114852675792889672121417788) (lf 801722101559345172) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 9731956873) (lf 981890282822516800) (lf 9731956873) (lf 9731956873)) (node (lf 1515577) (lf 138546787516456) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 1004413779926663224) (lf 1827031) (lf 1827031)) (node (lf 3260685) (lf 1098986069003108388) (lf 3260685) (lf 3260685))) (node (node (lf 12416458905) (lf 8043483056850111528976) (lf 12416458905) (lf 12416458905)) (node (lf 1564847) (lf 113263388786766) (lf 1564847) (lf 1564847)) (node (lf 66528037642281) (lf 1062964968028889170) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211601) (lf 8560181064089500958776) (lf 3211601) (lf 3211601))) (node (node (lf 2214797329) (lf 702645112269930520) (lf 2214797329) (lf 2214797329)) (node (lf 112713566560397) (lf 1004413776705437704) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104933028083) (lf 7231952413996934955016) (lf 139104933028083) (lf 139104933028083)) (lf 89619861889040)))) (node (node (node (node (lf 1597575) (lf 89619862257680) (lf 1597575) (lf 1597575)) (node (lf 352291) (lf 837753101091291160) (lf 352291) (lf 352291)) (node (lf 1071978770998050958) (lf 76972189777932) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577781975) (lf 9003001974662858768392) (lf 16577781975) (lf 16577781975))) (node (node (lf 13624369291) (lf 864786796906020910) (lf 13624369291) (lf 13624369291)) (node (lf 7718002739) (lf 8265069172313467502620) (lf 7718002739) (lf 7718002739)) (node (lf 121510733439179) (lf 120952655151140) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105595) (lf 1062930883168141332) (lf 2105595) (lf 2105595))) (node (node (lf 1946361877) (lf 1008919579315667022) (lf 1946361877) (lf 1946361877)) (node (lf 66524279021593) (lf 927841586313281590) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990891) (lf 891820491177246788) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 8560118003799113007142) (lf 3522847) (lf 3522847))) (node (node (lf 51129237020685) (lf 7896044212248988041232) (lf 51129237020685) (lf 51129237020685)) (node (lf 15369609413) (lf 9298122896727891165262) (lf 15369609413) (lf 15369609413)) (node (lf 15772246187) (lf 630578717038575624) (lf 15772246187) (lf 15772246187)) (node (lf 3375457) (lf 8560280149878373056580) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630683653) (lf 927848735823216664) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652258) (lf 7896134288639582126104) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12470404365078690807826) (lf 81370236092436) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712114361) (lf 8560036924712169029644) (lf 16712114361) (lf 16712114361))) (node (node (lf 112710479126669) (lf 837769597188259894) (lf 112710479126669) (lf 112710479126669)) (node (lf 7852154917) (lf 1116992771199516712) (lf 7852154917) (lf 7852154917)) (node (lf 1567320846489067548) (lf 1004410480183771174) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 8658067577) (lf 990883183660941348) (lf 8658067577) (lf 8658067577))) (node (node (lf 10268893319) (lf 1117012567442522202) (lf 10268893319) (lf 10268893319)) (node (lf 67623924949035) (lf 9298167921729048674362) (lf 67623924949035) (lf 67623924949035)) (node (lf 6778560549) (lf 1099000917779185732) (lf 6778560549) (lf 6778560549)) (node (lf 3424565) (lf 828755793951522858) (lf 3424565) (lf 3424565))) (node (node (lf 990879889489035404) (lf 1135019265948090384) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 7047012421) (lf 1008926170815397978) (lf 7047012421) (lf 7047012421)) (node (lf 7584210991) (lf 747672307484622856) (lf 7584210991) (lf 7584210991)) (lf 3408241))) (node (node (node (lf 13355786375) (lf 878307490923020316) (lf 13355786375) (lf 13355786375)) (node (lf 32438747488267) (lf 864776894657396764) (lf 32438747488267) (lf 32438747488267)) (node (lf 2007261) (lf 1004413777510744084) (lf 2007261) (lf 2007261)) (node (lf 16846250203) (lf 1044916484390027284) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892722831) (lf 981886984287633466) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407855654) (lf 138552156323880) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103322218653) (lf 860288695843356722) (lf 139103322218653) (lf 139103322218653)) (node (lf 1157563659344150720) (lf 1044936275599491108) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 84122774184073) (lf 918817896531165200) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570860061) (lf 963875880890449984) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257863) (lf 1004423676739420234) (lf 15638257863) (lf 15638257863)) (node (lf 3547567) (lf 9002902918560800620594) (lf 3547567) (lf 3547567))) (node (node (lf 1564827) (lf 1008885488885170192) (lf 1564827) (lf 1564827)) (node (lf 129206509478091) (lf 1004393985495842824) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846332147) (lf 8117315064743311228936) (lf 16846332147) (lf 16846332147)) (lf 3391869))) (node (node (node (lf 684626317392527492) (lf 95668450738216) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11142328850567594852390) (lf 9150422815860589019164) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1843415) (lf 105015708942372) (lf 1843415) (lf 1843415)) (node (lf 141304224719085) (lf 9002812830075578630164) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10805715081) (lf 105564055928896) (lf 10805715081) (lf 10805715081)) (node (lf 8120639543) (lf 8264979110216524578862) (lf 8120639543) (lf 8120639543)) (node (lf 6510321697) (lf 1044940129259290680) (lf 6510321697) (lf 6510321697)) (node (lf 3178773) (lf 1098999263142838308) (lf 3178773) (lf 3178773))) (node (node (lf 3959660571) (lf 9297861653864642740240) (lf 3959660571) (lf 3959660571)) (node (lf 96718788228421268288241696) (lf 117661435297878) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136355080093924) (lf 1044956072647655516) (lf 136355080093924) (lf 136355080093924)) (node (lf 3227987) (lf 9003002001051137835064) (lf 3227987) (lf 3227987))) (node (node (lf 6509830161) (lf 864774695634141208) (lf 6509830161) (lf 6509830161)) (node (lf 130306960629957) (lf 1004423672310235144) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980582645) (lf 8560117987306438590472) (lf 16980582645) (lf 16980582645)) (lf 734170311808974864))))) (node (node (node (node (node (lf 90119) (lf 878297594512916496) (lf 90119) (lf 90119)) (node (lf 15100813469) (lf 1116976278524985368) (lf 15100813469) (lf 15100813469)) (node (lf 1062962225558880396) (lf 1062972116733624328) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121147479) (lf 990866690986704904) (lf 8121147479) (lf 8121147479))) (node (node (lf 1138699) (lf 113260637044776) (lf 1138699) (lf 1138699)) (node (lf 11745419407) (lf 864776897878818844) (lf 11745419407) (lf 11745419407)) (node (lf 16711868569) (lf 107758515421220) (lf 16711868569) (lf 16711868569)) (node (lf 1153060609606975708) (lf 7748461254658811691028) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5570453523) (lf 113263389466702) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136297) (lf 1008901981559586862) (lf 66524279136297) (lf 66524279136297)) (node (lf 942187) (lf 1099000916973879352) (lf 942187) (lf 942187)) (node (lf 3375385) (lf 765703200144965670) (lf 3375385) (lf 3375385))) (node (node (lf 10537361547) (lf 1008885487810969616) (lf 10537361547) (lf 10537361547)) (node (lf 1153027620231119008) (lf 1135026966556016730) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925227) (lf 1098999263142862940) (lf 1925227) (lf 1925227)) (node (lf 3359067) (lf 1098986069003108412) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597587) (lf 1135014318145765392) (lf 1597587) (lf 1597587)) (node (lf 6778331173) (lf 8265006119719660945432) (lf 6778331173) (lf 6778331173)) (node (lf 647185) (lf 1004418175020449804) (lf 647185) (lf 647185)) (node (lf 66528306077753) (lf 6789068428839538032652) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1206973497100812292) (lf 963865988708352046) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1089971177395601554) (lf 8265123215508996046876) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8191345281055680184474) (lf 129749620613156) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056439) (lf 8560181044298291658772) (lf 2056439) (lf 2056439))) (node (node (lf 10537345173) (lf 1135020368882270286) (lf 10537345173) (lf 10537345173)) (node (lf 105565532897432) (lf 7600923351756606799930) (lf 105565532897432) (lf 105565532897432)) (node (lf 8929278100447367282850) (lf 945863680263340100) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326245) (lf 945847186716327974) (lf 3326245) (lf 3326245))) (node (node (lf 85837127663781805736280076) (lf 7896071233846752313360) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5839118407) (lf 9150593980134220103758) (lf 5839118407) (lf 5839118407)) (node (lf 1639378441600868458) (lf 8559919828922833928200) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3162467) (lf 9003056064037875679324) (lf 3162467) (lf 3162467)))) (node (node (node (lf 10000375941) (lf 89620399128600) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 8043744270026546003992) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698569875) (lf 860285395295158292) (lf 14698569875) (lf 14698569875)) (node (lf 2056315) (lf 8117396131735627300876) (lf 2056315) (lf 2056315))) (node (node (lf 13758603405) (lf 1008906383028650038) (lf 13758603405) (lf 13758603405)) (node (lf 3825508373) (lf 1135009369000722472) (lf 3825508373) (lf 3825508373)) (node (lf 14832853197) (lf 1044957720237375526) (lf 14832853197) (lf 14832853197)) (node (lf 8658034785) (lf 1044928579017981988) (lf 8658034785) (lf 8658034785))) (node (node (lf 12282159239) (lf 1117015863829921888) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109979) (lf 963882483328925760) (lf 138001260109979) (lf 138001260109979)) (node (lf 15906676933) (lf 1004423676470984774) (lf 15906676933) (lf 15906676933)) (node (lf 3359035) (lf 1044928579018129450) (lf 3359035) (lf 3359035))) (node (node (lf 221199) (lf 9150512881256066826256) (lf 221199) (lf 221199)) (node (lf 860229) (lf 1135030259722092640) (lf 860229) (lf 860229)) (node (lf 16040714415) (lf 882780298319003656) (lf 16040714415) (lf 16040714415)) (lf 3309941))) (node (node (node (lf 13356032135) (lf 981870486713819164) (lf 13356032135) (lf 13356032135)) (node (lf 11745452171) (lf 85769423487004) (lf 11745452171) (lf 11745452171)) (node (lf 16443482309) (lf 1044916484390510612) (lf 16443482309) (lf 16443482309)) (node (lf 70926889558125) (lf 747678906030800916) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 13892968591) (lf 1135009371618508858) (lf 13892968591) (lf 13892968591)) (node (lf 101717107859607) (lf 1008926169741606952) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 1004411580500721714) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 115454224334884) (lf 3285391) (lf 3285391))) (node (node (lf 88520954912905) (lf 684626315713904656) (lf 88520954912905) (lf 88520954912905)) (node (lf 532543) (lf 9298167925027583557696) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 1062972121162809418) (lf 16577781927) (lf 16577781927)) (node (lf 3342661) (lf 990893079265771576) (lf 3342661) (lf 3342661))) (node (node (lf 1826959) (lf 9298275985030361579536) (lf 1826959) (lf 1826959)) (node (lf 8634058124478226456770) (lf 122604673794056) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846315731) (lf 765686707470549000) (lf 16846315731) (lf 16846315731)) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 878307490117713936) (lf 1138821) (lf 1138821)) (node (lf 12953329809) (lf 7084369463003828371480) (lf 12953329809) (lf 12953329809)) (node (lf 1695823) (lf 860268902083624972) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 8560172030501967134728) (lf 7986667575) (lf 7986667575))) (node (node (lf 5033517067) (lf 123158389325864) (lf 5033517067) (lf 5033517067)) (node (lf 1433745) (lf 963882480913006620) (lf 1433745) (lf 1433745)) (node (lf 16711950489) (lf 111063492804644) (lf 16711950489) (lf 16711950489)) (node (lf 1056887) (lf 9002839851673342902292) (lf 1056887) (lf 1056887))) (node (node (lf 14161191059) (lf 123158993854560) (lf 14161191059) (lf 14161191059)) (node (lf 8120705081) (lf 864791191529979958) (lf 8120705081) (lf 8120705081)) (node (lf 1990885) (lf 122608834625596) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 7231925408891845099558) (lf 3391773) (lf 3391773))) (node (node (lf 14698111123) (lf 918829991159250960) (lf 14698111123) (lf 14698111123)) (node (lf 680003) (lf 136353133035632) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 1062977070374420584) (lf 16040960235) (lf 16040960235)) (node (lf 3539291) (lf 1044956066809086012) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1409359877) (lf 783715955561054232) (lf 1409359877) (lf 1409359877)) (node (lf 25841275035655) (lf 927853683625541656) (lf 25841275035655) (lf 25841275035655)) (node (lf 925793) (lf 1044912086343999500) (lf 925793) (lf 925793)) (node (lf 13872528070710259417144) (lf 828739301008506892) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 86321394720907) (lf 1008913530592428078) (lf 86321394720907) (lf 86321394720907)) (node (lf 3825623077) (lf 1116978477548830748) (lf 3825623077) (lf 3825623077)) (node (lf 1810525) (lf 134155384815652) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 9003074038853966594068) (lf 2023663) (lf 2023663))) (node (node (lf 1237015) (lf 117658683834454) (lf 1237015) (lf 1237015)) (node (lf 1116998273120780440) (lf 9298023806540972556346) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7047258181) (lf 1044942878508122180) (lf 7047258181) (lf 7047258181)) (node (lf 3162411) (lf 1098969576328626214) (lf 3162411) (lf 3162411))) (node (node (lf 121506840682637) (lf 9150449830861283524624) (lf 121506840682637) (lf 121506840682637)) (node (lf 127007486173319) (lf 9298276019115222040654) (lf 127007486173319) (lf 127007486173319)) (node (lf 15906726093) (lf 6789068426640514777096) (lf 15906726093) (lf 15906726093)) (lf 3342691))) (node (node (node (lf 2617319431) (lf 107212853018652) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241161) (lf 1008889886931681304) (lf 57727112241161) (lf 57727112241161)) (node (lf 1810643) (lf 122605479100436) (lf 1810643) (lf 1810643)) (node (lf 8255135803) (lf 8560280119092047478796) (lf 8255135803) (lf 8255135803))) (node (node (lf 5301739535) (lf 1135007172595253302) (lf 5301739535) (lf 5301739535)) (node (lf 7852236837) (lf 105560632983592) (lf 7852236837) (lf 7852236837)) (node (lf 121510733389981) (lf 1004403883382341674) (lf 121510733389981) (lf 121510733389981)) (node (lf 8657838145) (lf 891810587452260388) (lf 8657838145) (lf 8657838145))) (node (node (lf 1253401) (lf 136352529055856) (lf 1253401) (lf 1253401)) (node (lf 1126004372998013082) (lf 1135019269169315904) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7047274567) (lf 1062958370959122502) (lf 7047274567) (lf 7047274567)) (node (lf 3350935) (lf 8560118010396182773810) (lf 3350935) (lf 3350935))) (node (node (lf 1319067) (lf 963849492611383312) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 127556167467103) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323242088) (lf 1062924286098178056) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3449251))) (node (node (node (lf 1677860873) (lf 1008913529384468508) (lf 1677860873) (lf 1677860873)) (node (lf 15906201741) (lf 8264925057125391384604) (lf 15906201741) (lf 15906201741)) (node (lf 65426780905495) (lf 1098959680724262932) (lf 65426780905495) (lf 65426780905495)) (node (lf 68726792364093) (lf 765693304540315668) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2214731789) (lf 927847087293972544) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925142) (lf 1117015860944044072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 122607895019576) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 134148203708452) (lf 3293449) (lf 3293449))) (node (node (lf 10268876937) (lf 7084252365015470014480) (lf 10268876937) (lf 10268876937)) (node (lf 1581247) (lf 963883583645859918) (lf 1581247) (lf 1581247)) (node (lf 62129454243881) (lf 1004423677276291154) (lf 62129454243881) (lf 62129454243881)) (node (lf 3293515) (lf 8560172056890246201400) (lf 3293515) (lf 3293515))) (node (node (lf 2214830097) (lf 7600761203478323494936) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 891817738707189768) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007157) (lf 8560090965708674318344) (lf 2007157) (lf 2007157)) (lf 3473791)))) (node (node (node (node (lf 1138823) (lf 981874338628845584) (lf 1138823) (lf 1138823)) (node (lf 1335331) (lf 9150404799263056248856) (lf 1335331) (lf 1335331)) (node (lf 113813078204559) (lf 122604942032908) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130743) (lf 8560199052099731406856) (lf 16712130743) (lf 16712130743))) (node (node (lf 11476787339) (lf 819750800632234030) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 1117004868243882012) (lf 1466419) (lf 1466419)) (node (lf 51133398278171) (lf 115455096930340) (lf 51133398278171) (lf 51133398278171)) (node (lf 974943) (lf 945837291111677972) (lf 974943) (lf 974943))) (node (node (lf 14161240211) (lf 138552156643452) (lf 14161240211) (lf 14161240211)) (node (lf 35737953443865) (lf 112162400763958) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990887) (lf 127558314950716) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 828753594928267302) (lf 3359007) (lf 3359007))) (node (node (lf 8043618171440365453450) (lf 8264961079325340647440) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 8265105228598277226574) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 1099008059235991647) (lf 16040943787) (lf 16040943787)) (node (lf 3277149) (lf 1099008059235991612) (lf 3277149) (lf 3277149)))) (node (node (node (lf 2483134469) (lf 878307490654584856) (lf 2483134469) (lf 2483134469)) (node (lf 127005875364007) (lf 112160387498008) (lf 127005875364007) (lf 127005875364007)) (node (lf 1513271053890732048) (lf 1098955282677751820) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 17249018101) (lf 1044912086343516172) (lf 17249018101) (lf 17249018101))) (node (node (lf 86321394720901) (lf 1116999921649516590) (lf 86321394720901) (lf 86321394720901)) (node (lf 4094058517) (lf 864791188308672552) (lf 4094058517) (lf 4094058517)) (node (lf 68725987057693) (lf 1004403883113906214) (lf 68725987057693) (lf 68725987057693)) (node (lf 1827007) (lf 91263491948580) (lf 1827007) (lf 1827007))) (node (node (lf 3691175943) (lf 1008926174237950042) (lf 3691175943) (lf 3691175943)) (node (lf 33539064422427) (lf 7896134307331279798330) (lf 33539064422427) (lf 33539064422427)) (node (lf 7315693605) (lf 1062972120760156228) (lf 7315693605) (lf 7315693605)) (node (lf 3457327) (lf 8707908129171172032550) (lf 3457327) (lf 3457327))) (node (node (lf 990879889489084564) (lf 1008918476381487120) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1035945575395639430) (lf 9298140915524447191126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1135037413930598604) (lf 8559955857719852957704) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3309933))) (node (node (node (lf 9597689991) (lf 878301993364799516) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999369) (lf 1134990677303492632) (lf 57728185999369) (lf 57728185999369)) (node (lf 16443400389) (lf 891794096455729172) (lf 16443400389) (lf 16443400389)) (node (lf 16980598971) (lf 882786895388770324) (lf 16980598971) (lf 16980598971))) (node (node (lf 9731956875) (lf 112162669617210) (lf 9731956875) (lf 9731956875)) (node (lf 1499191) (lf 123158993305640) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 1044940128319766570) (lf 15101304989) (lf 15101304989)) (node (lf 17249018081) (lf 101159096746020) (lf 17249018081) (lf 17249018081))) (node (node (lf 10330428896601853558792) (lf 1135043458626453624) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723839311931) (lf 9150512907644345892928) (lf 68723839311931) (lf 68723839311931)) (node (lf 6912794663) (lf 945866978798223434) (lf 6912794663) (lf 6912794663)) (node (lf 3473729) (lf 1062947375842558002) (lf 3473729) (lf 3473729))) (node (node (lf 1826977) (lf 981863891120898064) (lf 1826977) (lf 1826977)) (node (lf 12175328519691862294538) (lf 105012487553032) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7986896947) (lf 6789149491433807593480) (lf 7986896947) (lf 7986896947)) (lf 3187075))) (node (node (node (lf 84122371432583) (lf 1116999920441557020) (lf 84122371432583) (lf 84122371432583)) (node (lf 25841409253391) (lf 918836589034422300) (lf 25841409253391) (lf 25841409253391)) (node (lf 16577650887) (lf 122606955348004) (lf 16577650887) (lf 16577650887)) (node (lf 114852675792886373586534460) (lf 7231925398996240449556) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 88520417976457) (lf 981891934036115520) (lf 88520417976457) (lf 88520417976457)) (node (lf 4362543159) (lf 1135043453861691432) (lf 4362543159) (lf 4362543159)) (node (lf 1827023) (lf 945857083193573432) (lf 1827023) (lf 1827023)) (node (lf 3293453) (lf 1044943972181000228) (lf 3293453) (lf 3293453))) (node (node (lf 12416393353) (lf 8264843985735028801552) (lf 12416393353) (lf 12416393353)) (node (lf 1581121) (lf 1117005970976735310) (lf 1581121) (lf 1581121)) (node (lf 7584161833) (lf 1062972121699680338) (lf 7584161833) (lf 7584161833)) (node (lf 3260753) (lf 9002902921859335503928) (lf 3260753) (lf 3260753))) (node (node (lf 4362346521) (lf 9150287705672744402968) (lf 4362346521) (lf 4362346521)) (node (lf 130306960629963) (lf 945830694914506760) (lf 130306960629963) (lf 130306960629963)) (node (lf 16712114419) (lf 7305739390291907379208) (lf 16712114419) (lf 16712114419)) (lf 89620667195420)))) (node (node (node (node (lf 1204363) (lf 107212048302096) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 9150422813661565763608) (lf 1368227) (lf 1368227)) (node (lf 1071978770998018190) (lf 882782499154460684) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577781943) (lf 8707908112678497615880) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624500363) (lf 878307492130979886) (lf 13624500363) (lf 13624500363)) (node (lf 102816619585683) (lf 927827292662120476) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139083) (lf 122610311200804) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105591) (lf 1098959680723976212) (lf 2105591) (lf 2105591))) (node (node (lf 1677893637) (lf 113260637323342) (lf 1677893637) (lf 1677893637)) (node (lf 106115288719513) (lf 963870383332311094) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925315) (lf 891820484734795844) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 8707691956389057855526) (lf 3178789) (lf 3178789))) (node (node (lf 51131384569877) (lf 8264979093723850162192) (lf 51131384569877) (lf 51131384569877)) (node (lf 13758931077) (lf 8265123242996786741326) (lf 13758931077) (lf 13758931077)) (node (lf 9224444023324234301610) (lf 6789032397843495747592) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408225) (lf 9003056050843736145988) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630814725) (lf 963859940656201752) (lf 4630814725) (lf 4630814725)) (node (lf 1035923583015338118) (lf 8265069170114444247064) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12470512451469747699730) (lf 122605478903828) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 17249018089) (lf 765688906493804556) (lf 17249018089) (lf 17249018089))) (node (node (lf 13758505101) (lf 864791194952532022) (lf 13758505101) (lf 13758505101)) (node (lf 7852154901) (lf 864793387331960872) (lf 7852154901) (lf 7852154901)) (node (lf 15101305051) (lf 1004411579695415334) (lf 15101305051) (lf 15101305051)) (node (lf 8658067569) (lf 1044926379994693668) (lf 8658067569) (lf 8658067569))) (node (node (lf 12282175639) (lf 1135026963804553306) (lf 12282175639) (lf 12282175639)) (node (lf 67623924883483) (lf 1116994970223247418) (lf 67623924883483) (lf 67623924883483)) (node (lf 15906709733) (lf 1004413780866187334) (lf 15906709733) (lf 15906709733)) (node (lf 3359031) (lf 7231952432688632627242) (lf 3359031) (lf 3359031))) (node (node (lf 270359) (lf 7896134284241535614992) (lf 270359) (lf 270359)) (node (lf 4765294601) (lf 9150593986731289870426) (lf 4765294601) (lf 4765294601)) (node (lf 7449927727) (lf 765686706262540296) (lf 7449927727) (lf 7449927727)) (lf 3457393))) (node (node (node (lf 11208351879) (lf 112161126055964) (lf 11208351879) (lf 11208351879)) (node (lf 58827831894059) (lf 112160655343644) (lf 58827831894059) (lf 58827831894059)) (node (lf 1810581) (lf 945837291984273428) (lf 1810581) (lf 1810581)) (node (lf 16846119099) (lf 1062930883167944724) (lf 16846119099) (lf 16846119099))) (node (node (lf 11745222795) (lf 1008908582051905594) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 1008919572671741992) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353229) (lf 1004403883919212594) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 1062950674377408548) (lf 3162371) (lf 3162371))) (node (node (lf 101715094462613) (lf 7600743184681767469072) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575901) (lf 8265123235300205346880) (lf 4362575901) (lf 4362575901)) (node (lf 15638257831) (lf 1044946177043005514) (lf 15638257831) (lf 15638257831)) (node (lf 3178821) (lf 9003001997752602951730) (lf 3178821) (lf 3178821))) (node (node (lf 1826971) (lf 9150593946049359642640) (lf 1826971) (lf 1826971)) (node (lf 113813212455051) (lf 1004396184519131144) (lf 113813212455051) (lf 113813212455051)) (node (lf 16443662547) (lf 8560036922513145774088) (lf 16443662547) (lf 16443662547)) (lf 3416479))) (node (node (node (lf 79174032212100) (lf 100066497314856) (lf 79174032212100) (lf 79174032212100)) (node (lf 11142328850567594852366) (lf 9297996768450533867548) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 2040023) (lf 122607894986788) (lf 2040023) (lf 2040023)) (node (lf 141304224653533) (lf 828743699323617300) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 720655664502898824) (lf 107215269527616) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953558569) (lf 1008918478394753070) (lf 35737953558569) (lf 35737953558569)) (node (lf 12987084341976450695200) (lf 1044936275599810616) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3227925) (lf 1062977062656868388) (lf 3227925) (lf 3227925))) (node (node (lf 6107144219) (lf 783705503087001616) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705601568) (lf 1117010369023246422) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638249700) (lf 1044956066809110620) (lf 15638249700) (lf 15638249700)) (node (lf 3277139) (lf 8707908139066776682552) (lf 3277139) (lf 3277139))) (node (node (lf 6510092321) (lf 112160386908184) (lf 6510092321) (lf 6510092321)) (node (lf 121509793800333) (lf 1044940126038065160) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712114405) (lf 8707691939896383438856) (lf 16712114405) (lf 16712114405)) (lf 734172510832263184))))) (node (node (node (node (node (lf 155659) (lf 819744752043212816) (lf 155659) (lf 155659)) (node (lf 10805780625) (lf 918829991696121880) (lf 10805780625) (lf 10805780625)) (node (lf 1062970472097464460) (lf 1098983321566609416) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8121147447) (lf 1044909887320457224) (lf 8121147447) (lf 8121147447))) (node (node (lf 2885787659) (lf 117658683621416) (lf 2885787659) (lf 2885787659)) (node (lf 16040452263) (lf 9150449837458353291292) (lf 16040452263) (lf 16040452263)) (node (lf 2040033) (lf 122608700391460) (lf 2040033) (lf 2040033)) (node (lf 1153060609606910172) (lf 8117396136133673811988) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10134659219) (lf 117661435715670) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136281) (lf 9298167915131978907694) (lf 66524279136281) (lf 66524279136281)) (node (lf 106994141370981130044981282) (lf 107764957872188) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424537) (lf 7453250308979743342630) (lf 3424537) (lf 3424537))) (node (node (lf 12550643867) (lf 79172353720336) (lf 12550643867) (lf 12550643867)) (node (lf 565315) (lf 123158993436768) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 1099000919389798492) (lf 7315742795) (lf 7315742795)) (node (lf 3391835) (lf 1044943972181000252) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7158066364012550996100) (lf 734172511369134104) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348921001831055364) (lf 864774698855563288) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7584096335) (lf 990868890211549196) (lf 7584096335) (lf 7584096335)) (node (lf 113643749955258445950943288) (lf 666609714691473420) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1206980094371930122) (lf 963877534318641198) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1089973376418857106) (lf 981870488190664732) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956933029675162) (lf 129757338239012) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056431) (lf 9002902902068126203924) (lf 2056431) (lf 2056431))) (node (node (lf 10268876933) (lf 981902377450422358) (lf 10268876933) (lf 10268876933)) (node (lf 136352328261814) (lf 8265006138411358617658) (lf 136352328261814) (lf 136352328261814)) (node (lf 1876069) (lf 1004418178778546244) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 990883183661121574) (lf 3162407) (lf 3162407))) (node (node (lf 86322065875085) (lf 8043645186436697161744) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687883271) (lf 9298167932724164952142) (lf 56630687883271) (lf 56630687883271)) (node (lf 1639378441399517284) (lf 666607514057605128) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3228003) (lf 9003074085033454960744) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13221601413) (lf 1116999920173121560) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241189) (lf 9298122867041077215256) (lf 57727112241189) (lf 57727112241189)) (node (lf 16309182611) (lf 1004400583371014164) (lf 16309182611) (lf 16309182611)) (node (lf 8389615707) (lf 8560117989505461846028) (lf 8389615707) (lf 8389615707))) (node (node (lf 7526974222789667537028) (lf 1008913531129298998) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7852204069) (lf 112163071459368) (lf 7852204069) (lf 7852204069)) (node (lf 16980353243) (lf 1062972118746890278) (lf 16980353243) (lf 16980353243)) (node (lf 8658034753) (lf 828760191729549348) (lf 8658034753) (lf 8658034753))) (node (node (lf 14429642887) (lf 1117015865977405536) (lf 14429642887) (lf 14429642887)) (node (lf 855786745484361882) (lf 1008918479602712640) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443547845) (lf 1044943978019749958) (lf 16443547845) (lf 16443547845)) (node (lf 3391803) (lf 1098971775351881770) (lf 3391803) (lf 3391803))) (node (node (lf 188431) (lf 9298086833846011674640) (lf 188431) (lf 188431)) (node (lf 565257) (lf 1135043453861691504) (lf 565257) (lf 565257)) (node (lf 1076488969238724782) (lf 891787497707962376) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 981874339434151964) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8633913991695749628042) (lf 1116978477548240924) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443482261) (lf 1044957719029415956) (lf 16443482261) (lf 16443482261)) (node (lf 68727329366109) (lf 8560036929110215540756) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7600842263877932630150) (lf 1135014320964337722) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669479) (lf 119854284357672) (lf 135802102669479) (lf 135802102669479)) (node (lf 794719) (lf 1004423675128807474) (lf 794719) (lf 794719)) (node (lf 3293443) (lf 120952453562404) (lf 3293443) (lf 3293443))) (node (node (lf 101715631349909) (lf 9150269686876188377104) (lf 101715631349909) (lf 101715631349909)) (node (lf 516155) (lf 1116998268758130752) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 1098989367538212938) (lf 15503777959) (lf 15503777959)) (node (lf 3162443) (lf 1044936275599523896) (lf 3162443) (lf 3162443))) (node (node (lf 8191210140627507527822) (lf 6862891440528599253016) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8043708269824413548682) (lf 882810539452432392) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846315699) (lf 8560054936911655288840) (lf 16846315699) (lf 16846315699)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 112161125957648) (lf 1204357) (lf 1204357)) (node (lf 15100813457) (lf 918834389742698520) (lf 15100813457) (lf 15100813457)) (node (lf 5302214727) (lf 666609717040283660) (lf 5302214727) (lf 5302214727)) (node (lf 16712130803) (lf 9002893888271801679880) (lf 16712130803) (lf 16712130803))) (node (node (lf 9597722763) (lf 10939662376) (lf 9597722763) (lf 9597722763)) (node (lf 12953444497) (lf 981896879422521372) (lf 12953444497) (lf 12953444497)) (node (lf 136354475983000) (lf 111057050353700) (lf 136354475983000) (lf 136354475983000)) (node (lf 1056863) (lf 882786895388966932) (lf 1056863) (lf 1056863))) (node (node (lf 12013723795) (lf 123158994116704) (lf 12013723795) (lf 12013723795)) (node (lf 3825541145) (lf 9150449851752004452406) (lf 3825541145) (lf 3825541145)) (node (lf 1876163) (lf 122609103093820) (lf 1876163) (lf 1876163)) (node (lf 3440925) (lf 7453286337776762372134) (lf 3440925) (lf 3440925))) (node (node (lf 12550627467) (lf 8264925050528321617936) (lf 12550627467) (lf 12550627467)) (node (lf 1614019) (lf 138552156323952) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 1099005865245966440) (lf 16846266603) (lf 16846266603)) (node (lf 3178845) (lf 1098999263142838332) (lf 3178845) (lf 3178845)))) (node (node (node (lf 2483101701) (lf 878297595049787416) (lf 2483101701) (lf 2483101701)) (node (lf 56628540203047) (lf 963882480644571160) (lf 56628540203047) (lf 56628540203047)) (node (lf 794641) (lf 1044957718492545036) (lf 794641) (lf 794641)) (node (lf 13872528070710125199416) (lf 76969840771084) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 9731940491) (lf 95668451278894) (lf 9731940491) (lf 9731940491)) (node (lf 3825623061) (lf 1134992876326748188) (lf 3825623061) (lf 3825623061)) (node (lf 68725987057755) (lf 860285396503117862) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023647) (lf 765703198936973348) (lf 2023647) (lf 2023647))) (node (node (lf 3691192343) (lf 1117010368419266646) (lf 3691192343) (lf 3691192343)) (node (lf 136352328261784) (lf 1008918479200059450) (lf 136352328261784) (lf 136352328261784)) (node (lf 7047258149) (lf 1044942872669577284) (lf 7047258149) (lf 7047258149)) (node (lf 3309867) (lf 8560172046994641551398) (lf 3309867) (lf 3309867))) (node (node (lf 121506572181645) (lf 9298023783451228373008) (lf 121506572181645) (lf 121506572181645)) (node (lf 1035945575865442498) (lf 8265123247394833252438) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16980484325) (lf 666607515668217864) (lf 16980484325) (lf 16980484325)) (lf 3178861))) (node (node (node (lf 4764803079) (lf 783715955829489692) (lf 4764803079) (lf 4764803079)) (node (lf 31338833158153) (lf 9150593950447406153752) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728709) (lf 882810540257738772) (lf 1728709) (lf 1728709)) (node (lf 16980599027) (lf 801722100888141844) (lf 16980599027) (lf 16980599027))) (node (node (lf 3154239499) (lf 1135014320695902262) (lf 3154239499) (lf 3154239499)) (node (lf 7852236821) (lf 1116998268757737512) (lf 7852236821) (lf 7852236821)) (node (lf 139103053766813) (lf 1004411579963850794) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050873) (lf 990889780730806308) (lf 17249050873) (lf 17249050873))) (node (node (lf 31337759285257) (lf 138549404860528) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227823600260169882) (lf 7896134310629814681664) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274535) (lf 1062972120894373958) (lf 7047274535) (lf 7047274535)) (node (lf 3375425) (lf 9002839868166017318962) (lf 3375425) (lf 3375425))) (node (node (lf 1319063) (lf 9150548910053085855760) (lf 1319063) (lf 1319063)) (node (lf 12175328519692063694914) (lf 860268901815189512) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1990771) (lf 1098953083654012936) (lf 1990771) (lf 1990771)) (lf 3473785))) (node (node (node (lf 2751602697) (lf 89620667564060) (lf 2751602697) (lf 2751602697)) (node (lf 1941645) (lf 7084369465202851627036) (lf 1941645) (lf 1941645)) (node (lf 12618104422856248672278) (lf 1099000914557960212) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852675792889672658419772) (lf 9002776801278559600660) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10035172900632860393480) (lf 927848738507571264) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651826838) (lf 1135030259721961512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843423) (lf 1004410481391730744) (lf 1843423) (lf 1843423)) (node (lf 3178765) (lf 891820483057057828) (lf 3178765) (lf 3178765))) (node (node (lf 12416393365) (lf 918820095554453520) (lf 12416393365) (lf 12416393365)) (node (lf 1564859) (lf 981897982155374670) (lf 1564859) (lf 1564859)) (node (lf 62129454227497) (lf 1044950569250971730) (lf 62129454227497) (lf 62129454227497)) (node (lf 3342667) (lf 8707746009480191049784) (lf 3342667) (lf 3342667))) (node (node (lf 4362346525) (lf 8043483061248158040088) (lf 4362346525) (lf 4362346525)) (node (lf 121509793849541) (lf 1004411577682149384) (lf 121509793849541) (lf 121509793849541)) (node (lf 8389599349) (lf 9002812823478508863496) (lf 8389599349) (lf 8389599349)) (lf 3506559)))) (node (node (node (node (lf 1204359) (lf 1008895936393117712) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 7084387477402337886232) (lf 303139) (lf 303139)) (node (lf 1071978770998051014) (lf 1004393985764278284) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880279) (lf 8560235080896750436360) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624270987) (lf 878301994572759086) (lf 13624270987) (lf 13624270987)) (node (lf 3959873587) (lf 1135019266753396764) (lf 3959873587) (lf 3959873587)) (node (lf 67626072694811) (lf 122609640030244) (lf 67626072694811) (lf 67626072694811)) (node (lf 909407) (lf 990873288056471572) (lf 909407) (lf 909407))) (node (node (lf 14161436819) (lf 138552156905596) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023593) (lf 1117004869988712502) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892547) (lf 129757338239036) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 7231952430489609371686) (lf 3440927) (lf 3440927))) (node (node (lf 1286173) (lf 819734304535265296) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 963883577471844430) (lf 1613893) (lf 1613893)) (node (lf 16846250187) (lf 1099008066416705644) (lf 16846250187) (lf 16846250187)) (node (lf 3293533) (lf 8560181070686570725444) (lf 3293533) (lf 3293533)))) (node (node (node (lf 4630618117) (lf 112161126023192) (lf 4630618117) (lf 4630618117)) (node (lf 127005338427527) (lf 1117004867975446552) (lf 127005338427527) (lf 127005338427527)) (node (lf 63227757748243) (lf 1099000914021089292) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712114409) (lf 6789149493632830849036) (lf 16712114409) (lf 16712114409))) (node (node (lf 9731940485) (lf 1135002774548742190) (lf 9731940485) (lf 9731940485)) (node (lf 7852236851) (lf 927841584031383592) (lf 7852236851) (lf 7852236851)) (node (lf 1567320846489067610) (lf 105014501015590) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 9445859000902036996286) (lf 882796790993436708) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5838921751) (lf 1008926176385433690) (lf 5838921751) (lf 5838921751)) (node (lf 67624059232299) (lf 9298140900131284402234) (lf 67624059232299) (lf 67624059232299)) (node (lf 7852564549) (lf 1098986074036666436) (lf 7852564549) (lf 7852564549)) (node (lf 3506479) (lf 9003056034351061729318) (lf 3506479) (lf 3506479))) (node (node (lf 990879889489084556) (lf 112159850627088) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8486466157489704943750) (lf 1008923971792142422) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 8707529810309797806088) (lf 1957999) (lf 1957999)) (lf 3342701))) (node (node (node (lf 10134560903) (lf 837759151358033948) (lf 10134560903) (lf 10134560903)) (node (lf 10920940896786378440712) (lf 9298275989428408090648) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16443400341) (lf 1004411578487455764) (lf 16443400341) (lf 16443400341)) (node (lf 16846315739) (lf 891794094777729044) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731956871) (lf 927843788759089210) (lf 9731956871) (lf 9731956871)) (node (lf 65424633258023) (lf 13691125800) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103322218701) (lf 1044957720505810986) (lf 139103322218701) (lf 139103322218701)) (node (lf 17249018049) (lf 882806686598234148) (lf 17249018049) (lf 17249018049))) (node (node (lf 10330428900450345598984) (lf 5756068777307456864272) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4094124061) (lf 9298086860234290741312) (lf 4094124061) (lf 4094124061)) (node (lf 16040927463) (lf 1004418179181199434) (lf 16040927463) (lf 16040927463)) (node (lf 3506497) (lf 1098976173398392882) (lf 3506497) (lf 3506497))) (node (node (lf 1269911) (lf 9150566924451595370512) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385788735498) (lf 74773166325768) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7718199347) (lf 747672308961034248) (lf 7718199347) (lf 7718199347)) (lf 3219847))) (node (node (node (lf 84122371432581) (lf 1134996726765027356) (lf 84122371432581) (lf 84122371432581)) (node (lf 61026049810471) (lf 8264979100320919928860) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430036119) (lf 105015306240036) (lf 14430036119) (lf 14430036119)) (node (lf 139105067245805) (lf 7305712375291212873748) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 9731940489) (lf 1008911880586788928) (lf 9731940489) (lf 9731940489)) (node (lf 3825655849) (lf 8264961095818015064110) (lf 3825655849) (lf 3825655849)) (node (lf 1843297) (lf 1004418177973239864) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 1098987168514752548) (lf 3326221) (lf 3326221))) (node (node (lf 6789122479188201341064) (lf 702640714223419408) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11806208975238779568160) (lf 981902380201885782) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8121032745) (lf 1098993765584724050) (lf 8121032745) (lf 8121032745)) (node (lf 3162451) (lf 8560280143281303289912) (lf 3162451) (lf 3162451))) (node (node (lf 6509830169) (lf 9297861658262689251352) (lf 6509830169) (lf 6509830169)) (node (lf 121509793849485) (lf 1004418174752014344) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980549875) (lf 7453313342881852227592) (lf 16980549875) (lf 16980549875)) (lf 10939293736)))) (node (node (node (node (lf 1335435) (lf 1116982327450206224) (lf 1335435) (lf 1335435)) (node (lf 1400995) (lf 9297996766251510611992) (lf 1400995) (lf 1400995)) (node (lf 8781650092016033906830) (lf 1004410478438940684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577650871) (lf 9003056017858387312648) (lf 16577650871) (lf 16577650871))) (node (node (lf 1155085) (lf 112161864310830) (lf 1155085) (lf 1155085)) (node (lf 133603213631667) (lf 9298086840443081441308) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733373595) (lf 127556167467044) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105583) (lf 7305793440084505690132) (lf 2105583) (lf 2105583))) (node (node (lf 10182728842672787832836) (lf 113262784806990) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136902151184567) (lf 8265123229802647207990) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925283) (lf 1004411581708681284) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 9002839861568947552294) (lf 3227941) (lf 3227941))) (node (node (lf 51131384569869) (lf 837748703044780048) (lf 51131384569869) (lf 51131384569869)) (node (lf 15369543813) (lf 9150566958536455831630) (lf 15369543813) (lf 15369543813)) (node (lf 1941613) (lf 630578718649188360) (lf 1941613) (lf 1941613)) (node (lf 3440993) (lf 8560280150977884684358) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9463472261) (lf 963877532842246168) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 927825093638864920) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12470512453668770955282) (lf 860278798225293332) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 17249018041) (lf 801717703512834060) (lf 17249018041) (lf 17249018041))) (node (node (lf 10537246853) (lf 878307492667850806) (lf 10537246853) (lf 10537246853)) (node (lf 4094107685) (lf 112162668757032) (lf 4094107685) (lf 4094107685)) (node (lf 123709890977997) (lf 1004413778718703654) (lf 123709890977997) (lf 123709890977997)) (node (lf 8658067553) (lf 1062940778772611108) (lf 8658067553) (lf 8658067553))) (node (node (lf 14429659287) (lf 1135026965952036954) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550665754) (lf 1135009369001164858) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443580645) (lf 945864779774967878) (lf 16443580645) (lf 16443580645)) (node (lf 3424567) (lf 8560118005998136262698) (lf 3424567) (lf 3424567))) (node (node (lf 270351) (lf 8043708236831480463376) (lf 270351) (lf 270351)) (node (lf 860231) (lf 9298167939321234718810) (lf 860231) (lf 860231)) (node (lf 7449731119) (lf 801715503818375176) (lf 7449731119) (lf 7449731119)) (lf 3482023))) (node (node (node (lf 13355835527) (lf 927831143905607708) (lf 13355835527) (lf 13355835527)) (node (lf 10994736874783047434250) (lf 927827290380107804) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 2007237) (lf 1004418175557320724) (lf 2007237) (lf 2007237)) (node (lf 9298289549712696230074) (lf 1098959680723779604) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13892706443) (lf 1008913531397734458) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 113257214492712) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832738461) (lf 105015306321970) (lf 14832738461) (lf 14832738461)) (node (lf 3187075) (lf 1098979471933243428) (lf 3187075) (lf 3187075))) (node (node (lf 10268893333) (lf 7895891089861657165840) (lf 10268893333) (lf 10268893333)) (node (lf 8389140541) (lf 981890279399964736) (lf 8389140541) (lf 8389140541)) (node (lf 16040911047) (lf 1044946171204460618) (lf 16040911047) (lf 16040911047)) (node (lf 3227973) (lf 9003056040948131495986) (lf 3227973) (lf 3227973))) (node (node (lf 1237135) (lf 9298167898639304491024) (lf 1237135) (lf 1237135)) (node (lf 129207314784459) (lf 1004400582565707784) (lf 129207314784459) (lf 129207314784459)) (node (lf 16443662515) (lf 8707610875103090622472) (lf 16443662515) (lf 16443662515)) (lf 3441021))) (node (node (node (lf 83572078723204) (lf 102265520603176) (lf 83572078723204) (lf 83572078723204)) (node (lf 11142328850567594819598) (lf 918839887569354780) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761433) (lf 12818284580) (lf 1761433) (lf 1761433)) (node (lf 139104664527069) (lf 7231952420594004721684) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1204243) (lf 1116999922857476160) (lf 1204243) (lf 1204243)) (node (lf 35737953558553) (lf 112161863893038) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101304993) (lf 1044957721445335096) (lf 15101304993) (lf 15101304993)) (node (lf 3277077) (lf 1099005860212703268) (lf 3277077) (lf 3277077))) (node (node (lf 3959644179) (lf 864770297587630096) (lf 3959644179) (lf 3959644179)) (node (lf 11806492703664705568800) (lf 1135024767532761174) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136355080093924) (lf 1044957723861254236) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359063) (lf 9003056044246666379320) (lf 3359063) (lf 3359063))) (node (node (lf 10805813401) (lf 927825091356852248) (lf 10805813401) (lf 10805813401)) (node (lf 130305886822541) (lf 1044909887320743944) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980549861) (lf 9002839845076273135624) (lf 16980549861) (lf 16980549861)) (lf 878287698908119056))))))
set_option maxRecDepth 524288 in
private def p25786 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e963ea87a48dbb1f5436e47778faa1dda34cc7ed0d311fa63f886988fcb1fa434c47ad8fde1a623d5c7eb0d311ea63f286988a0f1ea428347a78f4e141a3d2c7a50a0d1c6e3d685068e331eac28341cb8e32072a38bc71b03951c5638b81ca8dcf1c540e540098dce0022371c6e300111b8637080088dbb1b74004433f86ce0cfa1a0c367068111be275846e88e313ac238441189da10421e8c38b07a10f561c583d4879f0e2c1e7443f871a10fa27ec4e709f9417e2789064a0ab07f482f504d86de4152041c4f101050e161b68384a057087c826434b86de0d2a7f7c6cd1fdd08de2c5902a81c3038411b500b8726402a807c5e9201d3fce1c98ff29fb30e1c7ec4feb86ce3faa7f3c38f1fcd3f4e1c78fd285130dcc144441f89ea107a1d0c38f0741128e27884a287db0e4c1f643e787260f9a1f2c39307c93ef61108fbc883313d420c441789ea105a20ec4f508390bae1b882ea85df0dc417742f186e20bc21a7c36f069d0d261b78348868f0dbc1a3423f843a08fa11dc21d0475090610e82408543088415042a584420a92225c395089508e610e8238876b0e441da447989e611e2174c37105d10bb61b882ec8553088415442a384420a8a153c221054d099e10f8266876f0e441db43b387220eca1d7c391075d0ec61c883b087d30e4c1f443eb87260faa255c4f10955129e27884a6894b13c425244a989e212a27dac3931f6914062778500a0c70e4483145a5843a1692835c1530f3e1c1e3e68706847b159c11e50698a2a1802395c7cd0e551e0e3d187828e7f1f3439f5067830e06c2832c1910105418e0328567076d037607080dd004d418628b801b2001417e27386cd09f941760f7835320b705ec0d150598a7a15fa389c75b0e25413e0fe904ea0af081c0bb50558caa0d22829c371027a0ba23e5c7cd0f9536ce05c81b89b47381c6d281991b69367e6cf8d999b4606740cf8d989b4736cc0cc8da2a0a315742bd4d9f9b5e367c0cd8e04a09f139c36684fd1fe20df2826c3930b361492825c1cd03ae05da824c5650ac21ada823c1ff02ed0d2e32a834a96672d2c54a8353166541162c4821b1fb90e1636983848ddb1e643765043808205b403f504185de04f40a2807e8dd708742ae823a8bab0db410483848aa7032c13f42d78aa6175416b850704621bac3d6434d86de0d3281fc36f0caa0d3281ec187036d40ee35d85ef0ce140e681a821b010e098281bc5890436021c80d8261206b3f1c377503397062e3c2578b86a0631af4338476d8716162c3b6902aa05f00dc1cc502d86de176c2ef8348a057086c0468260873314cc1cc46df8a6616241c3821b010e00dc36f47638f321d8a380c7990e0140a63b287038e9a1c0a813c5130a2a197a7e1c5671f8508de35586a7046e0a2220dc4ef01b6106a812c36d0db208441c250238db21402810c6d30d0d407e2dd836b019609f23ddc7db0fba1eea80ec6c106f51a2e06280b901621a2c02e8026a037021c7f050198c9e1b3c35b5017872213d427983b6a02b081c809c0db01f94046808824f04923ada808cf17048a3b5a807c11708950b761b482dc9fdf0d947f7500d8722017c07283b6847b087403282870479402e04983e6a01310cc21389b0a00f1d3c398c7e70e6140160e981e301f91c363ce87dd0e193fb63038fec8c9f19443278524a007164c2e35001843a08f27e1c21d1f853ffe1b683849ffb14fc2fd857a9ff714fc31c857a9ff3194c26786869fef05f424c4ff58b7608ac13f4fab89ea03947d54ff381260faa7f8c7570f431e8c3d04fef83fa0dfa7f6c369045616ec13f81c705bd3fae3268181067d3fa6278836f0cba1ada7f3c049074106ee2fd8684837306e40e681ba9fbb141c7ee85a69fcb094c1134fe38cce169a7f0c02b1fbf03ac0524fdd8f5e1f543d24fdb870e0e623d8c5890b451d9e3af872d8f8e1ec236fc2610e5a1b7c3ae839882cb1d9c3ea875c82b705940ad81e69fb314dc01d83989faf07c40e584fd0e2a1f9c3cd46ff8f721bfa7eac7670faa1bba7e9c04707413f460cd80aa9f9f04c43028fcd82ae3f2e316863d8e121e8c3e840838ca6129a040c083001602022d4c6310c7a1ada2d2c55d05ca018411f45038b52140c2d2415d82ba059c095415d820e079c0ae812a8213161c2d341078212041c0f34fab8b8a106a345c1a7035602c40f381071f551a26344869b0d153eae10e80c7004e069c0d58faa9f7308847dc472989ea106a375c6eb0e513f263ea87669f8f1f54396477d8cda169a372c6e50ef93f163b487c70ef51db61e986e90e5d1c9e3b387d50f5d1ba6374876c828f1f5439341438286051c013413b828a05040134139827604e40134fc380ca08fa7e0c4f107b2106a7dfc7450fce1f621bec36506f93ef608582a4961f2c3c18682f506122aea587cfbd161e0bdc5674fbd85f60c4455a4fbb9f763ef418982fb14193ef67dd8b0f05f228a27ddc30d05ea0c2c50a4fb98216177c1524fb7839e075c0db4fb5830a06241f54fb38a5618942f84fb183a207640db4f7b9ef60b3476c4227842e089a7a7cf4f1f623ecc77682ad1ead3d3e7a782c305560afc7694fb385620b1c7644fb19f623d3e7a782b7059a3b1a7a7cedf05663d3a7d8ced51e920aec7b44faf885a108c5b84fad86160c344234fab80c2079a7d4c1fd06f5) (q (ReplayFast.packedGroup 6 0xdcc1b6912aa2d70f5405484b3021145a6046858b22cf103c1e9512b817a0a4a6aec5890b0e33548b08d5c987f30fc895916586e60db4802829297cf30fc8a58be6a2c7146c13351538a2616d25f3cc3f22a62f9a8a6c63d02a5341e1598d069a8f1b7437780a09a6f0aac63f4d2d86de0dc41b9824185460a8428a80170481346e1b783711a6e44c46704be7a29a2f9c6968d4722560ef45fe4bed810e02925f3cd1b17da44ac5f34beda29a0eec8958bec9a3745341e183c91a3545861b7837322bf166c04e8266a2a730fc8a9837306e2142411d515d80160e828a9d153187d456e2c583d2a2b328dc8abd157162d454e1b8837322a5455e17f83071695454e8a983a0a2ab13b406981caa2a7002c11c51518a72363a8a7c4590a0145361b883730ace0194120514b86e20dcc3754ff38b223fca8a4c015018d451e38e87230e3e3f2437a872d07a6029421585a2a28b022439186f50151450e239914180b60ed289fc08d0b160f5289ec7631fb544ee02183a0a27315047e951378b2216d289ac3ff074144ce1b9836d052544c62ef82a2a25f021c054512d8de21c7a194c37106da05bc31d832899931a8c3588cb788be190a657c55b076931c62458324987f30fc6578c71056632da61fc36f06e20a8c87b85df187e33241688c70a2570dc41b9912980b208e2893c35f0f150d9e1b386490f51178e2f385e2a24b19243395123817608040db512183261974253511f80ee01d401350c38da2430a88ec17b0c920cfa3ccc2110f311836306813705bd446e25a81a488df04c4302846e8e4b1cfc3a4471b8e4a1c6a3f1c35b0fc544662288478a21710b48854a9d885a108454e5117885a2f0288ac14908f1444e25789f6a22307dc0ab41158c0a18a2088c1150222079a588c12f02622c42887c1f506be1b04185837aa21b0dbc0c381e6a173130c2804ba9830e0d324e2c9c5084a10c45d449c593c2108c4e2418380da42e2060c4df0182060c013510b88422ea2884c5c501ca1072878c13721e1441e87b8f4e86830d043a387509fdb2e342168b8884fb401c13e458383fa3fb21a5c187069516062c085090b05049e0908127004d4416372843e8e2b1c543838150a207150c300510180da055a87fc11b03d6068a87ec6470ce51d2e3a581a2a1f708a414a82f08307060c09181b2a1f30a5c7f550f5826e43d287bc10b054143d627583670c1a0a5c16e87430fd143ce1ca8393094943c630682dca1df005c09550ed87b2439a875d0df02ad43a615382eca1cf1a6c34f90e58952438e0ec8728a1c31c4c0d2474b8e221d2a3f1c17b0c921f8c0d250df8e0e1c5286ec1d90951436e3558686a1b312bc82a50d7818a40f286ac05b2085434e02087d7004d43467028f27048a3b9a867c4b5209d433638390cb8ea60dfa839c65320e5408e0f7907f0eae1e8481150c984221b6483250c7841e3ea63688fa8a18b137481050c389ae1402860c31d204942fe1be81a5217b1c443ab50bb89ba102a26dc6d109b542960bd90a4830b060c0c28026a14b0d6c85250b9825e055a85bc189036d42d60c3903ea1671a7435286868f6f169c37b87b6a16303142d9903d036e1a1c0c2865104ce09c2857c6d10caa1a1a856c48901011c6630b86b68bc7178c35b46e98dd21c62855c05b00f542a632984c10d0d429e2698686a0ff0d8483f50a58c920d02851c6c121430df4339909f8f861d4284ec18920e5030606081290365426e36884d71fa142660ef8176a12f0dec84ac7ef02ad424e09d82eea1231974255508f816e02bc013508d827a0bb23f1c6730e271c4c3f1508b83021262844c13d05dd421e02c9000a10b1574800508382ea0202840c13102ad41fe360837c89b7081426d8500a0fb0624254507b8ace0ed283cc1d901f941de0be84b320eb191c24c507387b212a2838c1ff024a06ca837c3d91f551fc626c87f0a0db083c832c4d10a0141060c9865d0951408e25a9054a03b07bc7fbc6cb06f93fb6366837c9faf14fc2bf47c18eb21f027e8c20f0a013ea626985008fe3081428047ef8e121d5a3f6c7d700f91fae14880808fcf16fc13f47dd8dca1d823edc7630e311f5e02a805703cd002600487188fab072c3d643d78c8e0f5a2f4c1310f99045e08b85e9054d1a2e022868a8f9b139c7eb47c786e2410216bc21905ad0c161828fec8f7f00cc7e847a38a623f8a3b6c08d0ed9154e1b585528f3313bc811478b86ca40721ccc38707310f5e2748ff683771b3c0dd437f86ca0dfa13ec36b04f9098610d826084bf086c12f436987160f5a16fc36905bd08c610c823084ff0dac13f43d387160f4a16dc36905b50b661b482d884f70dac13d475b86ca3ea21bdc36506f50de61b2837886ef0d941bb443d871a10f221cc38d087110ee1c6843a893313a424c47178eb61c5a3acc75b0eb11d0e3ad87428e731d6c39c41cb8f46072a388c7a30e211dc63d187708e9b1e8c3c546f98f461be2384c7a30e111c963a687248def1d3437b40098f3200223cbc7990f2d1bd63cc86f48f7b1efc3de47358f7e1cd239dc7cd0e751e063e687808f871f743ed47878fba1e1a3a3c7dd0e8d1ea63f387a88dcf1f9c37347858fce1e123bfc7e70efd1d163f387448e7b1f9c39e47b98f721f0a3cac7b90f291e4e3e387928ed31f1c3b446f18f8e1bc23b9c7d70ee5) (ReplayFast.packedGroup 6 0x1d743bb85d1087e040c6338703166f11746bf4a4b826207dc35f906b09f91c0e3818d928efb0c6c7e747038a6e3f6c2e8829b0ec2292c3dc8537029a13bc27985f10dfb188c247429b85363282379c5870ef61b943b4876107aa00041cc429b8e0634c437e8d7f0536358437985330b0e00f41cc875f0e5a1df468a46fda37a116c37e486580b6405a381c45f1b26113c6b885d10536358422c84610e0635fc633876b0926040c8824703889e35c422f8d9305363584379859f0d521a8427784f108b235fc34084930cce1c0c2108bbe8e07161c24983ce8df713cc27a918a8de71bcc8d78c2e8de71bcc37d84511ae11bee22d845f08c635fc14d8d610926469404f81dd20e234c401b80890716467427984f109ea319c0cd810310ca2a6408f86fb074a1b746a5804b07611bce3798d7f08ba319c37ec3a71b251bce6c986f3074e319a379c6f3053635846c9808908c234c429b91ad1fb51bce0198037236a319a2eec1e109e61abc27a9063075e0bbc28a82a4874f0b3c68a429b8dfa35c41d3829b08a6319a1d3c4f309e213d41f383e5003a146c225429b89e613c41c986fd1ae2403c67484f5053636342c883a685371c0c61780332372335c04384f309e20e4c37e8d71201e33a4080829b1a620fbc6bf819b01521bcc37f811e853713cc27883930dfa35c48078ce909ea0a6c1d3c3ed003a112c2ee82bd1b250a6e29983872372335c2c48703185e00cc04384f309e20e4c37e8d71201e33a4080821b233a144c28d844b002e40bc36f90170eba352c36e83a705361e92381c4f309e20e4c37e8d71201e33a408084f51fe6402c6c683f707e635fc69885330e051bf627884f50dfa30bc7f9900b1b1a0fdc1f98d7f1a6214cc59b8c6702061c0e01d8fdb0eca1c0c08f819d1a292cde27a84f10dfa30bc80583f31a6246940b683c718011bf68dc91a50dfa319c8148d8d237e35fc8d18cd70d521a8427781d503ba13c40928d15069a19b40cf8b3706660d446748a8921ee0c747ff51a3a052468c8dfc6fd237b117463351bb813e09c28dcc4f109ea46de04e859b07d946d62308d30a363177c15351ad8eca1bdc054819f1a291bf637e8d8d2053463c1f88d31077246ac6a546fd8066040c08c91ad205234c422f811f0dfa1e4c22c8d93013e07540ee84f51afe06cc3338a9d097540a60198103071a40a481751ad833234528d2d1a5235a46c41b18d14a363117422c844d08b6319c6988d711b2600ec7ec8103205146b68d691b0a367119434151b189de46c45198427146946c627a8a2ca35b469426e84ef14a313d45218a51084e29528d2d1ad234a46c42778d7f09e228e44f781d503ba03140d951ad88c646b28d8cd7f09de13c48d289ef03aa077468a81b70cda46be1378d8ca35b35fc8d28d9309de13c44f781d503ba34540db866b018a28e28c8c4f309e246428d5c4f309e213d41d783b10a2600541f651a9807a45c28d2d1a50d521a842318684a34f0bc419551a58d521a843438d151afe07540ee8c67036a06742d989eaa3471aa43508686949719ac68a49ef93de468c52484b51495468e25884b314a1468601e8ca0a05340a408f519f82061744004519da33a13d42798b9709de10845db519d885a4672862c5b32189467627784f309ea466e5ca8423176d46663658378a32f07f43668647095e0d7c893909f0ce14656086844aa3270b841925191872a403a610c291065d305e6109063182d463e27884f5231b16441f2518b80b60ec233ac6bf0ce9462630281310d8e0c641bf87530e0e1e043e58157230f11c41e1862ca22719740c9834c942f0d841ad8a16a1431b0432390a08b4714cc2d1507b80ca41ea4f7c9ef222627c283cc1cd20f1461636a8fd08f7f010c02487bf230a369c1678dc2a30b1efc168804900861efc1668dae987f0a0480047e5811230fa3a3c7e50e8e0cfa8c1d18305760af46d351839b560b446df51818ab241628a3c505087d1efe02180491b72373c1658e088f6b02242c391468f47156c1d94701885212e2076c7a30cce066c29885d102061ebc3da87b30eee1c0437a87970f7210f408f87bf097617c416480ed09f23f3a8bfc653094545f62cd83eaa2f703ac0555179811202928bbc17302c6079a1e9c0890b0e0f4a8bac2e1047d45ce32a86829b43187c88a4c4b806a00bc6d04c458fba3f6a14ac329052a311415982b91895311662282cb19bd45be6068628a17f07bc85f4c39820a175c21f4c0d8eb21f4a194c29518ee0ca461c82b518fd0ca614a8c0d18f631dc63f82b7065232a259bcb37167612c453e513d8f721eca69bc6c706fd303669b8c76852b0a546064d1ba27a346a606c36f06e243dc15185df1819346e3da85a6981b32a461c82cf18fd0a5614a8c0d0a7614e468d4c0d981a44ca681c00f003a031a2d1cfdb0ece168a619c50d0a2a15fa606d16f22ee30cc8bd8c0c98670b148b7917722e6340c6198c0c9a0745ec68182d122f245d2681d17b06de0dc48be82d12262340a8bed17922fa0b446c7517d86e20db40ba8641065945ee07b83c7179d30ce8bc82d1186545e61b78371226145de1b7837121ed45d61e38c06a2e745bc01e8be7048e45c6113913d0e4545be14a836f06e2313e87b8d1b05a2313a7f9c3f91fe545ae396916aa2db16243d14c3f89260f525f3cbe7187e))) (q (q (ReplayFast.packedGroup 6 0x11a42ee4cb5810a0f245ed45dd89e613d42ee4be585962f92659c2e1064d2f9627984f519c9021637d8d0d0df62f9460b8c8b0ad602125f2c6fb197a2e7e02c854e810b0b2c042426d8b16161c667826d1a9d21962108ade8a9f00fc07b807c8a9b15ac2a4854f0a9a2e7c5ed88651a4e03fc5f28cb519660aec66b4cb58ad615242a7854d173e2f6c4328d2701fe34d465a8d7119ad34d64328d4a9a4f153c2a68b9f17b6152465e8be505720b146598d3519692e7e69383c9173d32ce27984f5196535c61638be49a4f15ac6b285491a4e15342a78d7108be332a6b8c54d059e34326b2c46101fd35860ba8d57808633fa6a5ccbd1a6b01648ba4ce59a1a418c65c4cb399ca418c6594cc189e613d466090631a8134c601f807e9a4f13cc27a83ae97b713cc27a8bef20c62f6a691c643091d32d627984f519e2418c65a4c1789e613d460b4ce3848e094c5ed4be589e613d45f24cd188c603fa61cc545008e44d25e0c4f109ea024c1f647db89e213d41f9900a8ecf365c6c3866d1a311b7e185852982a60a6e3f7837a82cb35942498d7481530a6c55740a381460214054918f07e203b41e28c86824305b403c40a9814646e40768bc10a5202a40908c43043616240b2844d08b6116462f8c6f18a60e343ed41658152028c8dc8c43178203b463181210a521b7c637845f02ca314a36fc58904361d9c3338c53089e317c1c68cd081532f0404280a301da46e463a845d193a02a42308c86815316240438529070e00dc3b38cad08a6325c81786df0eba1d943af83310eee1bdc3968a990152169c63c84b3187117c633385f099af118c66547db8ba21f6c8174cd18ba23f723b3c38722da1d9c8174bc181da028c5e08c6a980300740954bc1a356353c1dd84611a6905960b283bb18ad1c6e37b8bec8dc71c6c600429b978212c45e24085814646e48dd80ed078a13c405184f50b220fb400e8085001a463c1f8829b006a03b4297809f03aa07746298d2b19a21bd43918227180209445f58cef02d61b8a668c0350152067c6854cbb821604aa639c6fb191530062978fe48c4b05ac03c40a3814611743124be58a9e15345e9cc7320c6322a380c1fd0d9a0dfc7f890548c4b028c076862508b20eec62946fd82ea123a312c0a301da315c37d8bd308b20f2462940a3814603fa0b2c6fb07922f4a090c4f309ea153c2a68c4120c6315a07fc0ed077e315c37d83cb17a5028e2308cd7180203b42298121070e14b401b80a301fe355c6b485d11fb61d740b287a5042e32420b2c4f309ea153c2a68cbf20c634f207fc03701da14b40448165079203fa0b2c0370fca05947ed40ff81da14b42298bf70df63f6c6a0875d1f92459a051c4530146355c2c3858b1aea09ac66840a399ae300409080ed014603fc1e48bf281ff30040518cd7024203b437d83bb1a79028e66b8c01024200dc076852d1fb61d743bb8505013e07540ee8493087e03fc05183c9181601040b686e2814714146008cd7024200dc076852d1fb61d743bb8493087e03fc7e4808907a21d843ca87b90eca1bdc05186250be219ac1e48be48c4b189437e816f07922f82051c089008205b409581970e02028a37ec4ef09e61bf2090c0ed09de13cc6918d3b0242188c3128c6719dd2e7e27984f50a9e15342eeccbb20c6347a090cd3b08a6349c24980ed01121a8435781210c862e7c68f83c317d6345465d821900a634c467185dd006a321a698c04102de027c0ea81dd02161b8a5cfc16f013e13cc0ea81dd09ea0ec400580170dc706dc09545dd871630bc08286e2824313bc27984f109ea2e7c5d9848f074a04840b78d1f19de17741588ce29a2b01040b58cff80b201fa665c4f309ea332c8318d5299d313cc278919499af03b423083c51a55319e0b7848e988f330c8318d44980303b42318c6318b602246008c6b188e1154629852d006e3f6c3b286f718cd311e631809f03aa07740d9854309e2317c2498cd7188e177c61e8c4d033e2a3c2d982bf0c0218ec6244cd7987a0acc6264c678152067c6264c2f892630e2600c08901da14a42c38c0118be115462980371fb61d743b2875f1f921bdc8b54c018b0e0e2c3f28fc90eba40bc22f8c529533177c1d3c10b054d0a6e1fa918e81db0e9c69880ed0536053427784f308c6319c247863b19fe053c6008c2f00b62a62617c4f3074e34c427a83b115330ee46a547038f961eaa1d3c45f01db364c35486a109de13c41d38d3101da11646bf844f1ae21c0c1f983ff1ac2363434084930cce445c5df470389e213d48058d61092613c427a8b6f09de10845c040ed874e34c46c987030df6352c61784f303aa077427884f508b2113c2308d7f1ae2319c0d9819b01da35842498a99074a2a82076c46118ce113c6b884591afe01a427884f501da0f94285913a92e313c427a840f09262a62076c03323720fc466b8d8d0b1203b2381c3a71a62300422c8d7f185e079427781d503ba13d42308c670366066c07e80eb12e210844ba46e38dca1b8a1d3d1a11b260e9c3818623053632860a68b3789de13cc247470398ce364c65085d10e0614dc7ed87610f721d9437b85f1166e13c427a84930966199c6b08d8d231e0fe42c883ed185e02140544ca19b2613cc2788ca08e07364c27984f10e0632866b88395201e33a422982bd18cd1c0e6c985371fb6) (ReplayFast.packedGroup 6 0x150c5e0500f92d626ba0e1d00f03860cfa92ac4c70d01494e2f7910f24a33034315524f86c626ba4ccc06d02a925ae4b5896d06b626627dfcfbf21492a261ab835915111d0639a874092d70d541b0896aa49b07d40f5896c8e97046c3a5524b8b1a16d27a4ce7d1e920ae476a52498b664082923c5af0a4949162608680a48737fc1de8f70a48349044d6831312b14906185830d12cd48fe01f807aa47b0d7c1ae897aa4771094540517583d6046c8ba52398d4e1a7c34152378842271a91ac011003e031a8a4c00b2291243e0db845d03612416487842112091d2e14b874a8c5f00d43175233885a108c51e5231825a0bba917c6c706f548b65418b2706b62d92537c11b14dd48ae2ef82a4a453036c20c52278d8a1b1c5b051b58d8e46d28dec6c7237948965c784b51525488e0fe81f103ee27a2910cb6906c62a122cac59504cd487e2af83ae8b8f14242e34b2996d22a141ad8b2894fb0d441ae835f14f9487651281eb150514a609885288b8f142c2e34f9f86ba0d7c5574f9b8ae238647cf83bd1f35486e048808f03cd486614b90f09d9b0c647664fbf9f7e449290bc12d05e11f36258817d0f9945363028131229a18b290ac4c70329484e256846aa42308ac306520f8aae15f2906c0190765482e1158ddca41307bc1ae837aa40f145428d85c6a30f046c1ae91c89d9b04c430281f50d8e0d843c58ecd0ea61e043e59186a39307ac1bd87530eae1c1c38891c8828b0bb41758145200145be18c910f0bde45ba3cec6bb03e21e72902c44307b2128a901c11b237d4806022812aa3ff137c0dc51fd843a0884175479d86c61e728e4d1c902a51e7625a85ef0f3a13f23a5d11506b605ec3a551fb8aae15e265fc5c3197d47e626c8fd0a3ef0c2c294c1f50a51029e2b880a68a53046c1ae8528814f0c0405351f59dea0ef4778462f8a6a089a315c62f0d1a18aa8f9c1f112d91e763cf879d0f961f0c314869120753f960978fe4a3e3191c0be86710e271c4c0d151ef89be102a8f4c7cb0f8617bc8f451ed889e11e26bfcd7f1f3a0efc7cc51e5899e41f28dfd14d0c51395e0a482f09ae3352c6b883c302b11c3638684fc9a97352c72b91e51dfd05660ac91bea3d73aac1e28ea2a3d319bc3488628a3cf016c20c51e5857a0b4476851e387723bc28f0c4b506c21d6a8efc13123b147760eb82f0a3b704bc80751d9874a18142384e579a96396a6b8cd711cad475e1e483c31ddd475601e8fda96a3108c5a850dfa1be054a14dc1f502360d7414d8154a3a71104247463d82ae18f431451d182920bba3c3c7870ea1473e26f9070a39b00d48968beca39700d4000912da25a089a8c1c6410b01054608d815082b3460c6dc82b91bdd05560ac81bd02a947260e181a2a38f123c2268478a38b261c4c184271309425e18d8a269def018411f4ecd83ea425a72bcef71cae0af476651c380ca40028e0cb5308422d827e5c63b065d060e3038fcb030546fe8c18dcea37b07d48dac37b235f30343164b1d826204bc58e51ad9c26387c1dd8e0ea357018c23b83b4a34b1aec2f78628a347003400a807ea343016402b82f0a32b097c81a8bec805b00b46e2517b874a11c28bac153038606827f8c10702551d6e82a8ff10eb502ae088844a814f181c316400181560004053516b80b61e8a381c7030c59459e10081b0a2ab016c1d9468b843a1a2a2f8c5310be1451e015917aa23707c488d418383e6060a73bc5571ced44d601a8226a23b00dc7ed511786d645527fac36b1fe920fe30f883e989700f4625511586b6447285cc205217141fe0f7907ea0e7132c839509d899a4272817c387205d1d6e366875a998b02146625111a2224454472835310ed44561aa836110ad4446468890106b62162882c3bf078a3bba12fc0870b12097a835c53f0c6e4142814c5570ab21ada61fc55d187d405e2a0913aa0171324805500f8c0e0b72805c4411fe7062425349bf937e10bc2128b9c937f274c21089be9fcb01c418191109f2f145c28785789eb7018c1d849c383ae073c0d949c1938627042128431174527064e189c10846276a73bc58d0a7a14924e1c42f085a10844e14e1180be079a705c42516e1364e6c98d97885e10b44db4d93936a10c45c34d3d8402035c0f34d359a7a364c69a83bf1c19364e6c98d3d878e34f26c9cd351c1536361e08ef49aff0ee41e28fa09ae335c415d82b91d4d35c673b82d11eb5352e6a58f5f05a239e26a5c2bb05723aaa69ec3cb07823e5a69ac3c507723842693cbe7048e090c67d4ce58bc60a9a66bc4f501b6079a667c1f502a5332e10e83910ace193a41fc451222920f641e883f0a49331e0f781f903ea255a660c7930ef50b4e14b82d2997f17042924cbd897e0f648768cb58a0207340e884a90d4e1ca224fc09b093e0faa60bc2010176404a5f2c2031ffd2f6e0f881a297a71b1408a4bc18bbe1802371cc15033632722eec03f0bb916163d285851781177602c80f700f109b624991470fc902161df808509e613d45e940858ad62f9407f808508a63302042c56b17ca028c60b808517b600bc29782170a9a0e342ee8ccb0ba232d43718585178209b469e4cb597ca15ac0518c1709e613d4831826f0bba332c2e8838d0ad62f940518c17010a2f6c017852f042e153466386e30b0a161c5e08cbe8bbb2f942b580ff196a)) (q (ReplayFast.packedGroup 6 0x34225e8c45d18a11ec62e884e909d610e225bc4e909d6174421d8cc1087110ee27484e7096d0ca61948c85059a34220adc4310f6103d6048921b02b603d491f4329878e0ee4194843a87a3083c03d432989d2139c1948bd7007a0f445fa845317a23f643b08795089a12dc5fc43d189d213ac1e8432989d213ac1948c89007a302469f83d18ba20f441cc4c0985a2114c62a44b78cce12da194c50922d645042398329192a14248a0847300b60b448218c5c8653016c288850f0a4e13a427284eb0ba210e437286f30ec23f6c7ec902f005200f461d8c130652323c0b68093082a01ec3eec02701ea041a21dc53d0a4e142427484eb1a9a32946019141007a11cc6b985d11fb60f463ee8438879f13b42748587079d098604483d082ff05fc63682611a7200ec1e383c5077230246c88d510ab645042398d7708761b943b08fdb0a7632aa130c17f18da098460483cb078236446a885410ab630d400583b50a8211f42bc4c3589d2139c6b3844f08b2361461a426182fe31b402182611b2a4bac61a8d670a1215046c883bf0b92354402d914108e635dc21d86e50ee9359e1308d9509da13a41d083f3089e359c6bb8587079e3f1421d477589da139c3ba843501d201f2975c17f18da13a42738459089e36166c28d77033610ec974ccc109714b9e0cd84b8887713a427581030875098627684e909ce151461c83a1186a0fec1f88d851ace066c04484b907a23f243c7410d821a009a0bfc17f04c230241dc90d51aa109861e3817f88c234e2045cfc7011609840bf86dca5cb138c95e43d58b0e0f528bec3710c2a1ada3bec1f300d61df204ec09d22f947d603292e89ceb4b9416882bb1ce9475e97391d723e94ba62b383b2a5cf372c6e283bb1b8d4b9672a82bd1d954b8e289850b0afd2a7e1d28ba08bcb0e9454f45e18bca178435b52058bb6176435b51c18cae48124cdc9d106aa266a3f3c0d30fcd18461b091c08c1f18443078524a5c343340a952478b56491a190c32121113f560ef841c87a745e47ea83d2a5bf1d4c7f7510183e64402346c68d06fd4b7600f83eaa1eb0bd487a429b86160a6a96dc59107d94b661d7921f25af158c35b52d5a05215e2921d2431ee94b4e2b98d4aa5a30874144405f80be0ec2967c1f906f94b3609e8176a5974b0420b52c98b761ea2963c5710c594a4694884baa41b146490652c5824a06d2961c07d00aa016c20e52c1876a017c39452bf80b601f28d7d1af06fd4af62d98688a57717ec32152b98bf64ade2708688a56b08241c252b3827a0cba958c08501d94abe2ad857ca55b0d5452c4b258a8a0fec2da4a11862a0bf45084a8195022c941ad8b56a45b296c568835b15792abe1aa8aae96772cec91652ab97762f142598aa8a54f2b9457784b314c549969328f6d07723dca926c1f32499489e3619226a3b70c1c8ed51e58ca647928e8c61f23a1470e2b391c2a163138c8584f1b9e364aac9538b4aa5570c5c18d8a20a5531b1427e4ebb8496094475d4f1f9e3e091c76f4f199e323ddc1238ed8a54f0c5451b52a5801e005c03f45958b2a09c2951c557254315042be529d84ae1cac3a94abf957e2972598cb4916620d4c5494abf957e0d4c5634fafa53a3ebc2108b72a53f004400c807ea53b3ebc5c3529b87720f147c3529982ae1fbe3f78376a52f157c2099154a52b016494152938d4e1ab423c81d7094d4a463c9875e9c573e4c79682471dd9368e18b8a4e9b3f367c6d1819f04a638aa71dc20f2025368e93d8da31c76066472d82451ccd4a061a98b2e9bb7376c9408253048a3cca2b0c56104754a36946926096172c2c1818a24961b2c341818a26a51f3c546f882451da949d632090589d7b49d45664ddfa03640d412f4dcd9b9a3cd477e82451c39373675e8dcd048e377a75ec2531d794a363e0925ca517108c2168adca5130f241de8fa0a50f15dc2ba8a52a31307d48c4515b811a456a6edcddb1b92091c70c4e3b9c6a091471d5285849e091478f424984923b02715ce35049a38aa940cef9049a3aea78dc9fd15b20c645634ebd9d7e093477e4eb9809a013c75c4eb387fa1a026eeceb31bba372c6dd824b1b81377675e82510486377275ed2811bf53ace75982550492093c75e4eb39e363acc1268eda9e37094c1228f1aa50715848005281848e3752265c4cb032949fe7788eb7049a371293ecde7048e374293dd27b1c0e370c1238dd6a4f749ec774824d1d6949ee12282531e5149e62ab92778a7a15f293acac306a62992560cacb14c60d4c5605273921a49c6216891095a7108c5694f098aee15d45c64ec59d420f1c6da4eaf9d8a09341298eae9d8b3b141228f08a4df49b470383c51c0149b61e583c71f05400e2099002a4d700e46d8521d8a7647323dbc589010e1edc052510ba2164872934cb49085a2d1a933ca9308462a2a8f6d1ed091d49961e283bf1ed5488e3268498a43b488c90e52518d8e49441bf526383fa07d442051c182fa12c45ed4b51a38210b45a852618d960dfa59cc35316710c061808319141d497e59082ff1499497636585cca4b71b2c2e687c11fed49660e781df01f9495e2b885cca217488c0fa81ef13e12cee59d835506c229da59dcb3b06a62aaa5a0c0bd08091c4e324817b0e2619ca558d10b1786108c5d24a7b95620d541b08a7a95632ac41a98b409783) (ReplayFast.packedGroup 6 0x128c6af8d6f08b213143d88d2f24961bcc6c5444389d6139c1cf826109da2e5401484430e52036c4e58431176d110e27584e7125213b45ca84e9175e24ac3538cbf0886128c1fbc4c516f10e7e243847b073e12f427484eb09a22dda1cfc47b09d213ac1fb839f16ed0fde13083f721ce32d21fbc26120821e6423d808d0d2a13b40e084eb17322cd45a78b6d091228ec18c91b509360d540368b9b213626f21f2c4170e5211cc1d481d90956195c32d852484c3098423d826107ee139c046847f08fa28cc5c483e515a9098627384eb04c20fdc5bc4261811a0fdc1308799096f1a540e0868f09d62d14243848916fa1dac517443b89da13ac5b643f789da13ac273843b07b21de45ca83f7090e2e621fbc261011a0fdc6be843b07b213ac3bc84ed09ce2e543cc8b4f096e12246b78a3b089e0c6469783c709350fde27684eb0ef210ec1ec808d04c21dec1fb8b9909ce2e543cc8b4f005205fc34a84e503821dcc5cd848914760c6424d91b5078e19a469483f11b010fde27584e709da2e542469185147626f403683f68ef713ac27384ed08760f643bc8b9504c20234014817f090e13ac27684e7172a1e645a7869509ca07045cc84890ee628ec5cd83190cd646d23bcc47b0ef210ec1ec84ed09ce11f45d24779887611ec04684e707b213b423f8a3d0eeb0f9456e4773a1861b4432981d325a910ee130839f08f610ea3b5c319235d1c9e6a483b91a5d12de046817f096e1ec46c586e507e20fe43b08d2f185a14de29b911c887713a4273843b04c20e7c046847f0b43292427384e9177a2b941f2c07107c913fe06d841c8877098423e839e87ef02045fc439f89d213ac5d884eb09d2139c5d7879916b213b45c9808d0d2a07041cf8bb3091210c452289c90632426c8da849b176a01a41b08c1715410e7e27484e709d62ebc8c284311391098627484eb09ce09841cf83f709a22eba1fbc4ed09d6139c25f83d917290f9618d849a873f098427484eb09ce2de425e8b7684c3023401484e909ca139c130839f07ee1c9c2d083e507d6003404b83a11a5e2f243b5841d087613fc5c0476b89d21394273869f0d4e4b542408b808b430fbc1fb808d1a5e0e7c01484ed09d2139c23d8b9d177610c44e980db0b411c9e1fb839f04c2023401481d901360fac1f683ef0b4234ba30bd1fb0af2156c20e45a1a55e483c20e449b8d2a07040e4868f1f991136356841308f10fde226845d07ed10ee23b841503cd0fde0bf8537073e0f3c1fb843b0f621b943b08fd91fb600dc607443b82fe31741688c94886b13b427484e708690e7e23d839e87bf0f1c5ff439f887605fc130839f098a0e4c22e847f08fa126c3d886e50ec20234014817f24e60f7c7ec8c6487bf15e48fd85a107bd126e23e847f08760e7c24d808d005235bc30b857923f60f7e2ad83de8c2f11d41dc8d3e8877131421d439f88b211741cf45a18ab2185c29245058ab615fa1efcfd5238d098613083df07c210ee27684e708f62dc221ac47b17390f3e27484e708f62e02130c4ed09d2139c23d8b9d07b62e02090c28123850236090808d02fe0f141308c8486d30a348e14261878a0b445e8412188b20236090808d0b9205fc27684e704c211842278c611ad61ec43bc8773086a0b241e580e919f2420c5fc4261879605fc295808d0b92199c25b826109da139c21d87910f2a1e5c3b987b30f8a10d42d080e90a0a3ecc5fa804300b601ec227817519e90486130817f011a0f142e4852b09d62f2469484b70cce34941e784731a420f2c5f4812116f50986130817f011a0f141df8d1d1a8612dc61d4261878a0efc22c8d1c811b023413083c51a6509861378727011a0da4201817f078a307469082610ed61b943d8844d1a490da61e2817f0e4e023460e83bf1a3a0da41e8c3cb17d10da61fa8d29179213a427381211a4a1ec43bd87930972066c604412180b613a427284eb09ce11cc8a1918b0a2a0f6420a8baf08960444244800f07a10236393808d07fe0fec1f8817f09d2139c230844f02421dec3d88c231ad6355462e826103361dac3ca84b8824313a427387930242309c60784b9033a306a090c7930ed213a427382611ab24b9c62c408d8e4e05fc27484e7011a30c409082611ac60fbc6c08461089e31a46b9819b25d21ec2090c12102fd02360bf808d02431dac37287dc811b1c9c1f98d63024213b4274808d0b160da2393c3c5077e00a41e583291a3a2fa4609817e873f31445eb817e86531efc1d0402982fe142401485410a8a0e7c6c583bf07963534601804300b60ca48a0439f873e15042278d6f096e11646be43cf8b0e0f3c39385a0873f17241e583bf0a1230d41cf8bf50eea30ee2278d3e8eeb016c8a08459187610ec3ca877497eb113c5fa4c3b88e635aa61acc3508b212dc168846118c130d622c844f193612dc64a4bcd80b601fa3eec7b1089e35ca293c043257d10e63d7810881eb016c07a432988fe01fa014c02902fd098627684e904c104861348cd881eb010409040298a22143c293850909d213942758329186a0f1c1e283b917fe2f346a491552356016c8a084731ade174421c86e50ec2315461d80db1fb63f64014803718ca30b407a87dc98ab05b40ba8c65059233f261dc07b00523f6a61ac3291a5e0efc68e83cb17d2304e64282d1181343546284bd7859e)))) (q (q (ReplayFast.packedGroup 6 0x14e8dc8cd3087e360c2c485351852021c0268bfb006a0f9c2a3854109ea45ac6a28389042e13bc27984f10afa270428985150a92157407483ed1986029400e80530dde112c8ce86dd0f4a10dc6b6444d81d2270221fc4f109ea16821f3c3e71a5610fc2308c62887f0b2c68843e7985200d429d9170809b30a421f8d870a721a546ad804d2372334c045c0eb239901368dc8cd3010e113429c804d006a085c5e584f309ca13d42a382451986418c6a283890cb634ac07583e707e21a3c0528d830dde16243db90371bbe022c3d286690cca198c14c85bd0aa21d1a1f3c55d2372334c27884f5231e0f9c6c18015200209cc6ef4695887e361c29c8c290d2a151c1228cc30aba4a8432d8d2a8d2b022401a82270e461bd47ef443f809a10fa2d0c3f12319013627984f5009a013c623443f985216846ad91b919a6021c32d8d2b08aa35b41c6843e8b4330a41c580890cb634ac21fc68f087e1682347c035042e1b843788fde8cb713cc27a83c9077a03b425b8d448bfb13d41e283b9078e03b46a2916b17f516862348c62887f040c080843e8a8f03b41238084889b174c2e8843f99ce46446b6443b8d820c343c5875323d21d4221ac5d1087d0f7e2a2913687a3280c08d8a6483870bec14b86070c92070c3e491a483871cf43a281c28393470c07291f4838317f42fa852482ff080405c81b6805313ac27484ed02fe00a421a8b928053113421d84bf0f3211340bf80290bda1a5427681c103921a3c275847b0912117c2438b99169e28ec18c863d00d20f7c1e884b78ab60eba21dc44d08f605fc21d419183221682226c547089a13ac27384ed02fe2e5401485ed0d2a07040e4868f23ea12dc23f847d147a2e9428283d100d218f4179830723a22c622a3c4e702fe13b42758b9508fe139c0bf84ed09d62e5401485ed0d2a07040e4868f147a151c5d2845f107e0f7c3b58b188a8f139c0bf84ed09d611f45ca44b788be00a224dd0e10ce11136014853f0a8e14240bf865b22aa0f421e7caa9086225d20bfc44d02fe00a41e7845b21d90f3e014817f0c6a126c226869b0d2a07040e4868f09d6139c5bc85ed08fe402c1e7449b889a32f40bf86d90daa13ac23d84b716fa15c45bd444d82fe113424d86970db211ec24487908d2f139c274844d093613ac5d7847f14920c6c572449b8e4e11340bf84e909ce1a5c3b98bbf0da62d7424d8bba8ee711343b987d30eb21c9c27481c109ce1dd48938b5c8eeb13a42738bbb08620a444e94697889a1dcc3e787bd0e4e1a5c274868f09ce495c5dd4773805217b434a868f0c511c9e226817f0d2e13a40e084eb0db211ec5ac8bb1093615c4946449b805217b434a81c10d1e17243ba444d82fe113427484eb09ce2ebc36a8bb2889b11ec0bf802909d2139c31a8bbc87ef19c484f922e879f2a445198b890626480a0bfc79300520fdc22683a9079e1c9c27384e902fe24d434784e50d2a104c24d89370bda07040e4845f08fe11f45248bbd17020f6c292853f07a201a4189863c893717dc2fa847f240a2efc5de8a4906da45bc5ae444d89d2139c393817f07ee00a42f6869503820724347883f163e11342fa847f177a292417d845f07be18f2226c72707ee05fc27484e7089a0f3c49a8937005232fc20e81df17020f6c292861b2231113601485470a7e196a1e7c72702fe13a427383f7005217b434a81c103921a3c22685f508fe2ef45248313237e18f408d806900da2a944e98c17079d1136393817f0936139c2748935126e32fc226449b805213a427385470a8610045c0444d89ce05fc39384e90e52036c4e98431177505fe1fb844d088205fa226c72707b21dcc1ec83e107ee1c9c01484e70de611342ed890d072600a427385250a8e14fc5c385fd07a22e2423f80690ae228cc189849a889b0fdc2728441094e075c0ed844d0d6e11d420e47b18a8616d23cbc31f17c90fde1fb872709d6139c2748baf00522de41ec845102fd0fde39384eb09ce13a41fb8bae8e4f1c9c3c9c45b00511c9e23d850104161e647e880290bda1a5427481c103921a3c275872713922d64522848700da1e4c5d947278a02082c0e687991fa200a42f686950382072434784eb197a1c9c5a28a2f00da121c5be8793863218f2393c799005217b434a81c103921a3c27589a512be121c22889cf0106448418c899b0e4d1e4627484eb16b20c64522477b864617523bcc55b22810f7e1e383c11a390f461e883df1a5d1dd61bf8c0d0c4d1dce06d8d9287a30f141e8476b860e18f2393c63d079646f2379c5c30752107232dc727078a0efc68e45a1831a009a255c2012025060e183818288874b7429243e5882e106435681df08f10e7e32984aa84c3105c20c86a721b905fe25184a50d4e438a046c193212100a61cf826109da13ac273817f011a00a45ca8ba70882131c8bf4029888611fc23e802904c20e7c046817f09ce474c2d08729082e07641c884a507ca131c4a445a1811a0e7c8e9817f04c2139c35384a3098a131c5c5408d873e023427484eb09ce16845d7417f873e023427484e7088605fc2d0c47f08fa16820bfc39f0886023427684e702fe11fc23e8a3d0eea2e920bfc02904c20e7c22184e702fe1ca420b81d9072211cc1f284a5098a24320bfc02904c2110c330808d02fe13a4272869f0d4e1acc23e844125aa) (q (ReplayFast.packedGroup 6 0x218c41785ef0d760e441c988b1115a11ec4538131022a1f443c1870923be44044519229100922c6431842d116121d6290850f0c020e3c1c8848910ea17bc49dcf971afd24161af838f072607f43ad843b095a2d744824875916a251c5ca89208f9b443c3a987570e0e1e8449788750f9a2ddc4a390d9127524be012838f00260e540cb91870256484a3e6c38f072a1f34235847b023224bc492c131199d20962638391072610842178825124924862108920929b10b44a644c7928610c440c84c70846246a5ccc391072a18143038bbc96b301ec69a4903886225320c1c571030520969148824906b216c4a140cd819a032c41a48ff86b6416a47ec4f7091d234e1b586e70196034c469439f87220e54098812f073d23e63628391072a18a45e988f58c0e0e7a44bc391072a225c6d088a690ab0e441ca86050c0e2152478c18716b123be06281b891d70bdc90848d3904a131c49248cf896207c435f91f0917f0d843cb489d86ca0dac43188ac811b24dc04688de90b716e42dd883592362e54456480d89ba1d1a3e6c4d510e91eae1b090ff217a443a338c6470d8219c239ac1dd0d6d1c5e01e853b188a30ba34cc61505d517a60c383468b7f14ec8d44231854a0b541184321864224da2dbc6a50d050e7e4678da1126504de09b88f9073e131c5e488ee898f0e441c99228883f131c5db4137826e240c863839f90c60a4a190c393072a0e7a09bc8fd026e23e419083910726109c5e543218866203209bc13710b60e3c1c988eb09b2031420141378b6e218c44e836b071e0e4c475813711fe2ecc35d8321083e23e42df835b0d321ea43ec85e903da203405e8b410806167c25686728bd3218c44e836b026e23fc5d986bb0b6e23ac190841f11f21a643f485bf02f617a234cc4e909da23d465e88ee8b7f107c47c869903d620d45d28699037a16fc09b88ff0d760c84431889d06d616dc5d983950726234c04688f509d21eac3c091d88d3316dc1ca839311a6023447a817d026e23fc35d8bb310c622741b5832109d21fa420f88f90bd317a438b869911e204c45d7469987220e546d08483117e04bc41a45bf872a0e4c469808d11ea12cc0be85b7026e23fc35d8bb310c622741b5832109d21eb43a690750d321cd41c888ef11fa48a4406876d203d16de1c983950c922e6220fc321026e23fc35d8bb310c622741b58393072a139c0f884b509fa1e6c3d087ad06ce2e62190c863113a0e441c985b70b7e105c47741378bd2121c47c86bf083e23d423e88f110c622741b587cd026204dc41a88bf0c2a418419045e990c622741c883930196034c5e5880c883f11f4478848711f212d435f88eb10c622741b5839107260e5404684c511a6128c879817b0d4e076420f88ef01a6122c2f48834979748a44774bc9884e23f2260c4c1176d218e146886296ef13245bb4bbf937a2692173c2e7047d2ef64638da112551b265de89470d9225325dec6c30d8a250a5d8c2030709218e1458bb090ab21546d0886290530e441ca8da110c60c7418f882910ea1df636185730ef92ede1c9839522fd2ece1c883950c0e181445f8da111e12ec65ca88ef11fa10ac4064baf891220d25d2c48311e12e562e28b949733234c323808d11e92e561c8839301ca107a5c9c1d7039e06d25c4c11925c12df6062840896ef06248794b5d8b3e10025acc20303692b6e56d8ad4969f07fc8864b458372065259fcb3f059a269259fcb3f1cbe0adc7274b3f856a0b3c76946798cfa19e435b4b3587ea1ca2596cb2d05dd2b6e52e91e115b52cb62b1861f22812ca618e9052963f0d548924ab58d9e4aea557c5630c264502250c4a108d5199673a8664954b0c2c17c8ab494970c948d882f08b1f2bcc5758a0315c60f44525458d8b1a163c35b4aa18b6216b42924a798d7e12d47df45f9965217e453c8361167d17e61a98aae8be717cc2fc852494e70d8c5964a538da645ca524c61505e1291672d82b51da10fa606d80d507d128f61fa91368f771eec2e64a3b827a3bda4e7c61f1cad19963328ef293930824966472586b20a5c87c872521e126f615d82cd05a239ca4d2c9a505720b2c7ab49a59d3a0acc73d499b8c2a0c824afc605258d1dee36b877a907329f45448a728fbb03140db47cf81d20a4a38cc4f30e311ede28685b48f673edc8d3418d831a111425247a5850a4002086c04102191e5e360817d096642fa1a0c353203a05ec1a047938d220cfa3b9c655204109ee2dd822b0ee609ea0e1c35903851e4636b87968eeb06242678ff904de06da271c4e30d111dce3a082da8ed7170c8a04747907220dc013472783ea43322e3c5c724951bc62c883ea8d2f3e0c1df8f808d2b087c138468f88064b6c20546659cea3d6415c8ea28cc714ec2978f6c8cb70c5c84b45fd94a60c545b345bd8a3214442bd45a18a3e14442da4551843e4b42282c5410a09151e0c281b089cb13946838c8289cb320c1b78371189e3382226c6371fad086e2c485a6809b013464e40878436021c36e404d809a03b42268d450df60f2c5fd444d809a10de1df80ec809b013427784f507ce35141e08bfb01ee27021f3c4f309ea12da029c55d0af9013602685fd1a55013627a804d17f630a401a83e70a8e45ac6a2901700a630a46ad8089081e101c21b80a50dde3f248ad826b19a510de27784f50899) (ReplayFast.packedGroup 6 0x21ec14b806b1bd11c3e2f682211e9d0b7614882dd109e2ec41108019043a004443d870f057626f478582450c4a37a2387c87b10061ecc44c8221003200447648297112a0c74416807900d6370a16ec2dd0e1e0a4443d80190a22087428c80110f3f01e42bd927a8e1f1e7c45b92b505ba1ecc44c8221043a0c7444a887b052e1c3c4de85bd0f2705ac93d470f84423b2216ec22105ba0b4415e811b05923b1c191882c85bb1e7c45b848711560b7444f84ad096222a4329924885bb121c45581f10f6622640bd81a309161c2c3a2870f0e7e1ecc44c817b032e008c008882d02562034179831f112a04bc14b879305b91e7e0cb802300221ffc402882d02561e7a40ec4b51033121c455479f832e1ecc44c879f101b088410e8699112a0be414b811b1ce1201624587ff8bde22ca3e6c45b1c3d1ece110821f0bd2213c2918511209a0d1c1a488b7039a07640ee869b06c63ffc3cf87cd0fa218043d98323023620b23e8c221134a3bb23d9c221043e17a48268347039a07640ee83490d363ffc3e688b70f3e213c1b184c1115212cc46787b311551f3645b879f109e0d8c1b685230a2208740088ff102d61dec300887b1e5a3bb41228e088f673a5c268889e8f3f213c1b18221004600442f788b3064620b4095811b0e1326f472944c183261302308c361096a07c447f861117b62264454817909811b26110821f20991b16329869f084e22841ec90e48d23226442780e90d8a22dc83f87570e9e1c443a2905d00661a42362c899109e0d4c84d904f11551a460f783530c9242948ca90a28cbb12b48c288b3091211ec4169189114918a605e828d113d1486368850080f7004400c807a84af41e4034825688e711cc83d451d808601f228bc35f152d143e449806f1045131e0f881ef03da26a2260c221043e19741a74497896a19ca24ac53d0b6911be2378e0107863e0a237c3bd0776381a20fc32317610fde245807e87cb0f0c7b543918402243a1c7cdf3077237d2010cdf5077637ea00dc3bd07923dca009c0210916006c287838f0a2e004c1c8807f0afa34d21cfc6a70d090e5636b8be487270d84827434b8c2a0bba190c209063a0e120c1c2691751054e2b991b4826f1b0c0c1408d83ea4982010c021011a240c410408d8042023409b8946811b431c046413780420e441c992291241009626e846a80430e441ca802102a600941c983e5073d0086010808d12120e3c1c984dd026d054e04684891f2e3ea400d838f00260e441078b58804b00840468391072a2e644958da108fe231c42183070d92250c42d802510da054c38487d10c5a15cc446415388fe210c0f58391072a3684463812f071e055c0348152804b231c20f893709d222745cc8521004a0a941a588df0c9a0a5c3f4874323b500860108489098e0c84217842d10390c86010848907220e4c9148321073f1084216891e8643246c2118942822b1b447e840cd88c606e2010c0cd011a045401041539f2e34d2010c025003600841c7801307261d1c09bc5b308010456066808d004a006c01080131019033609883130c0a023406681370d8e07d4294811521960c4c38387cb02a60b3c314411583ea1b1c189838f072a0dec36f87530eae04643e587a10c5217b423584ad09c2134c82a886c819b02342908025019a080c2708115036a2e4c0dc8187054e2ec41ba8863064209bc8594115811a0334270846302290c8683091a6822b148401286d30d0a195415386a50d122ec41ba886304de41843d940cd811a0a44066811b0ffe04544369025065621344148870822b046c2198870819b0a4408a8013004a04ac098831309d60e3c1ca81530e0a1c1c384877f0f3e1f4423783f7019a4aa45e984ad0bda11aa066c291022a0e7c44e8819019a437c0bc817d06410fde1088fa8873f0a4408a837510c6006c1c7851700260e441ca885110da1ffc1b584c109a64094065807b10d211ac7fd90df10e212547cd411583d607cc3ff408d8a42143c300808d12aa04541fb8691073e252c2688916873f14842878601011a255408a83f70d2212b442487cd126613ac28e837510c622e41b58313073e1b140fb84fd0f3e1e6c383878111a6054c237811b10f22ddc49f849725922542348c8490f9a24cc1ba8863004a0e3c009839508d604ac10186908f9b11ec412469192a21b0c5bb893f06261a443e4895e8d2322e44a885bb0d8613a428e836b0f52193447390d7122d14761c883950c0a23d21fbc08d12aa04544248313073e14842878601071e0e5409b86c7125e07d443c83f7171211aa1fbc1f506260e7c25684d512961d6c954879f0e0e1f2c0a982cf11f10456046848910490236290850f0c0202342f7838f072224ea046c11507ee11fc244894d06d6251c4958b990d7613ac41a808d0f924694188888c811b0e4c1ca87a906ce191c04643f78036143c1c7851700260e442bf807f1a69045643a81151f5a218c41783131169045643a85210a1e180408a8847116a218c36087cc822b21d4290850f0c021aec2f78805112e2e541fb8605022a45bc3e887d310761e0c3ac9127037a45ea1fbc5210a1e147428b83f7107a11ec482884287ef0d7c2f786bb071e0e441c9839522de24bc0fa86030d22215421d83f70b3e12b423581190dbe04b423c8b7d1211225e35d882f22de18143038896900b))) (q (q (ReplayFast.packedGroup 6 0x167c138809f018a1ff4095817d02361c2424d47bb8f7643f2410c50f0f821b2440c843310422094262880e904b087440890d0904312b425a87fd101e20760628203216d206628787c1101b2004219888e8fbb12b42578889110606243ee47ff8b3e46ea364c52304420064288801100f21dec40285bd0c021b2444988910bde1ffc7a7816b0fa11b2628885230c0208847a786c902d6254c969894e8d9301ec110821d1e9e05ac59f8e2b0bde26f436488ca90170c7c34c48058442087459447df843a087c78282451d851b261158eb48a1f1f7c4a78893204a088431e86c90f3e143c2ba880c8fbf20143ef85110a3218f4308879e900b1b64402880b018a220a405c21f04e21fc42d047df8fbe1ffe110821f06b20d8c43f85e910951f7e3ef806f10211f7e81285230442144410f880b21821dec2de860106b20d8c59f816b0ffe17a43ef480b890e202a408c221043e0d641b188090bd21ff2406cdcb056637b2405c5bd0032004403c90250a4608840118511043a14641958601139e2cfc09584d5076a11846ed866b2359201686488038a22147c10f85b5246a09c23efc07b043a21bc43987df10a50cce110821f06651ffe03d821d11c2238c45d87df8ae6482a3e0c9490f82088410f835906c623742f4886a8f83222c40b8019043a00444a087df0f66375c03c877b128a16f42b98f288f67205c3ef888b00f6088400c821d002208ac3e088c50f66370a3efc88b0a221464034806b0f3e21043bd857a8f83222c03d822100320874008822b0486091446287ab0f672ca403c47ab8a2214643cf8df1063e15ea3d0c2fd20a623123cfc21d24f51e2e30182f08e771b0489290a111ba130449a46c98c8216f20e1c86b06a623720d1c80b10120d4c3fe407b8d9201ec0d181c30f161cec48c842b102d1e2e03d81a30386206c48e842912811cee219842710211b2614681a28aa33c747be82471db90c0e92e87c1233101ee0d1830300f603642a8869f20d90d3e0fc926080f7068c18181c30442087410f86c90d361a7c36886d90daa0a240ec81d1069e12243c5890f2222087428c85110af201ec39d478b80f6146428885790386087406291110e7749ec39d88008e9713647d846c983460c0c28885190c22070c832820b0d911cee212843112391b2603d920d044234d422f84611ae11b1671b8e2d048a367232ec487024a0cba31ec019002201f2314c5110a321846243857a8607068c146880f086224420e1c0e50b8a15420d1c3030346070c42792e5113d0b767c78ee705763d420e1c1c3113607bc45786cb06ba18f41bd87570f420b7408d882d091222ac27e82dd023620b424488ab095a12c444f88a90606068c32985b30d021b1445742dd83461b2444c81c311360d740f788af0d9618f41bd87570e22417425681a306060b7434441a3860622bc0e1889b116e18a442781ef06c21cec3ab874f0e221d140d188a90982226488a86710c221974455467182320af43e841a38386226c0f7873b0ea21f0c3ab87110ea61cfc31e8361043a05f425986470ce240ec3d581a3116620b415e899b090a225487888a48cbb070c44d905d0966227c4548cbd114210ac32e88028c5318a431ec1c30c7a226a314c8b7115e070c44d869111320d548cc874b0d22226432481c311360d5436587510f8619bc33985ef095a22cc24388ab095e22a444f8189224610bc4014303915e0c0c29185110c0218a440c4671896619c2314c1c3113622dc1af85110a4618042f68221004608740fe8629109e1a4444c86490e761d4c3a887070e7e1f0c81884ad095e22a444f8189018a41c4416830b0f1622544e786990c2a229452589250232270a3c5c1c311360624838882d0616486423e88a48e77070c44d835f044208743c5910f05e60bd4416905311291a46110821f0bd118a60e1889b03fa22dc36584b50866200c44f86291132130445491970c7b0c2443d4629832e070c44d88b706be0cc40bd86490d22126a181c21f0c7a18a418146958b66031434a463d83860a4a181c27105bb16cc44f41c383861e7c44a863d05ba1ecc44c8221052e3d5a0e1c8af038622dc3cf88950bf61ffa169c07924f5070e181879f112a18f416e87b3113219240e1884f040622bc35e874b0cde1f7c3ec873b0e8a0a5c16990f9067e04644548179099206d23a5c21f0b3e09c4062889e86071e7c44a8805105a0c0c43d41c3900a20b40f5879f112a1ecc44c81c30e962074459470f84421c3a3cfc805043a203418f887b0c7a0064288851900220a443cf480d8442087417582e90d3a073c7ff4805844208744028b29112920163bd88af0fff1ecc44c88b3052e21ec31e82210ae61c3e2de8f528c7b1ecc44c82210ffe0d5c42788af10f618f4416877b063a22cc2de88950ae60a5c76882cb024a39e231ec87b115e0a4440187ff05e60b74110821d03e601ac3878895139e0c7c45288b30c0a04c4361863c8e1f1ecc44c801900220a440a6807910f6200c03587ff05ba088410e82d5052e0cac6f7870f1ba618e41238dec8667379c1998dec8fff1ecc44c835706b2213c5d888b685bb0b742f687b3113208841ab8b3f059a0adc4278291024a1c3e401887b04420064008882d00f201ac6df42dd8f662264110801900220b7445b85ef11660a44401870f063e0c8c44a882d00f2) (ReplayFast.packedGroup 6 0x1b34273807b06d6088410e821f04ae3edc71c8e3d1c7e08ac13b833b119a1e2c3d44257818a2452077c15900a21b041bc87570ea21be43e1834107ae095c04f8439018a02e448684ad00f6008c00c801f002212bc0fe890b101e062406580ef00d61d1c0ff92c4887321ac42e80bd085e1ff212bc15900a21b041bc87510f860d041eb807b043e09c42cf825710d607f4437842b8b7615d492d4257843e09c40ac80510d820de43a887c306820f5c25687530e560884288851f043a3edc0dc849902fe16d412b82e905e218542de927b02d60cba12bc18900f60874184842b04563c8c1f88257078a3c82215c8c5095e230a208c43900f50f5e03d82731096222c3ee820105250de6110821d06fa0de42c181f505e6222c3d0884086831b040288237043e0d04339859f04e2413c43580c512190d060ac807b04e6191c32488db10ae062446a84cd05af448c1494153818a2352028c23702b2065c888815300a20b5c0bd88d1219e237216bc159046e065c888815300a20b5c3ab87e120fe23dc1a086bf03e212d438642d782b208dc0cb911102a6014438882d70e8a1d3c3ec907f0683087c46888f70c921afc88d87ff092d0b5e3a6871102b208dc0cb911102a6014403d82730a22147c10a821d043e0b5c3fc888111a223dc88a90a5096a446c12d8bdb07ae027c019810111e609c414985b511f603a42138bed11da1bbc1ec86dd045a3c8a16bc7110442087c83f87510f860b5c46e84b522362f6c04f811904e2167c33a85ed137a19c476442d7a0fe1d443e1911500f619240f786c10df2087c1a384b51116243416b866f0b3e09c404f80bd102e032c03780ee85af0d1c25a81970046087400885ed052e0aec2f78671118a2514729899b025501460a98159046e065c888807b0936014426085a10b3e0d0425982d711b623444708cbd03de16ec92d88d7085615cc404918511c50d0603d82730a22087428c8f271dce091c7c68293230a15ea16bc4b305ae23ec4798cbd084623b216bc4b302f619242cf807b0d8207bc83f87570e9e1d443aa87450f861ef488a90a50cde1044115827704ea0d0416b8cbd1271104610e82bb1d690d063b886c100f6088410e822b04ee09d416b88c9123a273c2769117082224b4236836685af01ec360836b04e6088410e85cd005215cc1b386e70526180c096918505e2232a028c07b0fee220443f888f0d8207bc83f864902f616ec1a083470eae1d3c3a8825d09661dc439887450f86220c4449115197a1684442859f09da034c88b84110fce496c337836700a214ac16b449b82b2065c88884ad09361924322834711011916256819702b201ec288821d043e130425f85a10b3e28f43488f231dc63d0447d88f304ee091c308c6bd0f75168603d8273043e44ac13844c18a22087428c821f1006168413880f70c2249ea24dc4ad02b2065c88888d111c240743ab874d07ae236c25f88d4868f41fc3a887c30d8205ec10f8b1f0ffe42fa0a9c159046e065c88888e502a605644808347209e25221a3c153068e05ec0ac89010a22147c10f894f0d96407485f8757013e1d3413885b5197a488c49e449980f6056421cc27305250d1e4918423129d054e110821d095a0d1c46689cf02a62524258893d122a10e44918427129d10e625680190a320f641da826082a7056448081ef1126056448080190a22087428c801102a6083c10580790afa49ea0a9c221043a273c498889300f609cc28c85010d3a1b540a28953129e0bcc3028152868f056448081ef112601ec10e822b05fa3c8c1bb87530e9e1cfc398860d0fce24c44918347127a0f6448a4347896211ec4a4423782b201ec110821f09820d241a3849b0c8a1a6c0bc81cd030e1b244808893119a24f443b82fd03de08ac11b870908721262384c7890f1a1cfc3ac860d1fde0dfc49889490d8e12044a9423780f61b24449849b119a08ac0ac89010442087c1a3818710ee0cc4384835d046d10e625684b10a02252211bc21d043e3c1475a8f2b046e14d47e384388e130cc436488930936233410f83cd00f608ac0ac821d04de1c547828eb51c7208dc81a87088e2b1b24110821f068e061c43b815906ba2402364c1590442087c1a381870d921c541af88588e1300d43844793806e44ba38ac3630d911c2603d8273043a087c14980e917da02940448f068d93056403d86c90e2a08ac38446c98442087c1a381870692191424d84c1117a230c36488528e2b087475a82211e16126c0ac870905ee0aec15c8f151e5a399419283270c721e4a384c221043e0d1c0c383490c8a1304440888910961b260f784b30f2e1ffc851469183de428a0acc29102b117a614b8f0a8a1f088410e880a8937088410e821f06920d1c35291dc82b3143c3e08159104610cc4a7415990321b2428787c10936206c0ac89390982238434885bd0bd11a46110877b108a01ac18783591bd21eac14b88c882b307ec03d80cb09ce0884288821d0a3217a42bd877b108a01ac18781591baa1a6411588c882b3211428c85110af601ec1b58221004600447fd831f02b2232408c812b025e1c54348818111c117a6110821f0f3e0d641b188e10bd221ba24dc8190d92143c3e084331042205424d88110f3d126e257864700f616ec35f82210046144428c821f002215ac2bd877b0ff620440fb880f0f76)) (q (ReplayFast.packedGroup 6 0x160c803827e82bb0b5c03d825d02f2139c019866106d6088410a8277045e0a5c76481bf034a1b342c1874f03e205740bd833d0b661fd43d48f550c1214d47ee41f18b061d3c3a2807b045e08ac019833f0c9607c413cc5b3110507c61108ec90066198410a8f550a6a1fdc7ee41bf80f608ac1eb41a580f608ac44041a183fa07ec0f8885905221ff20bcc0c9118a01ec110821f0066413446e821d111604b611585e8819310ac06488f710d62434110821d139e24a427581ef043e00cc82688dd02f601ec2d98271013e02f440b80cb025a1d5c96783770d8e0bcc34c8944825b00cc03d836b0442087438881cb034a04b421c40c98442087c019904d019205e40ae85b304e202f40d088570ffa0604214886720e6217a0d0c1790442087c019904d02f605f440488db085241cc46b415d8442087c019904d11aa05ec42e40c988560d04215836700f60b5c23685830eae1c443a786cd04ea033c06880cb037e139c080821d05ae01ec13a8cb904423c2c13c80c906e2087c019904d06d609cc01185190022235419d87a90c060bc40a281d7027a057441b811b1cc9040610e8eb504423c2c0198661042a087c2d982711e56027c05e85890a6a06843f985a7020200e439686e088db10ac03d827308da0a4c273842b044208744e7803300f60dac24885b311d207f42c187530eae1f2c0e5812d05d20bc4179869d0d4a185482784ad0d0a17b44838bd312251246273842b006601ec1b582210a22087428c821f04e2027c07b927b0af6266c34c86150ce23fec1788689025a12b4373870b0e9e06942c1885888db00cc12b888288730bc425690b28857006400888050a1e0a4403c85bd0f3e2034445434789ce01ec1b58221043a1b342c187570e9e072c23687a885af0b5c1a3888b07af223c148843310010d1e16b8221043e00cc8268291068e23744358357043a087c3d98f04868f0b5c110821f00664134148834706f323842198808868f01ec1108019043a087c00883d700f21dec40285bd06f2087c4658347119215cc7a243d780f6144410e8519043e0f5c6e88dbd1bca08ac12382430666378c2bd831f068d0f5e03d82210a22087428c821f0fbe3abc2bd850f068e0de611582971e050d1e1ab885285af0b5c1a0c34111d10b5e16b834706a60d9e1a0885c868f087c76182211e72087478285190682220c12182471e763d147fd82bb1e8d0d0612b803285af088410f8033209a235412bc5b30b4108de15c8e6c82b312cc87f40ef8c0a04c43ea405189d613a4493403380a208dc0ac807b042a03bc24c80331102224c43f84ed0d821684324888f0b3e16ec16b907f03de095c3a7875124b600a43a283670f86152c337852b092d0b5e44981591102126c44583d703fa428a12bc4b3068d00ce24c80ef00a208dc0ac8257032e444416b85a10b3e0d0446888fb0d7a00cc24884b30aea0de2019c0e9079a23cc21588f7096a07c453c87130fc644fc019871b0edd10ae05e84bf1fa2128c20143418b42167c05e83cd068210e421588e1068e12b42598fd1080624e4251c69b089e128a215c1ef085601ea24bc38b0c924454852866f0ba6162c374913e887341fc3a887c30e9e1d140f786c1071601ec10a88dd12821cec3249115214a16ec92d84b30cde174c2c5913f0ade15b43744341a0fe1d443e186c1043e125c25a86470c92238446d84270eda13147a142d782b208dc12b8197222203bc03d890103de10e42d042578932095c43b8645129e10b44a44257846e056412b835f0681095e0778499046e05642d0859f0b9a095c32282d711a2236c46e864703fa13f485142d78a2214642be82d686f301ec47d88f30b76184216bc64904ae16842cf8019043a004493d807f05ae0de485184ad0ce704946d942d780f623ec47b88f30b761af416b85750f750de603d86c103fa0de44a087550b7615d43de925c8ce3498c47b81f7106517360ac885910de126c216886a8983117c70440ef81de056447440ef846e220c0ac807b04e60a4c10f85110a3e16d413880b9222213040ac9111122a2354486885d096a0d1a028c23702b201ec139805101de173442c8645052517362e6815922221044322c2050032144428f821f017209c42da84d90e9636cc82180fc8b9b126424dc20f0032144428f821f0022126c05c82710b6a1d2c244807f01f9126e314815900f6087442584c110de16842dd859f0aea3ba47948243060511b6301921681df08dc077846d093625241aa88dc893711b40ac911100f609cc24d84ad052605fc0c4835109fb239425788da893711b40ac807b04e60a4c0ac91110a22147c10f80b904e216d412b849b06be239224dc355093624f2276c89306aa21fa24dc6cd03fa193484587850f3613f2236c15912020d061ac88d084af0624266817e81df014411b815901de240442c88d111ee095c16bc07b04e612b425788f311d2062416b425782b2240435f864900f609cc10f825704e2167c89287e10e9a422c4798189099205fc1494257818a23a2077c051046e03bc472887712920d0412b85830eaa1ef40fe889300f6087c138846d129e16ec2cf8511043a253c51e925b1e46091c771446d843e09c42cf889300f608747938ee71e8609dc123925d129d0d062c1874f03fa224c03d821f095a0d0404f82710873167c215894e8683) (ReplayFast.packedGroup 6 0x199c281415da2da44f42f841539b1a372a09ace89048e3942096ceaf24fa36f2082c1f525310406253868e81df2f9c64f824b18f503760ed873481a3088410e8a488197036c59a40c98d86257a053c65324a9008e363802281430c744e4407b87e20f7a03cc4c523810146009827300f60372019c4b323e1008e18c8528803f1b1c05340198616461a008c3511511002609a88830066032400880ef23ca02e407480d10012065c03d85230442008c10e821f00323c147858eb51c723c8c12e825b006a02843778fc9003e273c028844b0b7a3c943f282b905763c9c73284671c55007e09a801f1181006609a801f1182087c00480791d8603441108ec906760ce403d827504ee032409a80190066136c474890d03fa0d1a03cc07b045a032400880b9043e09c42cf803301de479400f801901d2034400481970a4608840118215043a090c1238079139e014422585bd0e1e3e2c7a28e49071a041412d80351a8d01e603d88bd119216ec1814051819200cc110821d0c2a0bc42708fb6803f034403d8009044208740968135110500661488011803e0344004807b044208744478011025a2322008c01f111e104400480c9003208740088791100a16f4169401f80f6007c06580c90066104410186d30eea0344004836b0442006410e80110b76054c16a89cf0f22201402885bd00f21e7c4448101110e20ac0c0864d0d8604c430281f30fa9054e09a88c10822007c0a9803301922ec417980d1001201ec110821d052e43e4785874904561cfc90c8433110e222c24184810655054e06480330822080c369877501a2002403d8221043a04b4444401f81a20324019841104061b4c3ba88150c9a206c004807b04420874400801f025a201a09ac0c90d2a00ca068c21f044200cc82680c902a6088410f8033209a03441384009801200cc10f80c9017209c42d9829104424134474835111a904ce06d872881df004c019821f019202e413885b30a46144428f85191f6a110c067c4cf02fd0026208800900f6088410f8033209a032410186d304e642c446a4009806603242088bb105e61b4c101877500f60dac110821d0012206c4478939019613a40c080cf1192273c402892d108a04c40f9806b21d5033e03d82210032087428c8011052e08ac75882cd05963c4c7308ffb1e22094c3128dd28013104401980c917621b4c101877500f6088400c821d0a3200440048801102a193400f8807052e08ac75882cd1e263fec788857304a6207c6e9877b00f1007e06480330da6080c3ba881509d201ec2dd8bb105e60dac110821d139e1e44409881f0c0a1b0c2b98702801301ec06482730066104410186d30eea42c400481330c4616f446086c300f6032c2dd836b0442006410e8011139e20140288079003e07cc0678889110e060432680ee803f20140118019003e00443a341339226032401986d304061dd400487911181040606488910f2221f2004c01300f6032c29185190a22147c221803301922ec4179829702020574441829700f60dac1108215043a087c1158ff519623c0c7588f0f0e661cdc12e825b066a0894111838b0e7e072c16d81350266182c304800882bb01ec065803301922ec417981bd03e605741158ff50e820b620aec8910ef620aa080c60702ba00a4080415d80f6193419b827b1111040630386c300f616ec1b587e90e861ce418288828193040431480c8820305741108101043a068c0bc8ec91e1606947a941a38202057406481a3043a39947298e99034b091c42541798202088410e821f0066413442b829710a6273c43084eb02ba03240d181a5067605e4148885900f621bc36585bb06d60abc8cc874f0f52212c301927b05e204f494f41a58442087c79c82371d8505e60ae8101043a212c31e927a82bb088410f8033209a040442b80c903460d4459f88590522409431e87fd109621bc244863b104e033c43941018442087c019904d02ba05e440481010c7a20041ab879e8347008c0088489025504060bc815d019200cc11080230a32004408084890ff604ac08d8e731ca60aec7fe87d0820305e40ae8221043e00cc826810082f3032401984d3041e1484019415d81920574812817901d214640d181a50c7a49d43cf41a5806603a40ae8279034703240198211043e09c486192348343082c280417b8da242a20bcc15d06ae05e2067c06b019d05e60198221043e4134064902505e607b403d80cb0046087400888e102f222ec4e788050a1e2364095883111c618140988b3f02361b0c2f691be82f300cc110821f209a2384064887f204a0bcc03d822b1fea1ccc39f860d08f62362067c57306650326110821f006641340648179019e0a440648221043e00cc826817b086620241ab87fc82f70324110821f00664134470835710dd033e1a080c90442087c019904d019d05e646e835710d5057603d82730f9d04061ab8808819f070c067886f020209c4219885d017a068a080c5b310b903462d988d4819f0d74064c0c902f2033c068803304ae2302068c291100e10cc46440cf82f2068416b8221043e00cc826815d10ae069406788d105220de2067c221043e00cc826807b019e08ac43f40cf8442087c019904d00f6160c0bd875711aa071406580d1019e1c4408041a58442087c019904d00f616ec470415d844208740ae85e882f7))))) (q (q (q (ReplayFast.packedGroup 6 0x13cc27a8d4118be33dc5fb814f028e08c43408a43074a291a118c18308c2113c62f804b19ee047c5fb814f03aa07840bb80d3095a07940ee83ff0366309407e819b01d6255a0a3c18308c2113c62f804b19ee047c5fb814f08be35e40ea81e102ee034c25684ef03ba13c4330866713de35d41ff81b2823f060c2278231192e08c408f834104fe051a118c18308c2117c1f3804b04620e340698183073a0e6c1de844f08c2117c62f83d505790ef602c83f720a10e360c1845f00960b441de427f8306117c35086a9095a167c340846107ce012c27984f109ea124c5d08bb5074a08c667882311aa5051e0c1845f0d421aa425683410b3e1a0408f818308c20f9c25681d503ba322c64887db036609fc0a343418306034c1a083f1071a32441c68c73095a07740c1846103aa034c1ff81b307bd0f561c6818308c230f21c6c18308c2117c025838d18920b1c637438d895a07740c1846103aa034c1ff81b307e2117c1f3838d03360b446a989711ad10e361688c368683047c0c1846118d60f9c6a7845f0d421aa4256868101a623bc0a3819d1a2d047e0c1845f068230e408f4341871a19ac1a0818308c20f9c25681d503ba06cc1ea8d0f19160f7e13f897087af060c22f811e87ab060c22f843f023d0e361a0818308be32b21a0c38d06810ef61628d04871b060c2308c3906ee199c1688c6a86ef060c06983f308be0f9c27784f109ea354c6b48493081e26fc5ce80bb096a25c21a0c18308c2117c02583411a0a0b146374341895a07740c1846103aa06cc33382d1030611841f380d309de13c427a8c5718d60fc462d8493081e0ddc4b8426d9f921ddc13641838682118c0c18d3b009633bc1638c8686f30b346764377896a2e721a3c14f18150d060c18c870306314c02582c519dd060e1dc8183066b18dc2c0418387ce060c6a942318592315a0c1c3e7009633c41618d0c82570104095414789e613d42f28aa2823f12b40c18766810b144c843404b823e03b402582290109047e025811f01a612b427984f109ea19042ae833520a230cc97190590a8211ac225801d07da100208fc2290d6a1aa43508297089a4ac2025c4ef09e6047c025863b0df9012e0258bd9023e117c6438147079203b20a3cc8717b20f9c1de8c8a8097012c076834107ce051c1188d1f078e2fba118c04b01da0d041a3814788be047a025c11f08be0ddc08f84ef09e618ec24781750572012c1e58bea809714bc04282470a9a13cc27a83bb23aa0f243ae8bef17be051c1d885df0096005c11843778ad6334408f436785120a4a1a3c3b907822faa1a0c17509de13cc320848e823f460c08f433f87aa001c21a433589de13cc3208c66857b0af42308c6a857b0e2410b86a10d5212b434084f309e213d429a8461089e31bc6208c5f0cce15542e882bd153e2ed215ecc5f0926316c8dc8c430b123f7208fccc5023e0af419a82d101da13bc27a89c101ee0f2c605433581da0cd466282bd048e0cfc07f91a908c2342a19fc0ff08c20b348d48d3a857b03b4662811f049a0af407f83350a9a32b419f8341190e0e1c134826f18ea411465343418b9e17446748c96867f19ac64042bd995a12b415e424d995a03b406984ad0d521a8427784f109ea30e43408ca71382199c2e480bb0151047e0768335095a07540ee833f023e3054051819b023206cc1a0824d086e31ca1a0c34107962f621a0c4f309ea0ddc639411f81da12b427981d503ba13d41238341186e028c0cd81190366113c6bc8103023e0d1c1b38c0b0df6354c1bbca5f074a29821b3c06d23950d1e27784f513e210844f6411f806a053408f86ff0e42089a1a0c2d11ac90cfe076833f048e0d0469d8c1f05a2028a1a0c33f01da0cd48d4433f895a32b460a80a3057b046415e846b232231e219dc97b12e612bc4ba43398ae215d4533433798e20c9a126c22919c609345ec427f8dc630f20bec1f502f9060e333866b1a2d034e25680d303061aa4350868509e207540ee8463036a0ce419b418381a612b427781dd09e213d419d817f201240ca069c4ad0d5213bc0ea81dd01a62cbc13f833f030606da13fc6a90d42077481f826b0d0d034e27780d3068226d2069c4ef09e22e0432684f516e213cc5bc81e10d5e0a341488b8715fa2d1c56a85b901a60d44365830921ea4664589874f0e621d1413f90fb1fd50d0627784f51c150cfe27784f1067b0cec5c58b8109662a4219dc33b152e12bc547433b896212d45c24339884e2a4c2588b82866f13bc27884f516de2dc42588a8a866b14ac2978cac8667127425042db8626494a077cd2701dd0b6650b89e706aa27a216bd2b305e105f609886de82b305f40ac406380c6384216ac0db1c76106c3b584188397072c0d942d383fe412c0d84297845241242ae92b084f73bb415e8ec884f3038c013427789ba1a2213ac0b522cd019e28c855d0ab6019c013425d8d5a1a7c321425b8abe4b5a009c0130be5095e0098aa0846f004c923410d802604320e0c013038106460098190845f004c2a3418580260612116c0130c1d08960099092843f004c65f4215802639da0f8c013223d049e00981268183004c06041cb8026434a0e2c013211d070e009868a837f004c80c41a58026193a09dc013027504e600981388287004c0a140278026009a0d1c0130a49060626f90d682f3) (q (ReplayFast.packedGroup 6 0x2400986828bc7178c1e583c71ed9178e6f983c51bf5178619782ee8baf27fc57083191591174e1e58dc68ba30efc1e08dca89e713cc1d04099813212448d145cd87e644e22dec7c90c4d16e66d18a248b5327ec1868a048b4f0ebc1d8850922b90ef616c89f6860345641de830114410ef61de91568b43147c17645978a3e42322c6c501091d1616361862c818303540604579815212d42578aa689eb13d46fe456f949a046c554456d8682197a2acd10523c63bd22aac1e52205052e00a814a8a9b012c1db454b89662eea2a3c347047114ae10081b28a53147c08f452580960ec20eac6cf03a9148e38c861b034514866a583c50cc90ef61de83071611147e30e86190345143e2cb811e8a0f1b542804193832602aa277c4ef1c8d052e00e814a8a0718cc31f811e89fb13f470183b91c0113f61e083c71f0113d61e38f6e89e7116420344f1878a3d82277c3c51c8513b62728be30792344a275d29b0d2d13a679e83c51e7d139e27484e71c0d13a627383c11f0d139e1df83cb1c05133e7b383cb1be1126e116864288df11bc24d8f80897f185432142e78aca0b9a254c6cf0d05128e23e907a894307640e881b4893b1a9434d8642835b06b46e283cb1de106b61e283c71b9506a60d681a90155126e7c383c91c0512667b482d11cf9125e77483c91b8512460b08171015511b61648eec88cf061405544578216009a225c05523cd110e81c8bec832306442534439885a10e221fc34b05de15642bc443988422c6a21ac6ab095110ae230844f1d090f7e01a912d07bd0f9e24389c087bf00d48bc408797da021c377405788b2015a1a1c34304e1015e2c0841101f60f7c02b816506de0dc400b85410afa1454154836d07ce01d41928f4e87cf45ac1ef841101f6015c0b286a31fa20dbc1b8836d01ee03a42a0920f002e11a431c85f50bf606cc152842b07cd015e22f805687cf0f9c7a4442b94fa2d4202bc46100ad0de62118421178909362118a9a80af076c2a0920f00ae1a942ac824d06f1015e0ed80570d3609342c04057882203dc1ef807500b2015c00b916b0a82010c7e8844f08f2123c32087c7085610d221bc59707d910d60ed811f0afa10d481383451e9d10d600b80150caa2d12215c1db023e195c7f482a91e9d10a62458080884f4a741bf441b88362e9c21289de883710bc91b4411831e02021fbc65303290cfe29885870716124c2e887a70a0e1da4372833e87cf0e1c1848b5087bf010c03f818f891616020c5c18f0316009a1ebc541241e010c1c643d5a38a10942178adc8137026c1f543bd85fe0c6458b43bb83a2426206cc20701b202aa13dcbbf04f6394a1d2c3c720210e3627f92c2870f0e1c2168423130a13fc56e438795d6261c21084ff15bd0de62a0857e86ef14ec8ea405180a20a221a3c06100ba02aa0a8c041068d018e0f7830b02a1012e025806284b7012c12d41cb8096072a1a3c04b1fe10d06025858c857b012c5a7427f809619e2126c04b0b5108c60259176842f012c67241e78096486a0f2c04b2409078602592d883bb012c3f641d5809645f20e1c04b1a7906fe02590288307012c2f1417780964432088c04b0221059602587d682bb012c0e14147809606fa083c04b020d047e02586b68157012c0f340a58096178405540078096018c1d94003800e000c05240ff80b24212069c5150a1a15f2051c3fd1fa5013612282268097028c0258cad1a320b2c0698c6e8097012c02680ff19020b4422e8c4c81ff0b3416780d3187903b600590ee81a7012c22e804c8147012c22d804c8097012c0a38ca10145012e05180ed05f2012c35781e101a64ac411482ef01da03fc05184ad0d4207540ee8fff036a0c2c53740ed8096047c67780d301da0f245f083bb02b9047e051814d01a6012c35084ef09e61abc0b240a38306117c0258177023e034c07692b1048e028c297803922e233ba051c17700961abc0f080d303064ac411482ef01da047c29782170a9a03fc051846908ae3ee460c8cef19ee33741c391d50e2e175c3ae858519e505de069818302ee33420c1c183023e0b1c15f8d188307047c02583791a0905de162811e82cb117c691411f823e034c0258c7d190e117c656824d182a0b24051411f81a603b408f8bd90df60eec645415d8df633c208fc0d3023e03fc076804b08c205741e48cee82bb034c08f80ff08c203b40ae82c70792321a0aec0d3023e03fc230846301da0f2469d414781a6012c35086af08c6190a08fc1d503c201a4025811902ee034c25684ef03ba1abc278811f156a06d44f7411f83aa0784034804b02ee2cda069c0d303ca13bc0ea84f50306047c0a383ff01fa27020a3c11f030611840258165028e08c46024147828e012c0c1845f08c2047c0b282bd0ba20f5c27784f303aa07840bb848f0c4609fc2f887c50dea05741a08c5b23721f6c621901b182105760a385d109de060c27981d503c21184025811f02ee123c3118bf3237205745ee43418096053c67991b90fb6333480d8c18857b34141a38c6e846331ac0a78d0082cb060c22f86a10d5212b4340814703aa0784230804b023e05dc22780d309de077427884f513de06cc05d83f304620ddc3338165137d08c60c1846103aa13bc0f0804b023e05dc528414783aa07840c184610096047c0bb844f08be0f9c25686a90d42) (ReplayFast.packedGroup 6 0x82073c01701ce043a39bcc7b0566336a392cacb06be2bba38dc3b91c25168e91e924f12d90f967b683e51be5111601b85890b45025e04b80aa834f048c0d3804b004d0be62228ff285ef0bdc17c47199a06480238ac5f70bfe068a37fc0bf0162089237cc1e7018d0b6634b8a2284eb09d418d82d885631be416382b11b7d1be66f782ad1b9d1ba603282248b731c542dc43bda58212da16cc2d9077a28ac1a98a1e84eb29ec13a4195802e06521a3d1f5068d1a0e08782a48c4f134c34446219b3a391c1298e2c8b8b147c1774347a3a20ebc7ad856305dd03962e280e50511096e08f825b0c41065600a8195068d0c4e0a286ea85f7065402542f985f2281417d89f885f30c4c17c45b98e321c6a2ccc5b9061e28922cad2851dbd148610f81328a070d1c84244998966274a1adcdf90cce37f21a2c4991da90d0e08782a685ef0c3c18882f68667087c20b42e7a4c20dfc9138bc284eb1ce4595835b16d5029605283710649064e2fc842d16750296052832e82ef273c24740a58c7602920a8c737076902960528081051a03ec07980f7254a468c94f83250c2a064c02081511a2a04ec0bb8627054e458c13841938102029414680f7234618fc2cc8081064a1854052828d01f603cc07b92a523464a7c0c980431ac2009c3138165068616541a241938c7e190404083250c2a029414680fb01e603dc95291a304ea1484171850303260cca13ac32501020a3407b92a523461bfc36e8333234201fc17382f103ae09d22ccc2710d061664374450385c602ac1a181948667165410b40a58c760292054cb5106ba0932052c0a900b601fc0208aaf0c1e020407d80f3234618fc1a0847d0df20ed494b825b06660fac05283f508d50d1631f83450a0502a63a1804323464a7c9528027010217a41f892290a8a16b4116848707f616cc135828d05e601a4230863f1b660c948d0867922261c241268b510e4a02a23a2cb51049a0d841bcc379175610b45d347438c8213ac6bf82cd0ab11d061a0849484f72cfc13d45178a2e2d341b18a7e8a2f0d7428b473f8d323ba239dc4d108151ce653d8a868e6f409c12d47358cf619dc2944733813a3eaa34ac1d70d291cae28490688cf30a9c903821685cf0b9c8439295204e047a087c10f0cf11c96365829a8e3727e417a89fa8dbb062438d46bf8d7e1b7238dc4c90a550ae67448edb05723d3238cc30f15491c5e7848ad70ae22b62287c50f07d50bde17b8a1485f30c3c17c8aba806749340194715861e0c2417b8a0c8e271ab434f8cb68e1f0c3c1848a208ccb1b4c332470d8bf61ec22c9d20703c9143e2c9850e8e172b5c2168ad48e1348cc51f842114991c0e94a84fe8d6f087c27f456f8b12110a2a5cad315ad07060e0825c815309341ae856f01521adc2a546ff8402419a37dc3b91d4915be126835d0eb615bc5e28a4d0d82472237cd18b2282170c09945a98c2216a41858313159d07560ea83248ddf1c9457d46e98caa099a019c11b00651b9e2849152893716bc24d46e58dc6125235fc5770d7e2d9a36ec6bf1599196e36786848a530dc429445fd8bfa280c36e8acc8bfb196c2fe46e38a26142c2be46e1a34633fc11245eb8d5a1a9c2f5821e836327fc55b82ff1591037610081b90362076c13f80dc849b2a741268aa88dbf074c0d8433986722ab42bb8a648dbb0c6457846c98a8a0fc489d46bf8aea15c456746b78af21d6a35aca9316922e1c8f08b8e8ae72a4c2b98a948d5f2a4c5c7836116911aa628d87b68d432ccc5988573157d1a6634c82cb056639e234ccf5305723a6234ac1cf036115e627b8578845f002411743d787ae015a154c5e705510a5e11482968acb159408f469185960b3474643ed880a0fb4262840a8c4f4684313468b8d160d7c34842b7859a0adc76745b986160c2450045a18b721a52174c5a1043a0ba2186c699061a0c2456c4699958e0c445a54697862e0c5452045b98b720c5418d8b628d2b2b2c576831914011a461b18a828d172aac1ae8b64844b47f411244f189e23d9a33cc113015519ae18a82d90cd519c67b083b91ec509f613e837a869319c41a4466b862a19ac50f46758cea0d741ab8b268ceb2a0c1a88a768ce348b41b0835315890d2653492ad14b50a7e14f834880230044539466f83ee2882335c3530779148e1e08f6a8877148c08f40d986be10ea05aca3b040e0d1c06c9000815b02b405a802681bb062406e46658ca6047a32fc6a70d0d15b61df8e1281bb076c06e81870ad90d161a282168caf080405d80fc8c9f448c05d90788c97192c326c64d1dd2093c703464d84a209546e1464b9ece3b541298df08c5b18b476a8eb504963ba2316c62d04a2090c79446499b5e39941228e528c8b2f9c5f1824518fd190e1e08eee89230dbc248463d88b6102a14bcbe7052d0a7e14f83248c67083c07e462d9e2a091c7b3449180fe062c24841b7801206dc0dc8041030910d60ed843485530d1408982a88c53118c14a462786e204ec01380ab02260bc20e1cdf91eee094c76c40c181760804802925920f203f40e180c08c4b41e4295461d825e041230dca0115960bfc55c454da0f24014809854c8c230c3c18483111451183e0218bcc8c1b41b4247460b8c3615a2304cf171dae091c7b646038496094475b45f384863cda2f4c5452275179656d8ac68027))) (q (q (ReplayFast.packedGroup 6 0x117c103833706e2058c61c80f1017a1a247e9850d04f632cc08782a71bb6448419e4163a02609345a8835d03c902a6148918302ea058c244847f08b20bcc22f8207066e0dc42f2901320f2149405484e68ee31afc1ae83388bcb02f461c86890bc90f5e2a083d68e6f3be41218f3287af4abc1eb4565998e27a211bc67b0cee16ac2a1859707ca177c11b423b84761584813856487230dc41c88b0f19d5008e01189d08df736bc74c82531ca519f65088b0a87870f0c70c82511b9111b637d846d05860afc77d41838cb21ccc7a7836f0305199674c8e531cda36bc713852f01150b962fb86770cf608da008c2e50021126e2d5867d093519668838344899303148ff42fb85f61cda067c189019d0a5e2e1829685f3132417c445786da199214fc22108ad026632c829e80271b3c0094095812a026230ec2ff0c391da61a28cbb1e9d1cce1a28fbd1e9d1a5e0a5819f033a3892348c00d180118660948123004d052e73e8f6503363902089c73301c9025e04b814b0de1026e15282a3022640fa04bc09b012e1bc215ec3a71f7a04f415e41458a2a18640a2415d84522f9c0ae446d9dce0b1c7c74345868a1a5c348846d1ca51a4616182c11cbd0d161a286911dbe0b3c728443b8d3a10ea3a1c1fb23e51bee7bd8f648d2f0b14339c2bf058e3a72305c673090e182c33946838bf210c41a9d00f12d626841a9897a804725ec4d7896900462792339c673000d19d60f186b30e5119ce6c989c107e217667d582928b8f3a5c77382d11f1d16be22c800688273eac8e18412843f037c10f87288b271b543f84591878a1bea2c7ce8f05a23e122aac42d0af115362af91408a4b335c29245298eea11ba28fc04b0ed106560ca9000804300841e283c71c3d069e0d581a689472bd457684b514cd11ce018803b1b4d09061708240882b0d4452c44138832105c071928285af13840dc4007800e0b5c26a879908250b5e00384132192001c244848708f61d242d791830dce1aa4881926f0eea0ed407682d68827001c243860a85cb40b488141e183c20b921c8c36d06de0042172c2cd1c3e091479b41e1859a094c1238de08327121c2c040219c1e0f2c7ce4007800e190400380210ef60c7c148838104de1d248b2826b1a6a49bc0d6863b08fa364c4e087710326179c2c8419385660b343b8845d01da100c1da84150a2a1a0c2944151848e36a2010c0070c8209bc3a49165000e16bc13582f31a6a49bc0a88021052641e423e848b0722064c889834d0d4e49bc3458517085a15e4380858f16a2032c6ed402181ca11f431f81e100420eba0a8c4a31a69004641c8a7d002102d63a18292800f160400385af0e9209ac05a832b05ba0b94881902d08fe0c9c1b683810706164c03c81511a690b962c080b506561d2417242f1885e10b44c342e5835a49bc0b7877085bb137c2ec40b586e21d2413780b520f2308480a823108fe1e2a0f2d27b196609ea05ac371000e16bc13780b5220607941c1831d0aaa164c22d840308261e5a0f2c6db03c902d63a4867501690b5e3b881ac816b02d418e828b0706002400385ad0b62147c1b8874904de100c2478149138234d48e183a908260b7417840b584d60a4c19787851381001e05a80070b5e1d24135826f065e1b9c82c847f05ae081c2a68d3485af0c9c197829302e6270488482e501c9001e00380b58522364a003c26f0e9245942d786e720b209ac197847301d20a3483c8207202a19cc05a80070b8e0b5c1c344738d52440c149832f02de2704235910908e603922ecc12511dd0b5e28b927a84f316ec3d640df81be09e20f2c29306e617642ef82d703c916be3c484870f1219043c682910b5e1e242fd874904d609bc83c903f24de19d40bf8ac1085a3af233ac1ad24de11743b8402181ca00822d7c7890e9209ac13782f30f1a0a4483c903f0b5e190483c85b324f649a433a817f166210b434b4675895a138438086748b5f1e3414685af0e92014c8e18d34830b00240bf812903091e6e53f835716451e5e41f848e8f131e2426984890f231e6419747898f120a443c6c5b31b251e2e06b83b11a691e26137826b0e9216cc19781731f5e404c149878581ca442423f907a873f1a7c1cf460b89120cba16bc293050e0b5c193459386da0a2c2c942978752182a11bc297046d1dd616982cd23ad1dc616682cb23d516460d682cd056614a67ac83c51ebd0fd629e92ae85cb0a1c142823320c61ca41fa82e4893f37ac78682451d950ede6ec82471c1908f67e1823d0a510b961b886e7076e40340728fab05ca164424f80aa8bcf43dc7de85e717511dbe09d82f08edb0664726476b9b3e376a3b4c48107611d9e0758e2e855334b415442dd8306095a15bc2b705b90aa611d854705520a5a3adce5b059e3bfa3aac7eb01491d26841874785221ac60ba80a4856f0adc77d82b31eb910ee35286ad0d6210ea04dc59101351d0e07289c08e733b9c729819b1c5d09566cd82551c691a5e5a3928115210b6634b8b5506360b621fbc23b052e19541148be7047608e42a38297002a005c1fb43c3849e095477c42fb85560afc63b4139824a04e2169d1ad25123e641e18f9c827304e4169415182a2005400b82fa8c87118c34443e58a3e422209cc0bf016204e482340e181c2190c6e240e187720f1c6e3402181c20ec200dc3e50036) (ReplayFast.packedGroup 6 0x29a20a1c697029639140cc8e86825f10ec116848e821b11643cc407f854a00443aa91a3253e01fc8e883470f0a0164086883f068901fe1488b5100221c240a1831503ea1d54152813b00d201fc93281d902c604bc84a837f05ce1ae4309823683b30c547f784390ea61c1c7f2407f851a44a41488b5100221c240a1831503ea1d54152813b0c1e016c03f804103b20a2474482d124a211f455841438022468c3aa82911f5e02f4152813b01d20d4c07881430c1e016c1d984ef0a260a2433191cd09d209ac1f6414380224a7c8d1813b01d20e1c93286ad0d3e010c65b814323d90d4e0088755054a47441a380e9051a4a541c342a585222d440088709054a0c5419bc33715d6108c56e4337885a2192152c2a500221c24034829116a207d484087070ea63fbc03480110e120a941488b5103ea42043838753011a01a40088709054a0a445a881f521021c1c3a987050efe04c45d1868d22f50a968cd842d066d018e0fa835d0fde018a13fcdb5078a36c20eec7891de107661e2860282c30d4c2178b3a827f04fc36586c1171d04fe5a486bd169900fe01f85c3026610a201fc13f0b861ca40ef81d103b2105c1d483ad0ace04cc33a85190a2a144c284827f0b8a0a940ee8527007e1ccc22d816108061ec2152c54f0a3a10146c9427f827e170c20b83a90df9058639a816084bf1b4413f8500827f170c09990ac81ff04fc12f8541054a03fc12f42a5a55e3a9a12fc2a51b72010c755825f00f904fe09f8ea2854b0f2c755425f80b60efc75340ff81fe0f046dc415b8022308209fc3c7078a36e475580ff9cbe0f5c751853b0f6e3ab434086ff007e38a409f8e6901fe04841398e6f04be1cbc7e386f50f5e056c3d5413f82761a040408779027e15b41149083090a3a345968c33054a15ea340c3d70d023a8a3dbc53d07ae3a8c957868187723a9a2bdc2ad0af506a61148be72292017403081a88af326e44ad89a3231226ca144ced7078a3b6a02fd07b01ca017c1444077828601da25ac5792555126625a8498828f42cc2c781468c8b1174322846109ca118c355836f0d460db489980f7017209bc3408349078e2f8a322c36f06da44cc07b80b9017a096432247b39aba3622301c6030c111eb6008832e8f5700d45f6418b831640fa3d3c0111e351e6e00884891b251c5e03881f50d9615d494e871686a3121c54842598f360d741a88a7482d30964138415f802205a40af86f88dff04ec95f457b8af63d7c8c18f4e8af715ec1e58dee8af715ec7a7407d80fa004403f46f18c8214122dbc13b210515ee3aa816b04f50d9e1b1835f14b5033606680c50172136c6c940cd89c2033406792b685af2ec406792b70bf616a20c2c6150dfe3edc1a540cf85ae16cc26d91a3010209bc10080cf0de23ebc225818485af136c2d98d93040202e426d85b30e6d061627081b6825309a485a406780ce09bc19a92b6824709a41b3409b8d3a16da033c0670a7a14fc95b406789c20b5c7d88fb70252048c3d3813b030a0054033857b1ffa026a3d3c4db0b0217ec9728d928dbf076c36f47a180da26023cfc54100a51e2e24e86808f0b0d1c6d04771806a451489a433d9e323aec19e4717862a0dfa387d1fd05d61b962ef81a28d430db42dc463785223eea09dc28d01fe160431b918301a600448d1929f0e660d2c09d8041068919be3878ac7061627f232fd1830c57160431b83448b4f169c5a381f51465169e0fe866e81e300443848b5105fe10e4008870905fe03c492f458f8d3e197a2b6c00f002e01f2291cacd0e022baa288d18915c5132e2a083a0898b2a4c2168a908937163c770449187fe3aca210cc39000d0f0e2a28006866f10845cb430d8abe400a15dc2bb079615b215dcfa10782387a15cc47b0b4d0ac610c833e84b7160437181c30a7a49e4372822d04fd08de1eb8cb6845f19fc24d42078caa12a2042c0e1010a0b1c15882ad078e3d62042d243010a0aec1dc8f4a83e315c431541c38a3214442be418fa4ca090c2ac41618cee19ec12d4065843a019401340d58d12413426540a98786070a04dc009034a196a03bc43b08f101d62ef809a802302a403a82070022049403b80b9045d02a600880b9002212242559079239e3eba008c01101ee063c00880bd091602a414880d5061a178a06ac16f01aa122c05480a1035a49bc16587711d89035600880f701a9049e35190da81ab0a44054848b0b02035458785e281ab0a4419b40958bf609da042c5231be5004626280090022077c06a80d7024e03cc82b40118f16025403b800900ea12440b0816d09161314146829104d600441a28543046e2f0404240118b022c3c1a29131068a3d2415c80110b661a8204ac78b098a0a44146848b0b0201dc0048075092205b424480a9040e09c43c2809522be07c45a0810f0e2d1e2e10380fc8f13090c7974717861a1c5c15c42d38036475c16382d2898b05d42624785a2c219d45a08fae8e7f1a64522873e851341ec14480e5243d1dd6286920e898b131424482070e6f404c7d744c58152001c80a8271081613148db8b408813116c20445e59eee3a240cd8e468153117c05482e988c20d12042d053010a0ba219ec7371e31079623f918a815305d405480b90152049422c8624815305bc0544163964203c62118b1881530a440549183089e05d4245848908b2)) (q (ReplayFast.packedGroup 6 0x19ba01fc08102e20e5c3a483c50772063c23f918b228215342848563007e364c12f9136831f063c79841dd8c12180c0ee41df83be090c1288f3483bf3bf41258ebe81df03bc0ef42a181de0a8212fc0ef04bd057e077815e85e303bc28f425b81de096a04bc0ef012d08ee077823a858303bc29242ad81de1be20cac0ef0329069e07781a6855703bc3a0429981de0d0a123c0ef0a1d043e077810e847b03bc2a3404b81de012a0e5c0ef039508c60778230842f03bc10b41e781de079a113c0ef19ad06fe07781be822303bc088416581de0592083c0ef020d047e077811e815703bc055412ba54a04aa0ffc04119fd07b6665823c83b7016c2a740e781de19e400e80e682f30844861414785e226142188aea821307b40f78a210022268a051c0ef03fe119a039c431084626c201ac1310d9a47da002c0430851000e077800903c63a6c0ed82151d1e394c1238e990a82000c002855d006a028c5cf8e971b5e41442098147090e106c1ea8667049e03fc31c8e7c806b091c74c82151d1e17340014005848e3a6410a8e8f0006173474982151d1e091c74c85410006028c74b81e31d360f5c6d78e53005e192429a82270e3e1cb4084866704f1000e1238e99042a3a3c713800307ae36ba001c2471d32078c74d8e53000618bc1278e7d042a3a3c00286f11d21001672981e31d36000c317824f1cfa01a432482471d3200d40028e6c806b013c1c480eb03c63a6c72980030c5e093c73e80690c9200d42c490371bbe021c1988273048239ca002c55d05021bac1708ffb04f5000e39186f503c63a6c80d8e6d1ca63f840028535006a1ed474980eb0006451c38f872d0e421ee4376871d0eee085474782471d32150414c8073078207ac748855b2056173c22c845f089e3a5c07f8e950be205e421e86c3058e453214cc069042a3a3c1238e990f3e1922123c247079636ba123c2151d1e076c123427988be03fa123c527048d08561e38daf078a3a641dc8e910ab616dc226834483b708546d781db078e3a3a10ac1db1d1e04ec10a41db84f23a640ed82958a824aba0edc2791d3204ec0ed8dae84f30f2c6d780110c1e091e1df8e9083c7078c12386fb04de09ac332424783c63a64729852f04de389c01a826b1cda09e4747804308523a4412382270e3a3f2436491691d25091e13c8e8f1ca6078c74c8251048e39f46b08e6484f3078c10ac3c51d31078e0f18e8f0a7a4abc21c41e388be460c73e86731ca5076e1e08e9083a70afc15582c11c9d06d625986470ea21f0c81d404980920114205416b842a09720b0c36b04f1049e12c84fc81df05ac09380ef08c2117c0b086ab0d46074c0ed836d036a1a141c8412782c2049c66480ee82c3078c0b0836d052a1ac46034295824e0f2c6c74161855a0a6409381610c1a0a545fe802f05f636243d982270e3e1cb414c812702d63f8c6bd42fb824e03bc1358c3905f633548e68c2a85f7049c0778c3901d630aa0b0c36d0d620ab41e5816105f50dbe3938cce85f70b445e742ad8c1a2f5409383cb193d0a66093852f22a10a560938be7048e09145fe41e388be03ba093c1270ba105ae22c80ee82c31184077412781de150435586b303c61a8c61c9139014617340b584350e520a540938ca3193232344df84931926115465484910cce106a093c29501de078c35985cd0e52015c0b5913901de30e45f3836f06da0f54062824517c6049c0b0429581de02f489c412781de1aac35191b3024d08b6116924d0ac905ae07786a303a6453a043c4430532021a077c4e5052a03bc0b58007078a33ea0b5d13300220dc435040ef852a13b4077816b17fa13946c48be70c52174c64f416b81de13b414a84e517ce08a41b783730c52027c138915f02d637741568a9907920bec5f1416b89da18ec0b542ad8a5a0f245ea8be3179e0ab45f8416b86e20db4309832c81df0db4358829501de139432284ed0c520dcc1b7809f04e2457c0b584090af50ab60cc877082d70db40b5836f153219646758c7f055a337a32cc36f15320db417d816b82d60292276c2950cb2139433184ed059a363c1e48c068cc7327c1e48bd48cb30db4358836f06e21962322c5bf18fd0a5614a85d18ba24592309c37306da0044149460d86da1ac22e9c2450a7714ec01e82270e461d8c81745d186e60db409d8292852b027c32282948b5703148f74503a296140a2bdc36d0dbe0962189c55d062504d609d8609078a04ec93290d5026a3b6c165862c826b04d473145678d96482228cd1c30e05037e06f841889df01bc038895a89d3004450144cd8cd23812242cf8d1f4a19a47d1443b887606740cd8e4888771db47c6427f9d8a0f2c13f443987723a42214c05b00f90d06398873d06090b8e2d985ab05c614f47f3918306890b8e38685808543068c0d283410d0d077e0eb81cf03be043c171903f05411016008860c831700240c542e5843a0b92144c6d105110fb602190aa877b01743d242d785e60b5a1d9c13b010107f60fe84f7221600443a143ad8ed649ea019c3630065069e02281a6847b087411e43a986ea19aa1b3c55b077903ce2a1873481830304079807f1f821a9c84e4353899a2072173c4d725790a961ec81328513194c922422d83d607b40f7895882a7054c2e885d283b307647b983c11bf507661df83cb1be9058e1b38ad106ba) (ReplayFast.packedGroup 6 0xc60188c4b1b8a00ac71843dd89fe01fa1ebc615044901ce0398b73084a26da1eac4cf00ae13c21d4d1c30ac2107203bc4eb00af1d2402b90ad00ee270402bc077075211ec8c58487204a004422c805700863f4434e83ad1ece0efc7b143ad8dc23eea1d4c07700fd0e3620b80df021617aa11bc45f1f2501de03b839b033101de227804307420ea41ed83dd001200141c680770d5a1a7c11b848920da020211bc3d7008601f402c8385028e10143a382368297000c39c82c502950ea6021839f889601f21c8c07f13810e163a4862c86cf1184001435182761042157c0031e920b141578ec8869f156c8d54343870a07441a1927907ea10721a1d02513810cfe1a585b8867707f42638a82865b19fc16fc45d06890aee2fd834285130ea4540403b8a82414201cc03d08e500b601d80390059091e27787a113f906ce36386c1178d06660cc81b31b25066614881988477004405241998366054c227845903323ebc91484ff0d5a1a7c35382470b820f34230845f047611f412e86b105e61a9c312839f0511091e80b84cb20f200342538246851304fc04680110b4e49a435a837f085a1d4c3ab8b8b14662de4383874d210241dc0348b8120f2129a11dc6ad0022054c0cc848f23da4a4c92c91a307d506ce22c819908f61224243810d036608ec7e890c70d3e13fc933833f0286108c5168b7516863b345b6423b89120434243847b067e10c42bc41b388b211840dc815383c606cc841815283c7117c17441b381ee054e22f91390332139c0a982cd0575066622f81b308c2066461c823b03c60b341678e5c84773c0407f82cb1f29078e11d8002833311640cc419da386376a0ccc46108be06640ce830708be118416f8199033a06e40f182d10512392a0cec1b9033a1ce4046419d833a388c0cf808c833306e41968e331dce39640cc808c865b171c183c2cb059a03fa0cec19d01190bee23081b885bf117c0d98461000a0bec16f8e5d1e020b3c7754289833602320d9c1b31b2606cc18382fb051211d423b847d000a1c2c7d79013041a00441b48ddd0bc20cb2144c1b31f5e0c1c17d845908c241ec14484ab0e160eb404642b9885a28ca0d9c30708f60ae40d980db0c660a2689d8509228106ce24483ed08f641ec2cf82fb05720434183846108be0a4c02f811304c606cc144868324f62604218833e860f116422f859f0d120cec17d8307090a17241e5833f1b2603dc2668e1a867f11ec0868489090e2dec5a48a3523122e3219dc45f05f60cec22c859f0d120c1c333866d1f250c1e22c845f060e10c421689bb1716004423d810d090e28e45bf8b4d23122e4219dc4590b3e117c2e4830708be199c33683cb000a3822183c689171d0bee2a0855b099615fc005847d195d0b7e16f83cb1f4e0b4475442df9b6e0b4471041d583aa0cba13cc5cd0a82483c045836708fa141211dc2d11dd5050e0a1842314aa2da45e391891771050e5218b57175a46245cd408ba41e105a026c23d031208ea000c2fb1cfe10ac17d8e7f04f20bec73f804d0a820004712913918723a2c2be804d0002389417d8e7f0a92157418382191cc5013617d833b1cfd00060268e89000236b417d8e7f000a0efc740404d800236b417d83d71cfd00060458e8b1ca20b7c74182fb1cfe0f2c744854101d6027c0048e7d04e2166c02687230dea000422c8142809b013416682b31cc603fc738855d0dc90b7e0458e8b07963a24075802b05f639fc1e9840f052a3a02045c2fb1cfe0f2c7448e510a820f040298e811cc6156c122844d01fe14e404582de85f70d141e28e8907720bec740433b9d120f2c1df8dad000a3a02183c3fd07e63a1c19f8e82850f0a1c94a42df84d639aa026c53500990ade13d845d056d00de11585530d260b7a018c037006200f46cd43058b5e1e62147c33b078e1c6a09bc67d0c3502361a88a5d152604dc546808d12de1df420a89ea811b2a4c1478351026e2a34302862314ba15cc2c287d30eb210d4147834f011a10a44b7428f86a210542044137898a120c1a88a93051e29fc4f58319026e29c430f81490c46297438b82290bc10a3e20d847b072104de09b89eb00220f544b7413786a2181c1838a930ae204dc2c2896f0fa61d640468a7f051e0d441838a930c0e15c42c287c90e7a1cc41828a5c886b0a4453f4429802227aa147c28f14d50d461a884f709890d461a88a9488370a444b7441595260044218896e881327ac18d8a5c87ab120c1c8c42f15210dce78f8f7e8497092c760437187ce27121b6c0150dd100be017926a86773e641e08e0e857b0cec24c89d90962277a151c2a314b60d5c55e42a386ba105214ec5fb02b509fe36890a68443007414e8266825314fc0df857c817f13842ef80bf1f6206e415e80cc817f04a405f416184fe06b4165926e817f2a6425085df04420a9c1518017017d00a6014816086d700a43d440bf819a02fc09e80a28687127432d42fd9ef217247bb403f8bd200fa17dc55b08990136017804c8367130c0c4820503650b9e3c784b884bf00445868011062a0bf4509403f807e07720c8c04b0f45009e01384490321063e8598569054105c622f82e681971d2401f85b3052203dc1cb813500220f141dc818f21aa18442dc91d1165a0d1c2a68695054a032c19e91850aaa166201fc3970e9200fc00881350522)))) (q (q (q (ReplayFast.packedGroup 6 0x121c501816508f62b8c8c490c91599020e0aa83750106121c0a5408381762994575808320462bca041caeb017629941ba80110212160c82787530eae12c4383871115ce03042fe80828183194c06081ba810702ec53284b115ce1b34060837509d200441e8832f053645d40008069013e114c83c808282130d7453240c18176299427484ad01822bac36680188183134456b40bb95ae042457982010176137c0608355207a2b0a084c011019903060848165090e0302084c375021211ec060caeb0012413c257870b01822b9a0aac2911599052e0b2847b021105160a592650ab234d4097808102da0b140a2414b8e9234d20a2c5911d3e0efc750412f9a6a1d1c0a283911a6a1d1c2438291025d05160088d35253e13fc2e085c301ee07040a2412f9a6a00fc69a80f7025e499439d87a6828b0a44008812f1a6a00fc932873b1e3504be932812f002218da097c011091e34d48e8828707b9040e081849304da0b9a094c129085e10c4526412992ca10b44b140f1807e1514137829101d24964094858100a61b8c90782e3087e2c9427f84950c9e461412680f1070e2d441bc8361251d04a60cc829104de41e413580110b660fec1f8864f2452076409484e700220d2414484230bf104a61a685a908be127208fc55b20b1045612a8251049e3692084c4e90a222b3203cd07f0f0e41da020c33d0082199c03c4101867e16a2058c1090172031405881250202123a084c65d035e02e406287991b2502c622980b10012049423e81a71b420caa080c1ab035e18fc2808d92809b08f40c3804c81e70b743cd404b8a1a012a06ec36302b1035618a8716807b1b2c0d9400b80160db2017c03d005d032e0f58108816b138c06a4033832e00ca03cc1df0aa1018e185806280ef1b3c3c54059808a057a020c373037a0944125403f807e01040ba816d0689010601f875505d2020407d82910eaa0ecc01f8059068a010486a845d24ca0eb47dd869d0c3e163202cc755007e020414883b323460d14821800b00b601641eb85b924c900fe01f848708be1d2403c833501020a3401f807708f6440c28a85df028a450417b926480f3122401f40778cfe19ec08a81a1010100fe05a863501e61b6c19a845f0e9201e42a18009007e0a442d680810ada05b41f2847f0e5648ac8a0807703a6499205ac3350e9201e4004803f016a1a9435385db04d6095c2b480cb0022175414980e503c9032e03c8335016a1a943538009007e176c12b856921aa09bc079845f0e92020414880dd08b6032c0b1800302960f442168a628197032c0ee40b581e6117c3a480790a86002401f85ad04de02d48d18081025e0a44146811f02020cd422f84630251040609785c50e1e11440eb85c308b60402094d2a5010248ac2dc813524ca0c3420184ad0a460abc2168724816b09ac3a480790022175405a403f866a1d2403c803e81e71d2403c867b0cee04a42d9803e80f301e424580590a8601e40ba80f305ca440a0a4c2bd086212d2079c21d0a2a012c11f407988b6016403e800d04d6177414381ff20d6087422f80810eaa0a441b4828d09fe421c11c851301e61b9c347911300f2461403f40798a2603cc0dc926509d609d41a4404b8a36177c2cb403f807e1c2a01ac00913820f6401a839b0b62100201ac3d9031a01e410f839d0186100a013c4f71b2e089c025808d1b2e00442168a35031205542568027162a0bfc96f8d97085a12b40aa8189009602340138b15002228d427b87071fca1c2a013c42d0ca649c427b8faf01b600d45bd84410c3e1bcc0a484a722fe11e482f8199039a0f841d580270e2a11ac02080450e6d00d6008842d006a28d20c4c04b085a4892025cd9724e213dc7d780db02aa12b40c482b907c6012c27f86a705f202e40e5404b89ee3ebc25681551b2e036c15c82010312012c1f1927303dd0ae639486a720f907be30c80b90db9072e10081cb095505560f78d970522365c008842d170612c404682d709ee13e427d84ad24d20dfc3a9870700220b5c00f870b00e2055408c8db2844f0a4493441ef89ee10b481941bd8be63bfa0b2c16503de10c4578416595e206f457684310846262456c8ae1041e426c06d81650cae47e405d84d90d3e107402d81b683df0a444c441bd885a2bc20b2caf5159e299c578816508462b8456c8cbd15d241fc3ab874d06c207bc25990a120ee22fc2cf83cd013e1344203416594ce2b3c57a8aed09460e4a056ca030ae2281204ec07112c900a60b2807c803f007c519842d1469007e15c8a39146a20dc218842312b628b410780db090e0a44510801f011a135423d8fd1145e1a6c34f8133083a0e8c83d80ad013a00a41aa8ba9143102b60c48ff305f2089c0258453015a270a014ca370c0a0d9451a82b914721af451881130c8e281c01485bb0f060dac238874f037a0df200fca350862256c2438a37084628b406d82b9147241fc1b08753036a1e043e58a31097a3f4434e869f08f6107400f8a2f074641ec5078605019211c41799230857310545108a3505723c6c066808d0ace1d4c3e58a37085a0324519847b145d0ae651a84870571105e0cc8006882b28d4148843112b510463338f7e842b0b1415f8214881f26542168996881310bc5b041f383f207cc513437d86fa3fdc0d94405969210c44d143ed8daa12fa1f5c26304e1) (ReplayFast.packedGroup 6 0x47b201dc199002203ec014804307de141c280869d000a00ec27f847b0fd6075c6ab874705de3eec86380f1009e04ec0a180690082020a034c2fd01f210447be404383321d1c00280f1008601f407b844b080e134403f404f81ee013c03480110fd619ba027c28d08be1d1c03480890a9614640274089827605141b4813480d3117c01f863c809f020c3a3803f08be013c2e483c51edd013e3a3813b08be3db409a85bf1db500ee07d869f229d00ae2308003005638bc0a983f31dc60ff477383ff1dd6117c776804f010e15042278ee500d215fc01d854905623ad2015c02b010e013e02b83cb1b8500ae0cc8461013e015c6e1804f066a3bb42308003013e015c6e18eeb00560fbc3b38ee703721ce4344866712f600444fb9183029e3b52015c3351dda3bac29884610006150402b8dc300563b8c227838b0112161c77280690afe00ec28285491d6a3ae410c919e80d30cd4776864105923b52027c26b04e2001c0348ee1079601ec315804e80d318ac034849681530a0c1318298810f021c02b8f831dd2013c054874901d502a602b80a8810f021c93780031dd20b4411b408788c249ba027c04f1c9202f40278e4902a603d2027c0f500ae03a404f8ee901b63e4429a804f01be0f7c8e580031f1210ec1f78026809f013c7a280f500ae0044325927b0502041c39f80e32325013e77480f501b63e4429a80571c0e00ac07491cd0b1215bc6ef864b24f60cc413991c304823e1c7a98389009e021a083c46101eb49bc07a8f8301d203dc724810704d60e147a2921d1dd1041e07b8e490e8e03d47c18f911dd218b429d40f59f0600449368e0703fe1d1c77480eb842a3d9a06dc00700ae3ba4703802b1ece06641f88f8901d609ac7a2858b08860b1416380db0662000c54c8f9281bf39247748f9108c214ec7c140a981ea0512053c0c5081501ee03d878d02e20662045c40f085e10c4590407b80f60e740cc407b8a8a0e8403d83710116121c24483fb021a044461c80070102160406f80a70152192c0cf8107062e37748fa81d881bf020c2118431130501ee045810d00f61762045c9c100f6022c225851c8117151403d81111b260fec01a839d13820024003811501160ccc06f85f5088e0e341a2408b8a8a01ec0888d9307f600d44e08fab028e022c0ce41159382002400380c10152051a088c11107f613546c9411198720bea083d23b12d9036e06d80070209036e23480da820b0abc0e9800105960ad476340db800e3d3a028c35d24f5003600e800d00a100c61218de08053010c014402780621c2c00880310522169c146801f00e249a40138315170e2bf408285750d9616ec0e3830304fa167c0b440318c6600c423d820f24b241e41608199028900c6148820f0b021b8c36a83e90a02066412d8030804f009c827403181b6460c06d835120f200c41078e3b032213f2018c35101d23ebc20692290062041c27a83690e160e9436283d31bed041e9348011003e0c5438540db820e04440a2927324d23ebc06d87290b82157c0e08011003e3fb418c85e3091e01a4143861d23a22c542168b128223041c088847b05a904460a28347041e0044088830109020bc48c59078822305148fa85e3026a152a083c23b24dd040e231800081f315c42ba816481c70b841c08383055102d62fe842d0b4102ae22e8000814f045431040678c82019c315409d8492165204dc0b12401026604e808280cf0cd43bd86d723060e547ff80ed039e0a2c842834b024d018616582cf1b9d01461328050805b00b472a40258282071200bc5331bf237041bb875f0e5a37c4336821b04d2378a009c46500260fec1f785410f7e13ca009c5410651003e0078025002d003e28680130a82019c03082a7022e0e9c00740618a7a026c04c8312804b14f4146850d002648e404d80a7004a14f4033862702e6084a012c5a50a7a0a0413880130aba0ef42a0806700c2041c088800f804a003a030c1e70156485434440178a1a004c29e92390136029c344850b0aba019c84286eb002a005c0308267054e0bb413880e30a06065405a8653035200440ea40e38a7a026c2868013210a142c00a826704e248e405380f90525029e2ae80670516115c84286eb032a005c030838121d1003e29e800f003a005c8428c3f051a031c13840138a7a142c2ae86550026160204cc581051a029a003c00701320c1430540a58702084a003c0a50786026400385b318720fc41fd89c1028e3eac04580e3000a067417d8035806a0522071c9c10826051c20c826101c63ec40a4851d1bb502966c980998296105c00383fb084216cc1f883c304d60a44008832f0c76460c00482910022029483c817f08c2113c2528103010605542e38745069202642904155885a4a9a081d079094a05fc008810324f60da427341038e8a104c6ed89ef096a10b42ba80711b32369470b8e15020636d20a5c5af052200448c2832e824f060c399877504b9044e22c8688814f033c3678689014e137423e8113221201ca089c113096d033e06786cf02960fd493b81bf0caa00fc1a185b305c6049a0a5c009045e0aea067c0092572052c067803f0271052e95c860b083e033a089d07b0225042613180e480bb08e402e83a881170fd404540c19866047c19940bb840623c4058903c810702ec5758083085e261a05dcad70912)) (q (ReplayFast.packedGroup 6 0x1c82c81452282178a007c00b00e62d9c5428b690bde1aec0c18cbd16be00cc2448a26801701cc218800f0306010405a8025197a1b0c2f7800b0066122402e400f8862052c039859f007a12240b9813708f60dec01181630eae036465e8711013e003c06e80bc812f01cc00385930daa120424682050dce1aa485c818902d60fb404b92ca80e704bc2448073025e43240c68143024e063c0028007032204dc0c985ef01e201da0c9cf7107720f1c1e28f751bfe45ac7bf41918b3e10c421281f3175603645a9418d828604bc0c78005000e0cd45e0872b030e11ec0c683af24c903c6218842301e1063e2d98072831b001c7dd8347028a41648c0855d05d5062631882aa830f084400386d91ffd04ee09d8175846a0452057c5b3026901ee21780ae805700ac770405f8812035a01cc1f9013900be2c78174805b00e4017802c8013002402f4005800a01ea04cc005013100d600280348307001420240c180120302052c0050149033e00280ce809700240254129800a04a2045c005011505fe002833a82eb00240c74139801204e2051c0090145039e00280e682e70014116416b801205aa0b4c009054101ce002807282c700142bc4123800a048a0afc0090edd008e002802282b700141e74159800a0ab20a3c005028d05560028718829f002438a414b800a168a0a4c005048d00ce0028032828700141f34141800a131a09dc00904ad04de0029240826b00146c94133800a340a097c0051381049e00289c4822f00240d240c7800a031a08ac0050525044e0028212822300144b2410d800a25f2083c00512fd0406002899e81fb00144ce40fb8012068a07bc005131903d6002898e81e300144e340eb800a2572074c00512d1038e00289dc81c300144e540df800a273206dc00513b5035e00289aa81ab00144ca40d1800a26ca066c0051325032e0028962817b00144b340b9800a262a05bc00513c902d6002896c815f00144bb40ab800a255a04fc00512f102760028974811300144f04079800a265a03bc00513c5018e002899080bb00144ac4043800a26a2020c005135900ee00289de804b00144d74019800a2752008c00512c1003e00289d68017269c002c00b0172002c100800520f2243a005c01100160a44197800f017a0a44012800b000e0014146803b0082470c93d82590032081c28b40198016004400c4041801e02f40a9812e807719040054025804a1c2c05e800f8016003c320815a80330a447e5400f801e0a440128019005300a4216868a801f00ec367800f05220a34005800700220c94020829d247212a410b8651044209c2020c03b0016001c2fd868908ba09ea007c00b000e003c01dc15b001500968638291004a083c28387ad001500a67cf9220804b13440c9851700330014009c0570796021a007c29d040d002e002800b002616040ec83691bba009405e800b000a004c2c0800f0052118483c84590a56020c0b2842d0ae217945314013801e117c0028025001e004c14a8369001600a412e801901120a9409983ef07e201dc6ee808302aa0bf200cc005001e004c14a83690052377419b40138016003c0028025017a00a400880e903b203c42a081c301a60cd495186b7070e1c240388dff00260d6c95e83788017003c0028025017a496414880290082010c1a5800b0f3e1c4c008803b09fe1c22007c005004a02f492c829100520064020804301a20d2c005814501a6157412b800e80870174021400f804a2d041e68291000a00a400c8041017a496419a857d00c6020c021928b085a0d2c04483d91596298c572800f00f22bba031c291066a00a400c804100ba002c002828f058e038202ec011026e10b412f4019800a00942f181c301a6017412b801880bb00142f181c30052004407485090ab6155c02e83870e1201c41c74019804a02f420584ad000a0a4427a80290032018c1d283c707820da47b54063800a178c19a8dc11bfe0b4405540198022020c945842d0b9602245658a010032298a012c09d08fa009202ec0d3255e1ada012c29103320094008801f162200a47d78089011a49a4146870b00ba0e94031409d80520a44934800500223fb400f8319033216042f14089800a02e4255403b81d20e1c27f831516a100a604480bd051a00a4243858102a600ea044c28d052200a41b48487041e001471d90790a06076400885fd08460b642eb4029800a00440448291005202f492c81008053121c01440898326022400280bd02a6178a044c193000a18cc06b8e3b08f60ec40ec40319bba0cd40448dff0062373a044d28501390206002808080ff47441a5848e80d34abc27e40579b86015c03491831be101a602b82c700d1015e937805709820b441b34069866a382202fc1390199013e043846f01f2120402f4043810600140088423085a06c471d81368083004405a403ba38604ba013c45f022500960128581004e00942b58291015e02e405b83d700a614fc00782290022007c046813f0196121c385926900e20c542134027804a00140089259066a0d2c114855d00a60ef431980fd04020834007870b24d2007c01380d50d5d009601d812f0017185400591fd000a0da41a5802524b100ee00285e3005300441488f1a800b001409d81450e8e013c86a8344800b00443a380fb009e04ec002802903ae00ec1ee86ad04ba) (ReplayFast.packedGroup 6 0x46c00e8db5001a09dc23490ba801700e400d803b022a00a40a3831700161c04217842d004604bc09a84b120de0062005c01b007600a40a38317244e045401c800b002a1604011812f00ba036c03784270452042459c808680bb00ec01c801b0016051c01483171a6e1d4c3e580c9086211fc070403b828e017400d80150b0200ec04387491db605b4165800080cb0c1c3ad403b80ba00e400d80150b02021c01d80230f3a0d5c216842f026a00740328100807700e4011805d0036005401c8581010e00ec0378017063a0e0c104836300d22c845e2828b07ee482c58240698036005401c805d0b02021c218803b8042036c04e828b0d860d8c1ab80f5007603f452983210bda035430383410b79017600d8311028d014603780710021010602880828073008409a85ab08c21322014c029091200e402e806f00fd00e6243803900d210c40204039807201dc0a6805d06360cbc00b4077891201a403ac431002101a62448487144e035c0f9805d00de00b45b48b670bfa1afc35d8fcf08f62d6a02ec1070862020a027c4330105005631180148037006c5e1842f0111000e1628002806b12b401a404389aa02ea019c4d508c623c2018ca57005a293a008c01f0022011c24380ca80230444027805d0d9600c40558043002202f409b9209006603a4016812880cb1954862404fa19204a2023c4f70251010e094801f022232f421180ea806304a401884d50f3100c601680e9022201741af8487017a04dc2f791990ea61f2c0f840158aee0052016c02d0b6600b423d90c303a2135c0b881790da21004205817b0d0e163c0498437083a41ec091402d89b602347d481e90416084400f8183090e11ec78d802f0ea600b45bd843101a100be69b9261171900b609887070236333a013c02d091200b40f18027090e0cba016c02702a60fcc0978fab0229009e0a983f307fa011c3cc812f004e0314018814704f2104c01a8dda804f09bc013401d803a10bc2188bc4803b01dc216803a803710c421680e2802b03e4041400d801a030c00d8134801b003400a845b05bd0056006845d001a138426e82690036005422d827a802b031c048808f046202940778158801b006c010804b0d1242cc2ff85f7066a0054006832f06560a2c3698773070205a400e817701ce0a5c247401d86560cbc14591c30f2d003600a801b00421a242fb85ff2166163c01782690096007408a8327027a003414281750466025c0a780a300d20f6c097400d822a0cd4134800d02be039405f8042803b007400a801b00421a2419a802f04d2012c330828b0da60e0405080f307ee01d422f802d010603e439f402d805a3734096927b0b12025424f82b324fd007600d80210c85005600d80210d12163c0178015256a118c1dd847f024641ec20e812e802b00bc004801b00421a24134804f002a0074348818b23620412027c02f0012006c010868904d2012c0278463020a01d43cb91c3039201941458113021d01562c48094809f008434490b3044a01d42318104805f006c010804b00fa2e7c0ed858100aa04d413b84dd0bfe17dc2c7802f0da6048a00dc26f0c4e134c85784db0912012c134801b026605548d887910209006e313833504fe19442ff84d3215e136c3688489009605e40b8832f0b520454040804f1bba07b400d404f81060a8c0274097822e167407d40958a66346a045c035056d01fe083807100b901860308da680a702c465d805280f71f3470c407380ae094c04340698126031a02fc081002d00e6244808080630e7c09740178062000400b84611be500c602b82cb1b81005e00b8dfd006200e400240318062005c0028dfc806300c46ff8df9002e37f401084f70cc2017c6ce85370ec21e5425d819f00ad00c619a8dfb0a5a00c46fc80171bfa150c01c8a3d1bee017c6ce911d0eba3f241358de322b6103403940318062017e00b826f1bf900c619a8dfb0a5a367488e87650dee040c6ce80171bfa066c13587931bc5005e1cb80171b82017c0348030802f005c22e807a806336746e080310a7501ee6e080010596015a034c2cd00ad017e2cf805f00d209c4140800f801e0452034c5c91bf5017e6ce8df31b8211146f1812100ae0b3400d83351bfd016e001812b00ad01661298f2e80a71a440af405180de0262025c04b012a04d42fd86270097001c0674043866e09340288b50807f4a1c056402b892e00aa01ec12500b100e6003832c80670d840da4025810e0f2402b402382b610b403d4021815e0012005c14103fa00e40bf40058016061c002400f80ce1602002c03f000a001c011800f0b020084937400f800a002c01f8023007e04d40028007001e019c0104023866a118c0b0400b800a001c0058335004600fc2f180250053017c218842d0085009609a8543000e0c2c17a81290116012c09e860102760d2a011c4870912002c39585a908f6008a005c00b004a025c24485a9040a122404b800500e6001c01481450bc6016c69884d5036d00a629e861701824b8c2da83f90e9500960028073000e00fc01280210a7a014c13580e5022900862f182c300410096005803f026a001400385b104d63d3c1a2926f09fa04e42f38053069e01fa005c00b026a00a401f800f800a16c4034926e8017121c00280070016003c7cf84890bfa009408f8670804b001c1ea4023800a))) (q (q (ReplayFast.packedGroup 5 0x9600d8307004a126a00bc3350059000e0028345066a000600d8003002e00041658f610792021a00dc01d0101000e15f80028023045400d800d002a00c41798033063e011c58e801100a2055c38287310e7a00bc475803701bd00ce00d88fc8063006c27b848f002a007c1ca804b01020054033864d061e29541b189f2805f10bc03c401b805e11f427b801a803f014402f4015802a051a006c00d003a002c00f80310096121c2178b06803f002c2438031003e00ca010c63b000a03fa00fc115001600c4035830f00be0c7c1c0801f0096121c23e8035085e0454580802106a606043778b0280430084536403595f210cc57b40218042046c02d4033941610cc5044031805e033424380f5085a018a017c623001500b600283448047396c73382451b690086583836314d900460fd81f70021007e57f843101ed00360068ab3002b121c005400d809e0432004c4610cbd001622e80050042002400680ed02de118c00f8277002a11b200fc005026900360048005004211842318689001a011400f80b3053e022a00fc03d02a90036010840b02690026002802108c2029c09a4005805a0014243846102321e640068009081612240c1801f0a2e04fc78d8173005e05f423d875301a21c1c4cc4009808a00242438463091211ec076876920f60ed4195856300a50036230802d000a029c10285010d7204943cc84870232060c00f8f1b03ea00bc1b7875302621c1c23d899901a1002600e800d0012460c2308463010214a2006c021005a0012004c01d0012003409a4009803a002422e8022801b121c00640238092118c3b4400988c2007404084630012460c294400988c6117400e808100120014011858101a60e5408a808502160e9c7de8263030a05741384023803a020423182d2803b122c0054019860e01941e58060802b00d409a400b80161224006c081001600b427b8581000a007402b8023001a005470e80311c3e116c00c866d1c3100c602b82cd1b9500660028e1d08c6117c22d8db51c1a386408d811d25220e62006c01d0102006400b800b005a00345e38431016d00360408057065e0d8c1ac800d01f20ce40218b3c801b00b400280810b02003470e4023803a020400c8017065e015c005802d000a13dc2c0803f1c3a008c018866906c60d6470f89f500662872011c03f003a020400c8017065e015c005802d0b0201d452a85ef06c60d6470f89f30066286a00ec00b005a010402880f902ca0074014807500da0b6c05c401d8016084436c90650291006600582f3204a16a2006c6690cda01ea005c00b0072006c00a85810046021c094814700e204d4040802106c6) (ReplayFast.packedGroup 3 0xa40038057029610c47cf400f803a0cba001cbc506c62aa2000c015000a00045df8003066a094c34c4009861200a2003c0510029000e000801b00ae0b2c1598daa8003000422f80010012006c23083070025000600085810002190400b40018002000c1458015000e32cc00782cd05960082007c01b00e5001e00080030516005401282230052001c00d927b1b9a003c16581e106be008c2ef8167015201540964025800e000c00d832505c249ec16581e10046042c54c809b07d5008e00d8022800300140004003800a000a007c00f048a0162007c01b076d000e00780028047008c12981508007000c012863b0015)) (q (ReplayFast.packedGroup 2 0x46e540058e92004c000800f000a0e0c1c0800b0646121c18f8015000e372c2ba828b001a01340088dbb04562c82007c00f0027012c005400f800200140058323090e00540038057000615d46e5400380060a2c0084005801e0014009845b000200640154013800200140dc80270359003e00e800f0096) (ReplayFast.packedGroup 1 0x2c00e80150102001400383950096121c033864b000601442ba8000800f007400a8005000e007a002d1830009001e00480148003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25786 : (runProg 6 (evenMask 217) (s25786,get4 s25786 0) p25786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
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
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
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
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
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
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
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
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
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
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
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
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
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
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h38 h40 h82 h84 h86 h88 h94 h100 h106 h108 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25786 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3982 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),(R Z4933 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1971 u104 104),Z6020,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z3013 u90 90),(R Z6829 u94 94),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z4210 u84 84),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u88 Z1156 88),Z5140,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 Z2274 108),(R (R Z6192 u82 82) u94 94),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3224,Z7109,Z3224,Z3224⟩⟩,⟨⟨(R u1 Z414 1),Z4550,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,Z5495,Z1401,Z1401⟩,⟨(R Z2504 u104 104),Z6488,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3418,(R Z7292 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4775 u38 38) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u88 Z1649 88),(R Z5807 u38 38),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R (R (R Z2698 u84 84) u100 100) u120 120),Z6695,(R (R (R Z2698 u84 84) u100 100) u120 120),(R (R (R Z2698 u84 84) u100 100) u120 120)⟩,⟨Z3719,(R Z7688 u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4044,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5003 u38 38),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 (R u36 Z2035 36) 40),Z6068,(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨Z3068,Z6883,Z3068,Z3068⟩⟩,⟨⟨(R Z268 u22 22),Z4338,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1282 u90 90),Z5178,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2338,(R Z6224 u82 82),Z2338,Z2338⟩,⟨(R u127 Z3251 127),Z7134,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u106 Z489 106),Z4644,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1430,(R Z5647 u120 120),Z1430,Z1430⟩,⟨(R u113 Z2537 113),Z6539,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3493,(R Z7343 u94 94),Z3493,Z3493⟩⟩,⟨⟨Z692,Z4848,Z692,Z692⟩,⟨(R Z1761 u100 100),Z5831,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2774 u38 38),Z6721,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3762,Z7795,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4106,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,Z5034,Z969,Z969⟩,⟨(R u106 Z2110 106),Z6108,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u108 Z3117 108),(R Z6971 u94 94),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z291,(R Z4434 u38 38),Z291,Z291⟩,⟨(R u26 Z1300 26),(R Z5254 u84 84),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2377,Z6272,Z2377,Z2377⟩,⟨(R u63 Z3268 63),(R Z7187 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4710 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1471,Z5707,Z1471,Z1471⟩,⟨(R u113 Z2570 113),Z6580,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3577,(R Z7436 u94 94),Z3577,Z3577⟩⟩,⟨⟨(R u15 Z730 15),Z4879,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z5867 u120 120),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u127 Z2846 127),(R Z6752 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4166,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1048 u22 22),(R Z5067 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6155,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3177,Z7055,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z343 79),(R Z4502 u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1369,(R Z5290 u84 84),Z1369,Z1369⟩,⟨(R u106 Z2393 106),Z6410,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3321,(R (R Z7238 u82 82) u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u108 Z600 108),Z4746,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1516,(R Z5747 u120 120),Z1516,Z1516⟩,⟨(R u113 Z2633 113),Z6620,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3637,(R Z7633 u94 94),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z753 79),(R Z4901 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1911,Z5984,Z1911,Z1911⟩,⟨(R u113 Z2952 113),Z6778,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4002,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z790 79),Z4962,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1975,Z6027,Z1975,Z1975⟩,⟨(R u63 Z3031 63),(R Z6838 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4234 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1181,Z5147,Z1181,Z1181⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z6199 u82 82),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R Z3228 u94 94),Z7115,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4600 u38 38),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1405 26),(R Z5599 u38 38),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u113 Z2525 113),(R Z6495 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3437,Z7304,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z648 79),(R Z4782 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5812 u38 38),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),Z6702,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3737,(R Z7709 u94 94),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z35,Z4052,Z35,Z35⟩,⟨Z917,Z5010,Z917,Z917⟩,⟨(R u40 Z2039 40),Z6088,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z3094 u44 44),Z6900,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4350,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1287,(R Z5187 u120 120),Z1287,Z1287⟩,⟨Z2345,(R Z6230 u82 82),Z2345,Z2345⟩,⟨(R u127 Z3255 127),Z7170,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4678,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1443 u90 90),(R Z5660 u120 120),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2542 49),Z6555,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3506,(R Z7350 u94 94),Z3506,Z3506⟩⟩,⟨⟨Z706,Z4855,Z706,Z706⟩,⟨Z1808,(R Z5835 u120 120),Z1808,Z1808⟩,⟨(R (R Z2779 u22 22) u38 38),Z6732,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4120,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z978,Z5047,Z978,Z978⟩,⟨Z2122,Z6124,Z2122,Z2122⟩,⟨(R u63 Z3128 63),(R Z6989 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z300,(R Z4458 u120 120),Z300,Z300⟩,⟨(R u26 Z1304 26),(R Z5260 u84 84),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u106 Z2381 106),Z6290,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3272 63),(R (R Z7216 u82 82) u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4718,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1495 u94 94),(R (R Z5722 u38 38) u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2594,Z6591,Z2594,Z2594⟩,⟨Z3593,(R Z7567 u94 94),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z737 15),Z4889,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z1834 36),Z5915,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u40 Z2871 40),(R Z6760 u82 82),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3858⟩⟩,⟨⟨⟨Z141,Z4172,Z141,Z141⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5072 u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u106 Z2182 106),Z6163,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3195,Z7067,Z3195,Z3195⟩⟩,⟨⟨Z353,(R Z4518 u38 38),Z353,Z353⟩,⟨Z1388,(R Z5305 u84 84),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6440,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3326,(R (R Z7245 u82 82) u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u108 Z604 108),Z4750,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5751 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2645,Z6628,Z2645,Z2645⟩,⟨Z3665,(R Z7642 u94 94),Z3665,Z3665⟩⟩,⟨⟨Z758,Z4910,Z758,Z758⟩,⟨Z1920,Z5991,Z1920,Z1920⟩,⟨(R u113 Z2958 113),(R Z6807 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4018,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z794 79),Z4987,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2003,Z6032,Z2003,Z2003⟩,⟨(R u127 Z3049 127),Z6853,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4246 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5161 u38 38),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2295,(R Z6204 u82 82),Z2295,Z2295⟩,⟨(R u63 Z3237 63),(R Z7119 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4610 u38 38) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1409 26),(R Z5619 u38 38),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2529 113),(R Z6520 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3456,Z7329,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z659 79),(R Z4810 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5816 u38 38),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2732 113),Z6707,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3743,(R Z7730 u94 94),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4074,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z941,(R Z5024 u38 38),Z941,Z941⟩,⟨(R u40 (R u36 Z2049 36) 40),Z6095,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R u108 Z3105 108),(R Z6907 u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4360 u120 120),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u26 Z1292 26),Z5192,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2352,Z6243,Z2352,Z2352⟩,⟨(R u127 Z3259 127),(R Z7175 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4690,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1447,(R (R Z5677 u38 38) u120 120),Z1447,Z1447⟩,⟨(R u49 Z2546 49),Z6560,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3536,Z7367,Z3536,Z3536⟩⟩,⟨⟨(R Z718 u94 94),(R Z4868 u38 38),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1813 u100 100),(R Z5854 u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u86 Z2798 86),Z6738,(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4132,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z985,Z5053,Z985,Z985⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6131,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3152 127),(R Z7041 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4470,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u26 Z1308 26),(R Z5267 u84 84),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u106 Z2385 106),Z6328,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3293 127),(R Z7224 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z586,(R Z4728 u120 120),Z586,Z586⟩,⟨(R u26 Z1501 26),Z5728,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2608 49),Z6599,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3615,(R Z7584 u94 94),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z744 79),Z4893,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1893 u38 38),Z5959,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2920 49),Z6764,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3863⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4180 u120 120),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z5118 u38 38),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R Z2214 u44 44),(R Z6170 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3200,Z7095,Z3200,Z3200⟩⟩,⟨⟨(R u88 Z382 88),Z4532,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1393,(R (R Z5310 u84 84) u120 120),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6460,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3375,(R Z7254 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u108 Z609 108),Z4760,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5792 u38 38),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u36 Z2664 36),Z6664,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3686,Z7651,Z3686,Z3686⟩⟩,⟨⟨(R u15 Z762 15),Z4917,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1956,Z5998,Z1956,Z1956⟩,⟨(R Z2986 u42 42),(R Z6818 u94 94),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4036,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4993 u38 38),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2025 u104 104),Z6056,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3057 127),Z6878,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4322,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1241 26),Z5167,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2319,(R Z6218 u82 82),Z2319,Z2319⟩,⟨(R u63 Z3247 63),(R Z7125 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z459,Z4634,Z459,Z459⟩,⟨Z1413,Z5628,Z1413,Z1413⟩,⟨(R u113 Z2533 113),(R Z6532 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3465,Z7339,Z3465,Z3465⟩⟩,⟨⟨Z688,Z4838,Z688,Z688⟩,⟨(R (R Z1737 u38 38) u42 42),Z5826,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2744 113),Z6713,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3756,Z7740,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4088 u38 38),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z964 u84 84),(R Z5028 u38 38),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2104 u42 42),(R Z6102 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3112,(R Z6921 u94 94),Z3112,Z3112⟩⟩,⟨⟨(R u86 Z287 86),Z4368,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u26 Z1296 26),(R Z5243 u84 84),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6252 u94 94),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3264,(R Z7179 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z539 79),(R Z4698 u120 120),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1464,(R Z5702 u120 120),Z1464,Z1464⟩,⟨(R u49 Z2550 49),Z6567,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3543,(R Z7412 u94 94),Z3543,Z3543⟩⟩,⟨⟨(R Z722 u94 94),(R Z4874 u38 38),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u40 (R u36 Z1819 36) 40),(R Z5861 u120 120),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u63 Z2814 63),Z6747,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4146,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1023,(R Z5061 u84 84),Z1023,Z1023⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6139,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u127 Z3163 127),(R Z7049 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4490,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1362,(R (R Z5283 u38 38) u84 84),Z1362,Z1362⟩,⟨Z2389,Z6343,Z2389,Z2389⟩,⟨(R u127 Z3300 127),(R Z7234 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4740,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u26 Z1507 26),Z5738,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2622 113),Z6615,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3619,Z7596,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z748 79),Z4897,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1899,(R Z5964 u82 82),Z1899,Z1899⟩,⟨(R u113 Z2940 113),Z6769,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3873⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4188,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1145,(R Z5135 u120 120),Z1145,Z1145⟩,⟨Z2241,(R Z6184 u82 82),Z2241,Z2241⟩,⟨Z3211,Z7104,Z3211,Z3211⟩⟩,⟨⟨(R u88 Z393 88),Z4540,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u26 Z1397 26),(R Z5440 u120 120),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u40 Z2468 40),Z6479,(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨Z3397,(R Z7287 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z618,Z4766,Z618,Z618⟩,⟨(R Z1628 u24 24),(R Z5803 u38 38),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6672,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3699,Z7683,Z3699,Z3699⟩⟩,⟨⟨(R u15 Z766 15),(R Z4924 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1960,Z6015,Z1960,Z1960⟩,⟨Z3002,Z6825,Z3002,Z3002⟩,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3990,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z787 79),(R (R Z4934 u84 84) u120 120),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1972 u104 104),Z6023,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3018,(R Z6830 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z4218 u38 38) u84 84),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R u88 Z1158 88),Z5144,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 Z2275 108),(R Z6194 u82 82),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3225 u94 94),Z7110,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u1 Z415 1),Z4552,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1402,Z5499,Z1402,Z1402⟩,⟨(R u49 Z2510 49),Z6490,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3420,Z7294,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z645 79),(R Z4776 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u88 Z1650 88),(R (R Z5808 u38 38) u120 120),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u120 120),Z6696,(R (R (R Z2699 u84 84) u100 100) u120 120),(R (R (R Z2699 u84 84) u100 100) u120 120)⟩,⟨Z3722,(R Z7694 u94 94),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4046,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z878 26),Z5004,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u40 (R u36 Z2036 36) 40),Z6079,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨Z3071,(R Z6884 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R Z269 u38 38),Z4340,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1283 u90 90),Z5182,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2342,(R Z6226 u82 82),Z2342,Z2342⟩,⟨(R u127 Z3252 127),Z7136,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4646,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1439,(R Z5654 u38 38),Z1439,Z1439⟩,⟨(R u113 Z2538 113),Z6540,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3495,(R Z7345 u94 94),Z3495,Z3495⟩⟩,⟨⟨Z694,(R Z4850 u38 38),Z694,Z694⟩,⟨Z1765,(R Z5832 u120 120),Z1765,Z1765⟩,⟨(R (R Z2776 u22 22) u38 38),Z6727,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3763,Z7849,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4108,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z972,Z5035,Z972,Z972⟩,⟨(R u106 Z2115 106),Z6112,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3119,Z6972,Z3119,Z3119⟩⟩,⟨⟨(R u86 Z292 86),Z4450,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u26 Z1301 26),(R (R Z5255 u84 84) u120 120),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2378,Z6280,Z2378,Z2378⟩,⟨(R u63 Z3269 63),(R (R Z7191 u82 82) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4712 u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1490,(R Z5717 u38 38),Z1490,Z1490⟩,⟨(R u113 Z2572 113),Z6587,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3579,(R Z7440 u94 94),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z731 15),(R Z4880 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1828 36),(R Z5869 u120 120),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z2849 127),(R (R Z6753 u82 82) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4168,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1051 86),(R Z5069 u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6156,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3182,Z7056,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z344 79),Z4506,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1370,(R (R Z5300 u84 84) u120 120),Z1370,Z1370⟩,⟨Z2394,Z6412,Z2394,Z2394⟩,⟨Z3323,(R (R Z7240 u82 82) u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u108 Z601 108),Z4747,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u26 Z1519 26),Z5748,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2634 113),Z6623,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3639,(R Z7634 u94 94),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z754 79),(R Z4902 u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1912,(R Z5986 u94 94),Z1912,Z1912⟩,⟨(R u113 Z2953 113),Z6781,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4006,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z791 79),(R Z4963 u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1976 u104 104),Z6028,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z3036 63),Z6839,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4238 u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5157 u38 38),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6200 u82 82),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R Z3229 u94 94),Z7116,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4602 u38 38),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1406 26),Z5604,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2526 113),(R Z6496 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3451,(R Z7321 u94 94),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z656 79),(R Z4783 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5813 u38 38),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),Z6703,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3739,(R Z7720 u94 94),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4054 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z922,Z5011,Z922,Z922⟩,⟨(R u40 Z2040 40),Z6090,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z3095 u44 44),(R Z6901 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4354,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u26 Z1289 26),Z5189,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2347,(R Z6231 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3256 127),Z7171,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z506 u90 90),Z4680,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5661,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u49 Z2543 49),Z6556,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3510,(R Z7351 u94 94),Z3510,Z3510⟩⟩,⟨⟨Z708,(R Z4856 u120 120),Z708,Z708⟩,⟨Z1809,(R Z5836 u120 120),Z1809,Z1809⟩,⟨(R u86 Z2788 86),Z6735,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3773⟩⟩,⟨⟨⟨Z88,(R Z4122 u84 84),Z88,Z88⟩,⟨Z979,Z5050,Z979,Z979⟩,⟨Z2135,(R Z6126 u94 94),Z2135,Z2135⟩,⟨(R u63 Z3137 63),(R Z6991 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4462,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1305 26),(R Z5264 u84 84),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2382,Z6292,Z2382,Z2382⟩,⟨(R u63 Z3273 63),(R Z7217 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z562,Z4720,Z562,Z562⟩,⟨(R Z1496 u94 94),(R Z5723 u38 38),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2596 49),Z6592,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3595,Z7569,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z741 15),Z4890,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u40 (R u36 Z1837 36) 40),Z5938,(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u40 Z2873 40),(R Z6761 u82 82),(R u40 Z2873 40),(R u40 Z2873 40)⟩,Z3860⟩⟩,⟨⟨⟨Z158,Z4174,Z158,Z158⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5093 u38 38),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u106 Z2187 106),Z6164,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3196,Z7070,Z3196,Z3196⟩⟩,⟨⟨(R u40 Z366 40),(R Z4520 u38 38),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1389,(R (R Z5307 u84 84) u120 120),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6450 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3328,(R (R Z7246 u82 82) u94 94),Z3328,Z3328⟩⟩,⟨⟨Z605,Z4756,Z605,Z605⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5752,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,Z6659,Z2647,Z2647⟩,⟨Z3666,Z7643,Z3666,Z3666⟩⟩,⟨⟨(R u15 Z759 15),(R Z4912 u38 38),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1922,Z5992,Z1922,Z1922⟩,⟨Z2961,Z6808,Z2961,Z2961⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4026,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z810,(R Z4988 u120 120),Z810,Z810⟩,⟨Z2015,(R Z6035 u82 82),Z2015,Z2015⟩,⟨(R u127 Z3050 127),Z6855,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4250 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R Z5162 u38 38) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨Z2300,(R Z6210 u82 82),Z2300,Z2300⟩,⟨(R u63 Z3241 63),(R Z7120 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4614 u38 38),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1410 26),(R Z5621 u38 38),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2530 113),(R Z6522 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,Z7331,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z660 79),Z4811,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5823,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2738 113),Z6708,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3745,(R Z7731 u94 94),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4078,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z960,(R Z5025 u38 38),Z960,Z960⟩,⟨(R u40 Z2050 40),Z6098,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u108 Z3107 108),(R Z6913 u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u86 Z283 86),Z4362,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u26 Z1293 26),(R Z5218 u84 84),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2358,Z6244,Z2358,Z2358⟩,⟨(R u127 Z3261 127),(R Z7176 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4692,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1452,(R Z5678 u38 38),Z1452,Z1452⟩,⟨(R u49 Z2547 49),Z6563,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3539,Z7392,Z3539,Z3539⟩⟩,⟨⟨Z719,(R Z4870 u38 38),Z719,Z719⟩,⟨(R Z1814 u100 100),Z5855,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u86 Z2799 86),Z6744,(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4138,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z986,(R Z5054 u120 120),Z986,Z986⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6132,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3153 127),(R (R Z7042 u82 82) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4472,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1311 26),(R (R Z5277 u38 38) u84 84),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u106 Z2386 106),Z6336,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3294 127),(R Z7226 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4730,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1503,(R Z5729 u120 120),Z1503,Z1503⟩,⟨(R u49 Z2609 49),Z6600,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3616,(R Z7585 u94 94),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z745 79),Z4894,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1894 u38 38),Z5960,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2921 49),Z6766,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3864⟩⟩,⟨⟨⟨Z162,Z4182,Z162,Z162⟩,⟨Z1129,Z5127,Z1129,Z1129⟩,⟨(R u108 Z2217 108),(R Z6172 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3201,(R Z7096 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u88 Z385 88),Z4534,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1394,(R (R Z5311 u84 84) u120 120),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6464,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3376,(R Z7256 u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u108 Z610 108),Z4763,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5793 u38 38) u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2665,Z6667,Z2665,Z2665⟩,⟨Z3690,Z7657,Z3690,Z3690⟩⟩,⟨⟨(R u15 Z763 15),(R Z4918 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1957,Z6000,Z1957,Z1957⟩,⟨Z2992,Z6819,Z2992,Z2992⟩,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4038 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4999 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2027 u104 104),(R Z6059 u94 94),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3061 127),Z6880,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4326,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1242 26),Z5168,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2326,(R Z6219 u82 82),Z2326,Z2326⟩,⟨(R u127 Z3248 127),(R Z7126 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u26 Z471 26),Z4636,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1414,(R Z5629 u120 120),Z1414,Z1414⟩,⟨(R u113 Z2534 113),Z6534,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3467,Z7340,Z3467,Z3467⟩⟩,⟨⟨Z689,Z4843,Z689,Z689⟩,⟨(R u106 Z1755 106),Z5827,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2745 113),(R Z6714 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3758,Z7763,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4092,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z965 u84 84),Z5030,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2105 u42 42),(R Z6103 u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u108 Z3113 108),Z6929,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z288,Z4422,Z288,Z288⟩,⟨(R u26 Z1297 26),(R Z5245 u84 84),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6256,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3265 63),(R Z7184 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4704,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1465,Z5704,Z1465,Z1465⟩,⟨(R u49 Z2551 49),Z6568,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3566,(R Z7423 u94 94),Z3566,Z3566⟩⟩,⟨⟨(R Z723 u94 94),(R Z4875 u38 38),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u36 Z1821 36),(R Z5863 u120 120),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u63 Z2815 63),(R Z6748 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4148,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1037,(R Z5062 u84 84),Z1037,Z1037⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6140,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3164 127),(R Z7050 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4494,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1363,(R (R Z5284 u38 38) u84 84),Z1363,Z1363⟩,⟨Z2390,Z6402,Z2390,Z2390⟩,⟨(R Z3316 u120 120),(R Z7235 u82 82),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z593,(R Z4742 u38 38),Z593,Z593⟩,⟨Z1510,(R Z5740 u120 120),Z1510,Z1510⟩,⟨(R u113 Z2623 113),Z6616,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3620,Z7604,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z749 79),(R Z4898 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1900,Z5968,Z1900,Z1900⟩,⟨(R u113 Z2943 113),Z6775,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3874⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4194 u84 84),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1151 u24 24),Z5136,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6186 u82 82),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3214,Z7106,Z3214,Z3214⟩⟩,⟨⟨(R u88 Z396 88),(R Z4542 u120 120),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u26 Z1398 26),Z5450,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u40 Z2469 40),Z6482,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3412,(R Z7289 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z621 15),Z4767,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1629,(R (R Z5804 u38 38) u120 120),Z1629,Z1629⟩,⟨(R (R Z2695 u84 84) u120 120),Z6690,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3701,Z7684,Z3701,Z3701⟩⟩,⟨⟨(R u15 Z767 15),(R Z4926 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1967,Z6016,Z1967,Z1967⟩,⟨(R u106 Z3003 106),Z6826,(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3992,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z788 79),(R Z4935 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1973 u104 104),Z6024,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z3024 63),(R Z6835 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z194,(R Z4222 u84 84),Z194,Z194⟩,⟨(R u88 Z1161 88),(R Z5145 u120 120),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 Z2278 108),(R Z6195 u82 82),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3226 u94 94),Z7112,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4592 u38 38),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1403,(R Z5503 u120 120),Z1403,Z1403⟩,⟨(R u49 Z2518 49),Z6492,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3432,(R Z7296 u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z646 79),(R Z4780 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1655 u94 94),(R Z5810 u38 38),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2700,Z6699,Z2700,Z2700⟩,⟨Z3733,(R Z7696 u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4048,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z879 26),Z5008,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u40 (R u36 Z2037 36) 40),Z6080,(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨Z3086,Z6889,Z3086,Z3086⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4346,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1285 u90 90),Z5183,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2343,(R Z6227 u82 82),Z2343,Z2343⟩,⟨(R u127 Z3253 127),Z7142,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u106 Z498 106),Z4648,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5655,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u113 Z2540 113),Z6547,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3496,(R Z7347 u94 94),Z3496,Z3496⟩⟩,⟨⟨Z695,Z4853,Z695,Z695⟩,⟨(R u36 Z1770 36),Z5833,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6728,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3765,Z7850,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4110 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z973,Z5042,Z973,Z973⟩,⟨(R u106 Z2116 106),Z6118,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3124,Z6978,Z3124,Z3124⟩⟩,⟨⟨(R u86 Z293 86),Z4454,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u26 Z1302 26),(R Z5257 u84 84),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u106 Z2379 106),Z6284,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3270 63),(R Z7199 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4714,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1492,(R Z5719 u38 38),Z1492,Z1492⟩,⟨(R u113 Z2573 113),Z6588,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3589,(R Z7441 u94 94),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z732 15),Z4881,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u40 (R u36 Z1830 36) 40),(R Z5870 u120 120),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u127 Z2852 127),(R Z6754 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4169,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1052 86),(R (R Z5070 u84 84) u120 120),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u106 Z2179 106),Z6159,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3188,(R Z7057 u94 94),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z346 79),Z4510,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1375,(R Z5303 u84 84),Z1375,Z1375⟩,⟨Z2401,Z6416,Z2401,Z2401⟩,⟨Z3324,(R (R Z7242 u82 82) u94 94),Z3324,Z3324⟩⟩,⟨⟨Z602,(R Z4748 u120 120),Z602,Z602⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5749,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),Z6624,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3641,(R Z7639 u94 94),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z755 79),Z4903,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1918,(R Z5988 u94 94),Z1918,Z1918⟩,⟨(R u113 Z2955 113),(R Z6782 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4008,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z792 79),Z4980,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1977,Z6030,Z1977,Z1977⟩,⟨(R u63 Z3037 63),Z6845,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4240 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5159 u38 38),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u108 Z2287 108),(R Z6202 u82 82),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3233 63),Z7117,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4606 u38 38),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1407 26),(R Z5605 u120 120),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2527 113),(R Z6500 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3452,Z7322,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z657 79),(R Z4804 u38 38),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5814 u38 38) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2727 113),Z6704,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3741,(R Z7727 u94 94),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4062,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z923,(R Z5021 u38 38),Z923,Z923⟩,⟨(R u40 (R u36 Z2047 36) 40),Z6091,(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R Z3096 u44 44),(R Z6905 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z275,Z4356,Z275,Z275⟩,⟨(R u26 Z1290 26),(R Z5190 u120 120),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2348,(R Z6232 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3257 127),Z7172,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z512,(R Z4682 u120 120),Z512,Z512⟩,⟨(R Z1445 u84 84),Z5662,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u49 Z2544 49),Z6558,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3517,(R Z7352 u94 94),Z3517,Z3517⟩⟩,⟨⟨Z712,Z4857,Z712,Z712⟩,⟨Z1810,Z5837,Z1810,Z1810⟩,⟨(R u86 Z2789 86),Z6736,(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4124 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z980,(R Z5051 u120 120),Z980,Z980⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z6128 u94 94),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u63 Z3140 63),Z7031,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4466,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1306 26),(R (R Z5265 u84 84) u120 120),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2383,Z6304,Z2383,Z2383⟩,⟨(R u63 Z3274 63),(R Z7218 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z565,(R Z4724 u120 120),Z565,Z565⟩,⟨(R Z1497 u94 94),(R Z5724 u38 38),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2597 49),Z6595,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3613,Z7575,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z742 79),(R Z4891 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,Z5943,Z1871,Z1871⟩,⟨(R Z2881 u24 24),(R Z6762 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3861⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4176,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u86 Z1112 86),Z5098,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2209,Z6167,Z2209,Z2209⟩,⟨Z3197,(R Z7071 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u40 Z368 40),Z4522,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1390,(R Z5308 u84 84),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6452 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3357,(R (R Z7247 u82 82) u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u108 Z606 108),Z4757,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5790 u38 38),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2654,Z6660,Z2654,Z2654⟩,⟨Z3668,Z7649,Z3668,Z3668⟩⟩,⟨⟨(R u15 Z760 15),Z4913,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1923,Z5994,Z1923,Z1923⟩,⟨Z2965,Z6815,Z2965,Z2965⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4030,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z811,Z4989,Z811,Z811⟩,⟨Z2016,(R Z6036 u82 82),Z2016,Z2016⟩,⟨(R u127 Z3051 127),Z6860,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4318,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1235,(R Z5163 u38 38),Z1235,Z1235⟩,⟨Z2302,(R Z6211 u82 82),Z2302,Z2302⟩,⟨(R u63 Z3242 63),(R Z7122 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4618 u38 38),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1411,(R (R Z5622 u38 38) u120 120),Z1411,Z1411⟩,⟨(R u113 Z2531 113),(R Z6524 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,(R Z7332 u94 94),Z3460,Z3460⟩⟩,⟨⟨Z669,Z4834,Z669,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5824,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2739 113),Z6711,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3746,(R Z7732 u94 94),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4080,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z961,(R (R Z5026 u38 38) u120 120),Z961,Z961⟩,⟨(R u40 (R Z2054 u38 38) 40),Z6099,(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨(R u108 Z3109 108),(R Z6914 u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z284,Z4364,Z284,Z284⟩,⟨(R u26 Z1294 26),(R Z5236 u84 84),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2364,Z6248,Z2364,Z2364⟩,⟨(R u127 Z3262 127),(R (R Z7177 u82 82) u94 94),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4694,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1455,Z5681,Z1455,Z1455⟩,⟨(R u49 Z2548 49),Z6564,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3540,Z7395,Z3540,Z3540⟩⟩,⟨⟨(R Z720 u94 94),(R Z4872 u38 38),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1815 u100 100),Z5856,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2800 u120 120),Z6745,(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4140,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z990,(R Z5055 u120 120),Z990,Z990⟩,⟨(R u106 Z2170 106),Z6135,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3154 127),(R Z7043 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4478 u38 38),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1341,(R (R Z5281 u38 38) u84 84),Z1341,Z1341⟩,⟨(R u106 Z2387 106),Z6338,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3296 127),(R (R Z7227 u82 82) u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4732,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1504,Z5730,Z1504,Z1504⟩,⟨(R u49 Z2610 49),Z6607,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3617,(R Z7586 u94 94),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z746 79),(R Z4895 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1896 u38 38),(R Z5962 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2927 49),Z6767,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3866⟩⟩,⟨⟨⟨Z172,Z4184,Z172,Z172⟩,⟨Z1141,(R Z5129 u38 38),Z1141,Z1141⟩,⟨(R u108 Z2223 108),(R Z6176 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3203,Z7097,Z3203,Z3203⟩⟩,⟨⟨Z390,Z4536,Z390,Z390⟩,⟨(R u26 Z1395 26),(R Z5312 u84 84),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6471,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3378,(R Z7262 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u108 Z611 108),Z4764,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1606,(R Z5794 u38 38),Z1606,Z1606⟩,⟨(R u36 Z2666 36),Z6668,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3692,Z7659,Z3692,Z3692⟩⟩,⟨⟨(R u15 Z764 15),Z4919,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1958,Z6007,Z1958,Z1958⟩,⟨(R u106 Z2994 106),Z6820,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4040 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5000,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2028 u104 104),Z6063,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3062 127),Z6881,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4328,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1273,(R Z5169 u120 120),Z1273,Z1273⟩,⟨Z2329,(R Z6220 u82 82),Z2329,Z2329⟩,⟨(R u127 Z3249 127),(R Z7127 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4638 u120 120),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1426,(R Z5640 u120 120),Z1426,Z1426⟩,⟨(R u113 Z2535 113),Z6535,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3488,Z7341,Z3488,Z3488⟩⟩,⟨⟨Z690,Z4845,Z690,Z690⟩,⟨(R u106 Z1756 106),Z5828,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2750,Z6719,Z2750,Z2750⟩,⟨Z3759,Z7767,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4098,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z966 u84 84),Z5032,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2107 u42 42),(R Z6104 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u108 Z3114 108),(R Z6935 u94 94),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u86 Z289 86),Z4426,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u26 Z1298 26),(R Z5247 u84 84),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u106 Z2375 106),Z6260,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3266 63),(R Z7185 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4706,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1467,(R Z5705 u120 120),Z1467,Z1467⟩,⟨(R u113 Z2568 113),Z6572,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3572,Z7424,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z727 15),Z4877,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1822 36),Z5864,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z2824 63),(R Z6749 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4154 u38 38),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1038,(R (R Z5064 u38 38) u84 84),Z1038,Z1038⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6147,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3166 127),(R Z7051 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4498,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1364,(R Z5288 u84 84),Z1364,Z1364⟩,⟨(R u106 Z2391 106),Z6404,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3317,(R Z7236 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z594,Z4743,Z594,Z594⟩,⟨(R u26 Z1512 26),Z5743,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2624 113),Z6618,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3632,Z7629,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z750 79),Z4899,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1901,Z5972,Z1901,Z1901⟩,⟨(R u113 Z2946 113),Z6776,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4202 u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1153 u24 24),Z5137,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6188 u82 82),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3217,(R Z7107 u94 94),Z3217,Z3217⟩⟩,⟨⟨(R Z401 u104 104),(R Z4544 u120 120),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1399,(R Z5477 u38 38),Z1399,Z1399⟩,⟨(R Z2477 u44 44),Z6483,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3415,(R Z7290 u82 82),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z622 15),(R Z4769 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1630 u24 24),(R Z5805 u38 38),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u120 120),Z6691,(R (R (R Z2696 u84 84) u100 100) u120 120),(R (R (R Z2696 u84 84) u100 100) u120 120)⟩,⟨Z3703,Z7685,Z3703,Z3703⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4928 u38 38) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1968,Z6018,Z1968,Z1968⟩,⟨(R u106 Z3005 106),Z6827,(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3998,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z789 79),(R Z4957 u38 38),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1974 u104 104),Z6026,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z3025 63),(R Z6836 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4230 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1162 88),Z5146,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6196 u82 82),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R Z3227 u94 94),Z7114,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4598 u38 38),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,Z5505,Z1404,Z1404⟩,⟨(R u49 Z2524 49),(R Z6494 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,Z7299,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4781 u84 84) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5811 u38 38) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),Z6700,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3735,(R Z7702 u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4050,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z887 u22 22),(R Z5009 u120 120),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u40 Z2038 40),Z6087,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z3093,(R Z6890 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4348,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1286 u90 90),(R Z5184 u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2344,(R Z6228 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3254 127),Z7144,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u106 Z500 106),Z4674,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5659,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2541,Z6548,Z2541,Z2541⟩,⟨Z3498,(R Z7349 u94 94),Z3498,Z3498⟩⟩,⟨⟨Z702,Z4854,Z702,Z702⟩,⟨Z1785,Z5834,Z1785,Z1785⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6731 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3769,Z7852,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4116,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z974,Z5046,Z974,Z974⟩,⟨(R u106 Z2119 106),Z6120,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3127 63),Z6979,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z295,Z4456,Z295,Z295⟩,⟨(R u26 Z1303 26),(R (R Z5259 u38 38) u84 84),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u106 Z2380 106),Z6288,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3271 63),(R Z7215 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4716,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1494 u94 94),(R Z5721 u38 38),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2575 113),Z6590,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3591,(R Z7443 u94 94),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z735 15),Z4882,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u40 (R u36 Z1831 36) 40),(R Z5872 u120 120),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R Z2855 u120 120),(R Z6755 u82 82),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3854⟩⟩,⟨⟨⟨Z139,Z4170,Z139,Z139⟩,⟨Z1075,(R Z5071 u84 84),Z1075,Z1075⟩,⟨(R u106 Z2181 106),Z6160,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3194,Z7065,Z3194,Z3194⟩⟩,⟨⟨Z349,Z4512,Z349,Z349⟩,⟨Z1376,(R (R Z5304 u84 84) u120 120),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6436,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3325,(R (R Z7244 u82 82) u94 94),Z3325,Z3325⟩⟩,⟨⟨Z603,Z4749,Z603,Z603⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5750 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),Z6627,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3661,(R Z7640 u94 94),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z757 79),Z4909,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1919,Z5990,Z1919,Z1919⟩,⟨(R u113 Z2956 113),Z6790,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4014 u38 38),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z793 79),(R Z4982 u38 38),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u40 Z1978 40),Z6031,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z3045 127),Z6847,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4242 u84 84) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1216 88),(R Z5160 u38 38),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z6203 u82 82),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u63 Z3235 63),(R Z7118 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4608 u38 38),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1408 26),Z5606,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2528 113),(R Z6504 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3454,Z7324,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z658 79),Z4809,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5815 u38 38) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2731 113),Z6706,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3742,(R Z7729 u94 94),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4064,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z935,(R Z5023 u38 38),Z935,Z935⟩,⟨(R u40 (R u36 Z2048 36) 40),Z6092,(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨(R Z3097 u44 44),(R (R Z6906 u82 82) u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4358 u120 120),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u26 Z1291 26),(R Z5191 u120 120),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2351,Z6242,Z2351,Z2351⟩,⟨(R u127 Z3258 127),(R Z7173 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4688,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5676 u38 38),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u49 Z2545 49),Z6559,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3524,Z7359,Z3524,Z3524⟩⟩,⟨⟨Z715,Z4858,Z715,Z715⟩,⟨(R Z1812 u100 100),Z5853,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u86 Z2797 86),(R Z6737 u94 94),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4130,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z984,Z5052,Z984,Z984⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6130,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3151 127),(R Z7040 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4468,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u26 Z1307 26),(R Z5266 u84 84),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2384,Z6316,Z2384,Z2384⟩,⟨(R u127 Z3291 127),(R Z7223 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z579,(R Z4726 u120 120),Z579,Z579⟩,⟨Z1499,Z5726,Z1499,Z1499⟩,⟨(R u49 Z2598 49),Z6596,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3614,Z7577,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z743 79),Z4892,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1892 u38 38),Z5958,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2912,(R Z6763 u82 82),Z2912,Z2912⟩,Z3862⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4178 u120 120),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5116,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2212 u44 44),Z6168,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3199,Z7081,Z3199,Z3199⟩⟩,⟨⟨(R Z374 u24 24),Z4524,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1392,(R Z5309 u84 84),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6456,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3372,(R Z7248 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u108 Z607 108),(R Z4759 u38 38),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5791 u38 38),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2660,Z6663,Z2660,Z2660⟩,⟨Z3670,Z7650,Z3670,Z3670⟩⟩,⟨⟨(R u15 Z761 15),Z4916,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1955,Z5996,Z1955,Z1955⟩,⟨(R u26 Z2978 26),Z6817,(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4034,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4991,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2024 u104 104),Z6040,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3056 127),Z6871,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4320,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1236 26),(R Z5164 u38 38),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2314,(R Z6212 u82 82),Z2314,Z2314⟩,⟨(R u63 Z3244 63),(R Z7124 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4620 u38 38),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1412,(R Z5623 u38 38),Z1412,Z1412⟩,⟨(R u113 Z2532 113),(R Z6528 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3463,Z7333,Z3463,Z3463⟩⟩,⟨⟨Z671,(R Z4835 u120 120),Z671,Z671⟩,⟨Z1712,(R Z5825 u120 120),Z1712,Z1712⟩,⟨(R u113 Z2743 113),Z6712,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3747,Z7738,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4086 u38 38),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z962,(R Z5027 u38 38),Z962,Z962⟩,⟨Z2099,Z6100,Z2099,Z2099⟩,⟨(R u108 Z3111 108),Z6920,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u86 Z285 86),Z4366,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u26 Z1295 26),(R Z5239 u84 84),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6250 u94 94),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3263 127),(R Z7178 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4696,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1456,Z5701,Z1456,Z1456⟩,⟨(R u49 Z2549 49),Z6566,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3542,Z7396,Z3542,Z3542⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4873 u38 38) u120 120),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1817,(R Z5857 u120 120),Z1817,Z1817⟩,⟨Z2806,Z6746,Z2806,Z2806⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4142,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z995 u24 24),Z5056,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u106 Z2172 106),Z6136,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3162 127),(R Z7044 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4482,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1356,(R (R (R Z5282 u38 38) u84 84) u120 120),Z1356,Z1356⟩,⟨Z2388,Z6340,Z2388,Z2388⟩,⟨(R u127 Z3297 127),(R Z7228 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4733,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u26 Z1506 26),Z5731,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2621 113),Z6608,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3618,(R Z7587 u94 94),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z747 79),Z4896,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1897,(R Z5963 u82 82),Z1897,Z1897⟩,⟨(R u49 Z2932 49),(R Z6768 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3868⟩⟩,⟨⟨⟨Z178,Z4186,Z178,Z178⟩,⟨Z1142,Z5134,Z1142,Z1142⟩,⟨(R u108 Z2224 108),(R Z6182 u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3208,Z7098,Z3208,Z3208⟩⟩,⟨⟨(R u88 Z391 88),Z4538,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u26 Z1396 26),Z5439,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2454,Z6472,Z2454,Z2454⟩,⟨Z3380,(R Z7264 u82 82),Z3380,Z3380⟩⟩,⟨⟨Z612,(R Z4765 u120 120),Z612,Z612⟩,⟨(R Z1627 u24 24),(R Z5802 u38 38),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u36 Z2667 36),Z6671,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3697,Z7682,Z3697,Z3697⟩⟩,⟨⟨(R u15 Z765 15),Z4920,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1959,Z6008,Z1959,Z1959⟩,⟨(R u106 Z2997 106),Z6821,(R u106 Z2997 106),(R u106 Z2997 106)⟩,(R Z3907 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4042,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5001,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2029,Z6064,Z2029,Z2029⟩,⟨(R u127 Z3063 127),Z6882,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z247,(R Z4334 u38 38),Z247,Z247⟩,⟨Z1274,Z5171,Z1274,Z1274⟩,⟨Z2330,(R Z6222 u82 82),Z2330,Z2330⟩,⟨(R u127 Z3250 127),Z7128,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4640 u120 120),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1427,Z5643,Z1427,Z1427⟩,⟨(R u113 Z2536 113),Z6536,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3491,Z7342,Z3491,Z3491⟩⟩,⟨⟨Z691,(R Z4846 u120 120),Z691,Z691⟩,⟨(R u106 Z1758 106),Z5830,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2753,(R Z6720 u94 94),Z2753,Z2753⟩,⟨Z3760,Z7791,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4100,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),(R Z5033 u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2108 u42 42),Z6106,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u108 Z3116 108),(R Z6960 u94 94),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u86 Z290 86),Z4428,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u26 Z1299 26),(R (R Z5249 u38 38) u84 84),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2376,Z6264,Z2376,Z2376⟩,⟨(R u63 Z3267 63),(R Z7186 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4708,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1470,(R Z5706 u120 120),Z1470,Z1470⟩,⟨(R u113 Z2569 113),Z6579,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3575,Z7431,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z728 15),Z4878,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u40 (R u36 Z1824 36) 40),Z5865,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u63 Z2826 63),(R Z6751 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4158,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1046 u22 22),(R Z5065 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6148,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3175,(R Z7052 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z341 79),Z4500,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1366,(R (R Z5289 u84 84) u120 120),Z1366,Z1366⟩,⟨(R u106 Z2392 106),(R Z6406 u94 94),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3318,(R Z7237 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u108 Z595 108),Z4745,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u26 Z1513 26),(R Z5744 u120 120),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2632 113),Z6619,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3635,Z7631,Z3635,Z3635⟩⟩,⟨⟨(R u79 Z751 79),Z4900,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1905,Z5980,Z1905,Z1905⟩,⟨(R u113 Z2947 113),Z6777,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3876⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4206 u84 84),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1154 u24 24),(R Z5139 u38 38),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z6190 u82 82) u94 94),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3220,Z7108,Z3220,Z3220⟩⟩,⟨⟨Z406,Z4548,Z406,Z406⟩,⟨Z1400,(R (R Z5478 u38 38) u120 120),Z1400,Z1400⟩,⟨(R u108 Z2493 108),Z6484,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3417,(R Z7291 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z630 15),(R Z4773 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1631 u24 24),(R Z5806 u38 38),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6692,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3716,Z7686,Z3716,Z3716⟩⟩,⟨⟨(R u79 Z785 79),(R Z4929 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1969,Z6019,Z1969,Z1969⟩,⟨(R u106 Z3008 106),Z6828,(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3980⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25786 ok25786)
