import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s36551 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105597) (lf 7748380189865518874644) (lf 57349)) (node (lf 188431) (lf 136350381572136) (lf 188431) (lf 188431)) (node (lf 1564735) (lf 7084333436405832597532) (lf 1564735) (lf 1564735)) (node (lf 7449944167) (lf 9150666036628746534988) (lf 7449944167) (lf 7449944167))) (node (node (lf 110510650499205) (lf 3309863) (lf 9002839861568947552294) (lf 110510650499205)) (node (lf 58827831894059) (lf 1117010366271782998) (lf 58827831894059) (lf 58827831894059)) (node (lf 57730333745161) (lf 864791188308672552) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584211023) (lf 1044940128051331110) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842263877932630150) (lf 3227993) (lf 909828287046959160) (lf 7600842263877932630150)) (node (lf 31339638579221) (lf 9297996761853464100880) (lf 31339638579221) (lf 31339638579221)) (node (lf 7583899665) (lf 9298239972726016966702) (lf 7583899665) (lf 7583899665)) (node (lf 16712114357) (lf 6272559592575707807752) (lf 16712114357) (lf 16712114357))) (node (node (lf 48929945346057) (lf 3441023) (lf 48929945346057) (lf 48929945346057)) (node (lf 66524816023605) (lf 819754091852234776) (lf 66524816023605) (lf 66524816023605)) (node (lf 1126020867820241050) (lf 9298122885732774887482) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 16846250203) (lf 990866690986934280) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1204363) (lf 3350935) (lf 7305739396888977145876) (lf 1204363)) (node (lf 2214797329) (lf 918833290969448500) (lf 2214797329) (lf 2214797329)) (node (lf 17248559293) (lf 7896044218846057807900) (lf 17248559293) (lf 17248559293)) (node (lf 1908841) (lf 9150666042126304673878) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3359031) (lf 9003001991155533185062) (lf 11476770955)) (node (lf 12617859212) (lf 963849490866044944) (lf 12617859212) (lf 12617859212)) (node (lf 113813212455051) (lf 963875879145439272) (lf 113813212455051) (lf 113813212455051)) (node (lf 1974385) (lf 1044940129259290680) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 3514795) (lf 7453376421863937851452) (lf 3422724115)) (node (lf 64325524299797) (lf 7600977371862391160848) (lf 64325524299797) (lf 64325524299797)) (node (lf 16309215443) (lf 8855301945472603127860) (lf 16309215443) (lf 16309215443)) (node (lf 16712130743) (lf 8117315064743311228936) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361555) (lf 900799095143686160) (lf 10537361555) (lf 10537361555)) (node (lf 136352328261812) (lf 927843783054671896) (lf 136352328261812) (lf 136352328261812)) (node (lf 14832853197) (lf 9150503900445091135552) (lf 14832853197) (lf 14832853197)) (node (lf 114852675792889672658288700) (lf 8559955859918876213260) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1220741) (lf 3375377) (lf 9002902902068126203924) (lf 1220741)) (node (lf 1315106070263562244) (lf 963872585778118714) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 47834058006599) (lf 8855337961075482624028) (lf 47834058006599) (lf 47834058006599)) (node (lf 132506789388489) (lf 1098983321566609416) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9887797112474236461066) (lf 3547567) (lf 9003056036550084984874) (lf 9887797112474236461066)) (node (lf 1581231) (lf 783705503087001616) (lf 1581231) (lf 1581231)) (node (lf 51132458688525) (lf 1117004865827602472) (lf 51132458688525) (lf 51132458688525)) (node (lf 7718199347) (lf 990902975072010314) (lf 7718199347) (lf 7718199347))) (node (node (lf 29138736029715) (lf 3309933) (lf 9003056046445689634876) (lf 29138736029715)) (node (lf 1098981675520925844) (lf 9150566924451595370512) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 65426915254355) (lf 8855364995867386429492) (lf 65426915254355) (lf 65426915254355)) (node (lf 113643749955258445950943288) (lf 8560090965708674318344) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51129237020685) (lf 112161125400600) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001260044443) (lf 1117002666804314136) (lf 138001260044443) (lf 138001260044443)) (node (lf 17181671584) (lf 7600977402648716738632) (lf 17181671584) (lf 17181671584)) (node (lf 1153060609204125884) (lf 8560090967907697573900) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 13356032135) (lf 3473693) (lf 8560054953404329705510) (lf 13356032135)) (node (lf 1035927981531652258) (lf 1080973869248479299) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 118211393151111) (lf 9298122869240100470812) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943787) (lf 945837291984273428) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154255887) (lf 3244369) (lf 1098976173398786098) (lf 3154255887)) (node (lf 11289920815357227327506) (lf 9150368766067990708240) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 131405532717255) (lf 6715425586424339398702) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727329300533) (lf 127550597431391) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1237015) (lf 3424633) (lf 120953527566424) (lf 1237015)) (node (lf 9076653869361651925158) (lf 95660598951960) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549287205854838808) (lf 9298059833138968330294) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1153058410315186360) (lf 8117414143935113560072) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 121506840682637) (lf 963859940924637212) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570810909) (lf 1117012562409111576) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892515) (lf 9298140907827865796680) (lf 1892515) (lf 1892515)) (node (lf 2056439) (lf 909804096448970764) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 90119) (lf 2105585) (lf 6789167512429386874900) (lf 90119)) (node (lf 1319063) (lf 837765199141748782) (lf 1319063) (lf 1319063)) (node (lf 516143) (lf 7084360458003596869660) (lf 516143) (lf 516143)) (node (lf 7986798663) (lf 8855401038958056620110) (lf 7986798663) (lf 7986798663))) (node (node (lf 109960357789828) (lf 3260715) (lf 8117414160427787976742) (lf 109960357789828)) (node (lf 12550791339) (lf 1135039058432458864) (lf 12550791339) (lf 12550791339)) (node (lf 15638012041) (lf 1116992771199516712) (lf 15638012041) (lf 15638012041)) (node (lf 7449927727) (lf 1098983323579875366) (lf 7449927727) (lf 7449927727))) (node (node (lf 18143082815497) (lf 3359067) (lf 8560235107285029503032) (lf 18143082815497)) (node (lf 64325524299827) (lf 7896071233846752313360) (lf 64325524299827) (lf 64325524299827)) (node (lf 1513271052682756112) (lf 7527091336166825705524) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 16443547829) (lf 7305577260705321746440) (lf 16443547829) (lf 16443547829))) (node (node (lf 48932092846089) (lf 95668450910254) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953443865) (lf 1080962874132037656) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725718605901) (lf 9298239979323086733370) (lf 68725718605901) (lf 68725718605901)) (node (lf 2072701) (lf 8560280116893024223240) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 3178761) (lf 8117396136133673811988) (lf 1089541)) (node (lf 12953329821) (lf 1135006073083625524) (lf 12953329821) (lf 12953329821)) (node (lf 581699) (lf 7379562406379015110684) (lf 581699) (lf 581699)) (node (lf 62129453998121) (lf 105014501302310) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624369291) (lf 3359035) (lf 8560090984400371990570) (lf 13624369291)) (node (lf 11142112669538808283150) (lf 1134986279256260624) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 120410416439435) (lf 1135012667535654952) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584194665) (lf 103360469073980) (lf 7584194665) (lf 7584194665))) (node (node (lf 5570453523) (lf 3309923) (lf 891816087560699964) (lf 5570453523)) (node (lf 134702591025331) (lf 9150503874056812068880) (lf 134702591025331) (lf 134702591025331)) (node (lf 1089990970954113170) (lf 7600959377255090946100) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16577781943) (lf 6567806576947399835656) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627475) (lf 981874338628845584) (lf 12550627475) (lf 12550627475)) (node (lf 32439015923739) (lf 918839882200645656) (lf 32439015923739) (lf 32439015923739)) (node (lf 2072797) (lf 8855365002464456196160) (lf 2072797) (lf 2072797)) (node (lf 139105067245789) (lf 6789149493632830849036) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 4764803079) (lf 3490065) (lf 9002956945263654748180) (lf 4764803079)) (node (lf 25841275035655) (lf 918839888039215168) (lf 25841275035655) (lf 25841275035655)) (node (lf 56630687948871) (lf 7896125283639350624284) (lf 56630687948871) (lf 56630687948871)) (node (lf 1117024664621465828) (lf 860288693293219852) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10537246859) (lf 3260743) (lf 8560118010396182773810) (lf 10537246859)) (node (lf 1581201) (lf 864770297587630096) (lf 1581201) (lf 1581201)) (node (lf 7315496973) (lf 1117005965339246632) (lf 7315496973) (lf 7315496973)) (node (lf 16443662515) (lf 115455096979538) (lf 16443662515) (lf 16443662515))) (node (node (lf 83417800140907063963435012) (lf 3441009) (lf 108858899628102) (lf 83417800140907063963435012)) (node (lf 65424633159703) (lf 85764591550488) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215052822) (lf 8855419039062914973748) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955257345633878072) (lf 7305739390291907379208) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85837127537679366701088780) (lf 131952334995480) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9224227824150619963546) (lf 981896874993221656) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 9150503904843137646664) (lf 876645) (lf 876645)) (node (lf 1056863) (lf 7305739392490930634764) (lf 1056863) (lf 1056863)))) (node (node (node (lf 22541129293829) (lf 3440927) (lf 7748434242956652068902) (lf 22541129293829)) (node (lf 3825541159) (lf 963882481382768716) (lf 3825541159) (lf 3825541159)) (node (lf 1035945575462789254) (lf 864786790262095912) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1126030764498567338) (lf 81371108990996) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 3154239495) (lf 3162451) (lf 8117414170323392626744) (lf 3154239495)) (node (lf 102816485367955) (lf 7527082309176361648144) (lf 102816485367955) (lf 102816485367955)) (node (lf 130855776895118) (lf 7527136368864564609070) (lf 130855776895118) (lf 130855776895118)) (node (lf 13724918087124272316468) (lf 6124949611188743929864) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5838675991) (lf 3187075) (lf 1044956067077619804) (lf 5838675991)) (node (lf 1515577) (lf 105557411561496) (lf 1515577) (lf 1515577)) (node (lf 51133398278219) (lf 9298239977124063477814) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615723) (lf 7453376393276635529224) (lf 8389615723) (lf 8389615723))) (node (node (lf 6936696433977169445004) (lf 98966985670696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953559227) (lf 810733698323644444) (lf 12953559227) (lf 12953559227)) (node (lf 1089999768121016482) (lf 7896134317226884448332) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 2023615) (lf 1044912086343942156) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 9518817189505810874372) (lf 3219847) (lf 9002776801278559600660) (lf 9518817189505810874372)) (node (lf 1269903) (lf 927837191689322542) (lf 1269903) (lf 1269903)) (node (lf 1564847) (lf 9150395794262824747036) (lf 1564847) (lf 1564847)) (node (lf 15638257863) (lf 9150566958536455831630) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 3408175) (lf 891803991590617126) (lf 1006739467)) (node (lf 15772115115) (lf 783705503086870544) (lf 15772115115) (lf 15772115115)) (node (lf 58829979623499) (lf 918836583665713192) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194319) (lf 1044928579018416170) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956877) (lf 3539291) (lf 101162318233656) (lf 9731956877)) (node (lf 4094107701) (lf 9298023783451228373008) (lf 4094107701) (lf 4094107701)) (node (lf 63228026216531) (lf 7527109350565335220276) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147479) (lf 8559955857719852957704) (lf 8121147479) (lf 8121147479))) (node (node (lf 84628054252200188107210760) (lf 734172510832263184) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106115288719541) (lf 900819985864507416) (lf 106115288719541) (lf 106115288719541)) (node (lf 1567320846287716428) (lf 8043681241621995257920) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 70926889558077) (lf 9003056017858387312648) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 1409392645) (lf 3293449) (lf 7305757411287486660628) (lf 1409392645)) (node (lf 1368227) (lf 918834390481076278) (lf 1368227) (lf 1368227)) (node (lf 15369609417) (lf 8043645193033766928412) (lf 15369609417) (lf 15369609417)) (node (lf 108807456308923179341512744) (lf 666607518017028104) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 15944059559947) (lf 3277117) (lf 828755795830571050) (lf 15944059559947)) (node (lf 11745452199) (lf 7084252365015470014480) (lf 11745452199) (lf 11745452199)) (node (lf 1053955576194228362) (lf 981894675969933352) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 17248952553) (lf 1098981670956818492) (lf 17248952553) (lf 17248952553))) (node (node (lf 12013723795) (lf 3228009) (lf 8560235109484052758588) (lf 12013723795)) (node (lf 103916265447573) (lf 8855364976076177129488) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728661) (lf 9150485879449511854132) (lf 1728661) (lf 1728661)) (node (lf 66528440393817) (lf 765686709349597192) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14698373275) (lf 89620666875928) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124557991190806554) (lf 1080969471201902616) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980353181) (lf 8855401031261475225664) (lf 16980353181) (lf 16980353181)) (node (lf 141304224719037) (lf 8560036924712169029644) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 9597689991) (lf 3326229) (lf 990873289130475540) (lf 9597689991)) (node (lf 56628540137479) (lf 1080969474624847936) (lf 56628540137479) (lf 56628540137479)) (node (lf 98531217785703672605851654) (lf 9298077833243826683932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117024664621449416) (lf 76972190007308) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 112710479126669) (lf 3195211) (lf 9002902918560800620594) (lf 112710479126669)) (node (lf 1466419) (lf 963849490866176016) (lf 1466419) (lf 1466419)) (node (lf 121509793849485) (lf 1117010363385823272) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846315699) (lf 1098993765584724050) (lf 16846315699) (lf 16846315699))) (node (node (lf 99516339626131) (lf 3178869) (lf 1044946171204403274) (lf 99516339626131)) (node (lf 101717107957927) (lf 900805692213133336) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211594469526) (lf 9298276004821570879540) (lf 118211594469526) (lf 118211594469526)) (node (lf 141303956283625) (lf 8117396129536604045320) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85837127663781805736230924) (lf 783715955829489692) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738222026781) (lf 981897974504865816) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 8855365006862502707272) (lf 942187) (lf 942187)) (node (lf 974959) (lf 8117396131735627300876) (lf 974959) (lf 974959)))) (node (node (node (lf 40134926016521) (lf 3178789) (lf 9002812839971183280166) (lf 40134926016521)) (node (lf 57728185999399) (lf 1135019267223158860) (lf 57728185999399) (lf 57728185999399)) (node (lf 7047028807) (lf 819754091852234792) (lf 7047028807) (lf 7047028807)) (node (lf 110016824881924623630630988) (lf 860280998456541222) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9731956871) (lf 3293523) (lf 7453376419664914595896) (lf 9731956871)) (node (lf 133603213598867) (lf 8855247882485865283600) (lf 133603213598867) (lf 133603213598867)) (node (lf 7583948877) (lf 9298023799943902789678) (lf 7583948877) (lf 7583948877)) (node (lf 16712114419) (lf 7305541231908302716936) (lf 16712114419) (lf 16712114419))) (node (node (lf 14429642899) (lf 3416479) (lf 14429642899) (lf 14429642899)) (node (lf 35737953558569) (lf 117653515862040) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608357357961242) (lf 9150449853951027707962) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255266875) (lf 9002902895471056437256) (lf 8255266875) (lf 8255266875))) (node (node (lf 8117414155484147122316) (lf 105557613084712) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091067) (lf 918820090991149084) (lf 16980091067) (lf 16980091067)) (node (lf 860261) (lf 9298086866831360507980) (lf 860261) (lf 860261)) (node (lf 8658067577) (lf 990868891083964428) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 801722103438393364) (lf 1335429)) (node (lf 855771900466610318) (lf 1116988376039227438) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 96718788228421268288241696) (lf 7084387479601361141788) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781959) (lf 9298276019115222040654) (lf 16577781959) (lf 16577781959))) (node (node (lf 2885902347) (lf 3162419) (lf 1044926379995103270) (lf 2885902347)) (node (lf 1548459) (lf 864770297587499024) (lf 1548459) (lf 1548459)) (node (lf 99740291233316286277107722) (lf 1135009369000722472) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911055) (lf 1098976173398679602) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715081) (lf 3277149) (lf 9003002001051137835064) (lf 10805715081)) (node (lf 7852204085) (lf 8043681215233716191248) (lf 7852204085) (lf 7852204085)) (node (lf 12470512451469747699730) (lf 7527136372163099492404) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986667575) (lf 6789149491433807593480) (lf 7986667575) (lf 7986667575))) (node (node (lf 3959660571) (lf 819744752043212816) (lf 3959660571) (lf 3959660571)) (node (lf 105565532897460) (lf 1135007169977434136) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810651) (lf 7600977398250670227520) (lf 1810651) (lf 1810651)) (node (lf 68727329235005) (lf 6789068428839538032652) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 10000343173) (lf 3244301) (lf 8117414150532183326740) (lf 10000343173)) (node (lf 6778429481) (lf 1135007172595253302) (lf 6778429481) (lf 6778429481)) (node (lf 1679493) (lf 7527172387765978988572) (lf 1679493) (lf 1679493)) (node (lf 136905372803303) (lf 990866691188293640) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 42333143932933) (lf 3440961) (lf 8560136020396645777450) (lf 42333143932933)) (node (lf 16040452263) (lf 7895909104260166680592) (lf 16040452263) (lf 16040452263)) (node (lf 6241755211) (lf 927853678659469352) (lf 6241755211) (lf 6241755211)) (node (lf 7852679219) (lf 1044943972181205062) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161436819) (lf 3178861) (lf 1098981670956761148) (lf 14161436819)) (node (lf 846777897163571348) (lf 8855401004873196158992) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 2007189) (lf 8043699249423435006004) (lf 2007189) (lf 2007189)) (node (lf 66528305946681) (lf 9002776794681489833992) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 51131384569883) (lf 100066497314840) (lf 51131384569883) (lf 51131384569883)) (node (lf 138001394393259) (lf 927851479636181016) (lf 138001394393259) (lf 138001394393259)) (node (lf 778327) (lf 9298140903429819285568) (lf 778327) (lf 778327)) (node (lf 1153060609606975676) (lf 6789167508031340363788) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 11208351879) (lf 3490073) (lf 1098959680724369428) (lf 11208351879)) (node (lf 100617059360903) (lf 918844286085726280) (lf 100617059360903) (lf 100617059360903)) (node (lf 113812943986823) (lf 9150512887853136592924) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449960523) (lf 1098955282677751820) (lf 7449960523) (lf 7449960523))) (node (node (lf 13758603405) (lf 3342667) (lf 1098976173398622258) (lf 13758603405)) (node (lf 32439284424723) (lf 1134986279256391696) (lf 32439284424723) (lf 32439284424723)) (node (lf 5302214727) (lf 1135026961187029032) (lf 5302214727) (lf 5302214727)) (node (lf 68727597867123) (lf 134148203995224) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537312389) (lf 3342709) (lf 9003056054142271029322) (lf 10537312389)) (node (lf 135802102669479) (lf 981870486713761816) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106505241) (lf 9150449851752004452406) (lf 48934106505241) (lf 48934106505241)) (node (lf 1153058410315284712) (lf 7305757404690416893960) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121506572230797) (lf 864776894858919964) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860061) (lf 981902372551442456) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 8855401035659521736776) (lf 1990885) (lf 1990885)) (node (lf 2105595) (lf 846753701665669132) (lf 2105595) (lf 2105595)))) (node (node (node (lf 79791760605864921497911300) (lf 3309861) (lf 7748461264554416341030) (lf 79791760605864921497911300)) (node (lf 7046766601) (lf 1117005968225271886) (lf 7046766601) (lf 7046766601)) (node (lf 57729259986953) (lf 963869282075574312) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788191944845590604) (lf 909832139229970470) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13892706443) (lf 3490135) (lf 9002902921859335503928) (lf 13892706443)) (node (lf 8929061900174174208146) (lf 9150404794865009737744) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 7583948817) (lf 9298077843139431333934) (lf 7583948817) (lf 7583948817)) (node (lf 16980582645) (lf 8559919828922833928200) (lf 16980582645) (lf 16980582645))) (node (node (lf 963870385950048390) (lf 3539325) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524279136297) (lf 138546786926616) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003542139083) (lf 7896125300132025040954) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599003) (lf 909801898767892488) (lf 16980599003) (lf 16980599003))) (node (node (lf 778273) (lf 113260637044776) (lf 778273) (lf 778273)) (node (lf 12685058205) (lf 1080949679992406044) (lf 12685058205) (lf 12685058205)) (node (lf 16443580645) (lf 9298122895628379537484) (lf 16443580645) (lf 16443580645)) (node (lf 8658034753) (lf 6567788569145960087572) (lf 8658034753) (lf 8658034753)))))) (node (node (node (node (node (lf 90117) (lf 17249018097) (lf 8560036929110215540756) (lf 90117)) (node (lf 778263) (lf 138549404860456) (lf 778263) (lf 778263)) (node (lf 532543) (lf 7527055294175667142684) (lf 532543) (lf 532543)) (node (lf 7986815079) (lf 9298239989218691383372) (lf 7986815079) (lf 7986815079))) (node (node (lf 79174032212100) (lf 3424553) (lf 7305757421183091310630) (lf 79174032212100)) (node (lf 1342130966965370923) (lf 1135024764781297750) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 15638012103) (lf 900819985864507432) (lf 15638012103) (lf 15638012103)) (node (lf 7584210991) (lf 1044926379995160614) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 3277145) (lf 9002920936257845018680) (lf 1187857)) (node (lf 64325255864371) (lf 7379562399781945344016) (lf 64325255864371) (lf 64325255864371)) (node (lf 1513271052682756168) (lf 6863008549512073887796) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 16980549861) (lf 6567707497755597504520) (lf 16980549861) (lf 16980549861))) (node (node (lf 31337759285257) (lf 3473791) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339638497305) (lf 864790088797028376) (lf 31339638497305) (lf 31339638497305)) (node (lf 1126020867820175514) (lf 9150566947541339553850) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 16846250171) (lf 1044909887320686600) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335435) (lf 3416479) (lf 7453313349478921994260) (lf 1335435)) (node (lf 4362346521) (lf 918833285130903604) (lf 4362346521) (lf 4362346521)) (node (lf 12953526433) (lf 8855274910680699322396) (lf 12953526433) (lf 12953526433)) (node (lf 66527500754985) (lf 9298276023513268551766) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624254603) (lf 3424567) (lf 1044926380263669798) (lf 13624254603)) (node (lf 1433647) (lf 981863889643962384) (lf 1433647) (lf 1433647)) (node (lf 129207314784459) (lf 981890277923356712) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211053) (lf 101162318291000) (lf 7584211053) (lf 7584211053))) (node (node (lf 5570207763) (lf 3162467) (lf 891816086218522684) (lf 5570207763)) (node (lf 7852171285) (lf 7896125277042280857616) (lf 7852171285) (lf 7852171285)) (node (lf 14430134419) (lf 9150449850652492824628) (lf 14430134419) (lf 14430134419)) (node (lf 16577880279) (lf 8560036922513145774088) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361547) (lf 918823943845543952) (lf 10537361547) (lf 10537361547)) (node (lf 1531963) (lf 1116994970222805016) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 9298077853035035983936) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672121417788) (lf 666609717912698892) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1105927) (lf 3408145) (lf 8560199058696801173524) (lf 1105927)) (node (lf 160535408967684) (lf 981886984287633466) (lf 160535408967684) (lf 160535408967684)) (node (lf 56630151028807) (lf 9150485866255372320796) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835899593) (lf 1098953083654496264) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9887797112474035109892) (lf 3162439) (lf 6936804531906789441586) (lf 9887797112474035109892)) (node (lf 1433745) (lf 810727101253877776) (lf 1433745) (lf 1433745)) (node (lf 59928551710733) (lf 1135019264605519912) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577896691) (lf 1044946171204460618) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004465171) (lf 3342701) (lf 1098981670956924988) (lf 29139004465171)) (node (lf 1499191) (lf 9150666003643397701648) (lf 1499191) (lf 1499191)) (node (lf 48934106587159) (lf 9298086853637220974644) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955258445950812216) (lf 801715507710803976) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51131384569877) (lf 112155286855704) (lf 51131384569877) (lf 51131384569877)) (node (lf 7010609527555859234970) (lf 1135017065582231576) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 17181671584) (lf 7896125307828606435400) (lf 17181671584) (lf 17181671584)) (node (lf 1056891) (lf 801717706734059532) (lf 1056891) (lf 1056891)))) (node (node (node (lf 7305658333200028598407) (lf 3490077) (lf 9002776811174164250662) (lf 7305658333200028598407)) (node (lf 1035923583015338118) (lf 1135017068199903304) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035945575865450695) (lf 9150666010240467468316) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16846250187) (lf 81370236518420) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301739535) (lf 3260753) (lf 7453331383668640809016) (lf 5301739535)) (node (lf 102816619602099) (lf 9297942718657935556624) (lf 102816619602099) (lf 102816619602099)) (node (lf 113813078204559) (lf 9297969756748374245422) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724936103172250681444) (lf 1099005860212703327) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1677910035) (lf 3449251) (lf 1098999263142838360) (lf 1677910035)) (node (lf 9076653869361651925142) (lf 98959536488472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900403601495359512) (lf 7896125297933001785398) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1153058410180968632) (lf 8560136001704948105224) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 121506572181645) (lf 1116982328255512604) (lf 121506572181645) (lf 121506572181645)) (node (lf 11658630518499585720348) (lf 1117024657037197336) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1990891) (lf 9150666034429723279432) (lf 1990891) (lf 1990891)) (node (lf 2056431) (lf 8117477196528920117260) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 155655) (lf 2105537) (lf 6936741465019331723284) (lf 155655)) (node (lf 1319055) (lf 864786796906020910) (lf 1319055) (lf 1319055)) (node (lf 1581247) (lf 7379508363183486566428) (lf 1581247) (lf 1581247)) (node (lf 6912794663) (lf 9150548944137946316878) (lf 6912794663) (lf 6912794663))) (node (node (lf 109960827576454) (lf 3309867) (lf 8560136018197622521894) (lf 109960827576454)) (node (lf 11745452171) (lf 1135043456478969976) (lf 11745452171) (lf 11745452171)) (node (lf 127556839325832) (lf 1135007169977434152) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449731119) (lf 1098969576328912934) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140957193) (lf 3391835) (lf 945857084065988664) (lf 1140957193)) (node (lf 3557187605) (lf 8043645186436697161744) (lf 3557187605) (lf 3557187605)) (node (lf 1513271052682723344) (lf 9297978767246163886132) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 9298276040563618513076) (lf 7453151213295266594824) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 84626873552489231146975240) (lf 100066497421366) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 66524816023593) (lf 1116991671687872536) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398229021) (lf 9298276008120105762874) (lf 51133398229021) (lf 51133398229021)) (node (lf 68727732084845) (lf 990866692060708872) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 872488965) (lf 3211529) (lf 8560117993903508357140) (lf 872488965)) (node (lf 1319069) (lf 837769597188259894) (lf 1319069) (lf 1319069)) (node (lf 614467) (lf 7527136358968959959068) (lf 614467) (lf 614467)) (node (lf 66527500509225) (lf 630578720997998600) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624500363) (lf 3391803) (lf 9002812842170206535722) (lf 13624500363)) (node (lf 11142328850567594852390) (lf 702640709391581200) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 129207314768011) (lf 918844280247222312) (lf 129207314768011) (lf 129207314768011)) (node (lf 8657969261) (lf 990895278490615868) (lf 8657969261) (lf 8657969261))) (node (node (lf 10134659219) (lf 3342691) (lf 9002902924058358759484) (lf 10134659219)) (node (lf 103915996995733) (lf 9298077826646756917264) (lf 103915996995733) (lf 103915996995733)) (node (lf 1810643) (lf 7896107282434980642868) (lf 1810643) (lf 1810643)) (node (lf 16577650871) (lf 6789167505832317108232) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111123) (lf 1080953530431176720) (lf 14698111123) (lf 14698111123)) (node (lf 67623924949035) (lf 927847081589604376) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810589) (lf 9150512907644345892928) (lf 1810589) (lf 1810589)) (node (lf 139105067245757) (lf 6936723446222775697420) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 4764852231) (lf 3178773) (lf 990873288056700948) (lf 4764852231)) (node (lf 56628003282983) (lf 927847087293972544) (lf 56628003282983) (lf 56628003282983)) (node (lf 56630687883271) (lf 8043699236229295472668) (lf 56630687883271) (lf 56630687883271)) (node (lf 1080992019110461640) (lf 846753702135431180) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13758472331) (lf 3293511) (lf 9002839868166017318962) (lf 13758472331)) (node (lf 1974465) (lf 900799095143464976) (lf 1974465) (lf 1974465)) (node (lf 59929625468941) (lf 1135020364117164072) (lf 59929625468941) (lf 59929625468941)) (node (lf 16577880275) (lf 990907373118521426) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182728842672787832836) (lf 3457393) (lf 1044943972449714246) (lf 10182728842672787832836)) (node (lf 93696104730989123407855654) (lf 810733698323546136) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164807) (lf 9150566944242804670516) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554793) (lf 7453313342881852227592) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85837127663781805736280084) (lf 136350381572120) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227823600260169882) (lf 1080976068271767576) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942181) (lf 9298077857433082495048) (lf 942181) (lf 942181)) (node (lf 1007735) (lf 7453313345080875483148) (lf 1007735) (lf 1007735)))) (node (node (node (lf 22541666164741) (lf 3473695) (lf 8117369124431514189862) (lf 22541666164741)) (node (lf 2751782921) (lf 981896879892283468) (lf 2751782921) (lf 2751782921)) (node (lf 1035945575865442438) (lf 918829986595848232) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 68727060930667) (lf 1098959680724000788) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5301723143) (lf 3195219) (lf 8560136028093227171896) (lf 5301723143)) (node (lf 133603213615283) (lf 7600869285471334072336) (lf 133603213615283) (lf 133603213615283)) (node (lf 130855776862350) (lf 7600923345159537033262) (lf 130855776862350) (lf 130855776862350)) (node (lf 13724936101522781798452) (lf 6567671468958578475016) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5838659591) (lf 3219847) (lf 1099005860212736104) (lf 5838659591)) (node (lf 35737953558581) (lf 109955994943512) (lf 35737953558581) (lf 35737953558581)) (node (lf 67626072694859) (lf 7379562422871689527354) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615707) (lf 891787498916200456) (lf 8389615707) (lf 8389615707))) (node (node (lf 8117288054694580748428) (lf 100066497314856) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557187741) (lf 837755296490520604) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876069) (lf 8043708269816829296716) (lf 1876069) (lf 1876069)) (node (lf 1958079) (lf 76973062422540) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1106053) (lf 3227907) (lf 6789203541226405904404) (lf 1106053)) (node (lf 1564827) (lf 963865988708352046) (lf 1564827) (lf 1564827)) (node (lf 1581121) (lf 9297969746852769595420) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 9298140911126400680014) (lf 15638257831) (lf 15638257831))) (node (node (lf 1812045835) (lf 3457327) (lf 7748542329347709157414) (lf 1812045835)) (node (lf 15771984011) (lf 810727101253746704) (lf 15771984011) (lf 15771984011)) (node (lf 99740291233317385855918146) (lf 963872580610506792) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194287) (lf 93465736896554) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956873) (lf 3178845) (lf 1098979471933505592) (lf 9731956873)) (node (lf 33538930286613) (lf 7527172381168909221904) (lf 33538930286613) (lf 33538930286613)) (node (lf 50033618214931) (lf 8855274923874838855732) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147447) (lf 666607518889443336) (lf 8121147447) (lf 8121147447))) (node (node (lf 84628054252200188107194376) (lf 89619861667856) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 136901614297269) (lf 918834384642424856) (lf 136901614297269) (lf 136901614297269)) (node (lf 1567303803656044572) (lf 8855337980866691924032) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 70926889492541) (lf 1098953083654602760) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 106501) (lf 3326217) (lf 7453331363877431509012) (lf 106501)) (node (lf 1400995) (lf 927841589735833654) (lf 1400995) (lf 1400995)) (node (lf 1876169) (lf 8855301932278463594524) (lf 1876169) (lf 1876169)) (node (lf 108807751456828358694338600) (lf 945830694914506760) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 42333143932939) (lf 3350935) (lf 8560118005998136262698) (lf 42333143932939)) (node (lf 11745452175) (lf 7379400270195359711248) (lf 11745452175) (lf 11745452175)) (node (lf 1053962173263995018) (lf 1080973869248479272) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 140753663541480) (lf 945864779774967878) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14161207443) (lf 3260777) (lf 990895278289256508) (lf 14161207443)) (node (lf 134702859493557) (lf 9150512881256066826256) (lf 134702859493557) (lf 134702859493557)) (node (lf 2007261) (lf 9298059832039456702516) (lf 2007261) (lf 2007261)) (node (lf 66528440295513) (lf 8117333079141820743688) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 8043618171440365453450) (lf 10939072536) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399648939) (lf 1116998268757737496) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980353229) (lf 9150548936441364922432) (lf 16980353229) (lf 16980353229)) (node (lf 141304224522429) (lf 747674511205515276) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 10134560903) (lf 3375385) (lf 9003001981259928535060) (lf 10134560903)) (node (lf 10847144907794660253702) (lf 1116998271643877440) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 98531217821732469624815622) (lf 7896134290838605381660) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925227) (lf 990868890211549196) (lf 1925227) (lf 1925227))) (node (node (lf 13758505101) (lf 3244363) (lf 9002920932959310135346) (lf 13758505101)) (node (lf 32439284441139) (lf 981863889644093456) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832738445) (lf 1135024762163740712) (lf 14832738445) (lf 14832738445)) (node (lf 16309182643) (lf 120952655151192) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312403) (lf 3195253) (lf 111057922883658) (lf 10537312403)) (node (lf 101717107957911) (lf 918820090991050776) (lf 101717107957911) (lf 101717107957911)) (node (lf 135254360342678) (lf 7084387493895012302902) (lf 135254360342678) (lf 135254360342678)) (node (lf 141303956283577) (lf 8560117987306438590472) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 86322065875085) (lf 819744752848519196) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311931) (lf 1080977167783411736) (lf 68723839311931) (lf 68723839311931)) (node (lf 13060808272824844976194) (lf 9150512912042392404040) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 974943) (lf 8560117989505461846028) (lf 974943) (lf 974943)))) (node (node (node (lf 40134926082057) (lf 3195173) (lf 6936804525309719674918) (lf 40134926082057)) (node (lf 57727112241161) (lf 1135019264605519939) (lf 57727112241161) (lf 57727112241161)) (node (lf 4899528713) (lf 864790088797028392) (lf 4899528713) (lf 4899528713)) (node (lf 13429788193594314408036) (lf 860285396503117862) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11745239183) (lf 3342675) (lf 891813887195267128) (lf 11745239183)) (node (lf 6863008549520194945170) (lf 9150395787665754980368) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5302231057) (lf 7527172397661583638574) (lf 5302231057) (lf 5302231057)) (node (lf 136905641320629) (lf 7748263089678137262088) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12282159239) (lf 3441021) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558553) (lf 119852807553048) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608357357895706) (lf 9298023806540972556346) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 7748542312855034740744) (lf 8255135803) (lf 8255135803))) (node (node (lf 8117414157133615890572) (lf 109962102112296) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953559221) (lf 927827290380107804) (lf 12953559221) (lf 12953559221)) (node (lf 7852630117) (lf 8043744298613848326220) (lf 7852630117) (lf 7852630117)) (node (lf 8658067569) (lf 1044912086612508684) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1138823) (lf 3293443) (lf 8560090972305744085012) (lf 1138823)) (node (lf 2214830105) (lf 1135002774548742190) (lf 2214830105) (lf 2214830105)) (node (lf 11806492703664705601568) (lf 7379535384781250838556) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781927) (lf 8855419057754612645974) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033517067) (lf 3227955) (lf 91266713583654) (lf 5033517067)) (node (lf 1400973) (lf 900799095143333904) (lf 1400973) (lf 1400973)) (node (lf 99740291233317385788735498) (lf 900825483422728232) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 101160975851576) (lf 16040911023) (lf 16040911023))) (node (node (lf 720655664502898824) (lf 3293533) (lf 1044936275868319800) (lf 720655664502898824)) (node (lf 64325255864341) (lf 8855337954478412857360) (lf 64325255864341) (lf 64325255864341)) (node (lf 12470512453668770955282) (lf 7600923348458071916596) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130803) (lf 6936723444023752441864) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107144219) (lf 837759150552727568) (lf 6107144219) (lf 6107144219)) (node (lf 1116998273120780468) (lf 864793387331960856) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14832853197) (lf 7896125303430559924288) (lf 14832853197) (lf 14832853197)) (node (lf 68726792364093) (lf 6936642381429482881036) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1122437) (lf 3260685) (lf 8560136008302017871892) (lf 1122437)) (node (lf 160532187643908) (lf 864793393975787578) (lf 160532187643908) (lf 160532187643908)) (node (lf 1876101) (lf 7600959364060951412764) (lf 1876101) (lf 1876101)) (node (lf 132506789404873) (lf 1044909887320743944) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9887580933094851559428) (lf 3473729) (lf 909820589123387434) (lf 9887580933094851559428)) (node (lf 96218744414351) (lf 8855139796094808195088) (lf 96218744414351) (lf 96218744414351)) (node (lf 7315497035) (lf 963882476215304232) (lf 7315497035) (lf 7315497035)) (node (lf 7986896979) (lf 108858899685446) (lf 7986896979) (lf 7986896979))) (node (node (lf 7748434236364146507923) (lf 3195245) (lf 8560280145480326545468) (lf 7748434236364146507923)) (node (lf 1098981675520925874) (lf 9150548910053085855760) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 134155184259220) (lf 8855355988668131672116) (lf 134155184259220) (lf 134155184259220)) (node (lf 70926621024345) (lf 6789203534629336137736) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 18143888187405) (lf 102265520603160) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816351084699) (lf 963880277192015896) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 9150666030031676768320) (lf 778319) (lf 778319)) (node (lf 9445872513900345000124) (lf 765688908372852748) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13355835527) (lf 3522841) (lf 6567806593440074252326) (lf 13355835527)) (node (lf 127005875364007) (lf 918844280247222339) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023060679) (lf 9298086840443081441308) (lf 127008023060679) (lf 127008023060679)) (node (lf 8255266891) (lf 860278798225293332) (lf 8255266891) (lf 8255266891))) (node (node (lf 7526974222789667537028) (lf 3490127) (lf 9003001997752602951730) (lf 7526974222789667537028)) (node (lf 63225878470707) (lf 7084333429808762830864) (lf 63225878470707) (lf 63225878470707)) (node (lf 5302214671) (lf 1117024657037197352) (lf 5302214671) (lf 5302214671)) (node (lf 66528306159669) (lf 1044956066809110620) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 12147990677) (lf 3252619) (lf 1098989367538319434) (lf 12147990677)) (node (lf 100617327796375) (lf 1080949679992307736) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882073) (lf 9298023804341949300790) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445854497302812360888) (lf 7453331357280361742344) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88521223348365) (lf 918823944650850332) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738221977629) (lf 1080981565829988376) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876131) (lf 9298122893429356281928) (lf 1876131) (lf 1876131)) (node (lf 2105591) (lf 8560136003903971360780) (lf 2105591) (lf 2105591)))) (node (node (node (lf 79791760605869319544422404) (lf 3326245) (lf 828753596807315494) (lf 79791760605869319544422404)) (node (lf 10920940896786378440712) (lf 1135020366734786638) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7047159881) (lf 1080962874132037672) (lf 7047159881) (lf 7047159881)) (node (lf 13429788193594314358860) (lf 945860936248999974) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 11745222791) (lf 3539287) (lf 909828285704781880) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 9297978747454954586128) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7583932489) (lf 9150512897748741242926) (lf 7583932489) (lf 7583932489)) (node (lf 139104933028021) (lf 630578721870413832) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13745439023113) (lf 3359103) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524279136281) (lf 864786790262095896) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733373595) (lf 9150503897146556252218) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980598971) (lf 9002920909869565952008) (lf 16980598971) (lf 16980598971))) (node (node (lf 221207) (lf 117658683621416) (lf 221207) (lf 221207)) (node (lf 16980091061) (lf 1116978477548240924) (lf 16980091061) (lf 16980091061)) (node (lf 1908965) (lf 8855419052257054507084) (lf 1908965) (lf 1908965)) (node (lf 8657969217) (lf 6789149498030877360148) (lf 8657969217) (lf 8657969217)))))) (node (node (node (node (node (lf 155653) (lf 2105593) (lf 747678909252026388) (lf 155653)) (node (lf 86441664369572614215221262) (lf 810743601377476654) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516155) (lf 6715425576528734748700) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 9298276018015710412876) (lf 7047274567) (lf 7047274567))) (node (node (lf 900799099506311300) (lf 3162411) (lf 7453331373773036159014) (lf 900799099506311300)) (node (lf 1342130966160039946) (lf 1135026963804553306) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 13490512009) (lf 918834384642424872) (lf 13490512009) (lf 13490512009)) (node (lf 7449960527) (lf 105014501408806) (lf 7449960527) (lf 7449960527))) (node (node (lf 1140973581) (lf 3293529) (lf 945857082723811384) (lf 1140973581)) (node (lf 4094074931) (lf 7527136352371890192400) (lf 4094074931) (lf 4094074931)) (node (lf 1513252360850833424) (lf 7084369478396991160372) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 139104664461493) (lf 6789068426640514777096) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 48929945329673) (lf 3506559) (lf 48929945329673) (lf 48929945329673)) (node (lf 66524279119913) (lf 900818886352863256) (lf 66524279119913) (lf 66524279119913)) (node (lf 1126020317460381850) (lf 9298140900131284402234) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16846119099) (lf 74774039166984) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1335443) (lf 3383707) (lf 7748461254658811691028) (lf 1335443)) (node (lf 4362346513) (lf 927840490224205876) (lf 4362346513) (lf 4362346513)) (node (lf 17248559289) (lf 9150422815860589019164) (lf 17248559289) (lf 17248559289)) (node (lf 66528037642313) (lf 9150666044325327929434) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476787339) (lf 3473719) (lf 9003056034351061729318) (lf 11476787339)) (node (lf 25841409253391) (lf 1080943082922508304) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410282221707) (lf 1080969471201902632) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584211049) (lf 909830485197799484) (lf 7584211049) (lf 7584211049))) (node (node (lf 3422740499) (lf 3195235) (lf 8117459208518689669180) (lf 3422740499)) (node (lf 103916265447603) (lf 8043699229632225706000) (lf 103916265447603) (lf 103916265447603)) (node (lf 16309248211) (lf 9298023803242437673012) (lf 16309248211) (lf 16309248211)) (node (lf 16577880247) (lf 747672312182259720) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550643867) (lf 927831143100301328) (lf 12550643867) (lf 12550643867)) (node (lf 33539064487979) (lf 1135009369000722456) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733389981) (lf 7896134310629814681664) (lf 121510733389981) (lf 121510733389981)) (node (lf 114852565098911132447113276) (lf 9002677717688710758412) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1006706695) (lf 3440913) (lf 909808495837659156) (lf 1006706695)) (node (lf 1368103) (lf 1116994973108994106) (lf 1368103) (lf 1368103)) (node (lf 43435608825863) (lf 9298059818845317169180) (lf 43435608825863) (lf 43435608825863)) (node (lf 136905372803273) (lf 666609717040283660) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9887797112474236461060) (lf 3211591) (lf 7305739413381651562546) (lf 9887797112474236461060)) (node (lf 1974447) (lf 819734300642836496) (lf 1974447) (lf 1974447)) (node (lf 7315628109) (lf 963883575726948392) (lf 7315628109) (lf 7315628109)) (node (lf 16846332147) (lf 111057922941002) (lf 16846332147) (lf 16846332147))) (node (node (lf 15944596496389) (lf 3285391) (lf 909835983628353606) (lf 15944596496389)) (node (lf 65424767508531) (lf 9298239956233342550032) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426915254343) (lf 8855401024664405458996) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643491687329514818043960) (lf 9002812823478508863496) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 51131384569869) (lf 113260637044760) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150620029098) (lf 927853678659469336) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2097312) (lf 8043699260418551283784) (lf 2097312) (lf 2097312)) (node (lf 1056887) (lf 9002812825677532119052) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1122313) (lf 3522845) (lf 6789203551122010554406) (lf 1122313)) (node (lf 1035927981061849222) (lf 927853684363739212) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 963883583378350214) (lf 9298239962830412316700) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16846250155) (lf 990873288258060308) (lf 16846250155) (lf 16846250155))) (node (node (lf 3154239499) (lf 3293521) (lf 7748479288848530505784) (lf 3154239499)) (node (lf 100617462112403) (lf 7084360451406527102992) (lf 100617462112403) (lf 100617462112403)) (node (lf 130855776895174) (lf 7084387489496965791790) (lf 130855776895174) (lf 130855776895174)) (node (lf 112434676557187077582389300) (lf 134148204101727) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1677910023) (lf 3506553) (lf 127550597431384) (lf 1677910023)) (node (lf 9076653869361651826838) (lf 100059182333976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900403601495359512) (lf 8043708257722201391158) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056315) (lf 846751503984590856) (lf 2056315) (lf 2056315))) (node (node (lf 121508719730837) (lf 1134996726765027356) (lf 121508719730837) (lf 121508719730837)) (node (lf 11658900736126696718364) (lf 1135039055815114776) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1925283) (lf 9298239987019668127816) (lf 1925283) (lf 1925283)) (node (lf 2056383) (lf 8560235083095773691916) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 548871) (lf 3162371) (lf 765693306419363860) (lf 548871)) (node (lf 1564833) (lf 900815593925050414) (lf 1564833) (lf 1564833)) (node (lf 1564859) (lf 7527082315773431414812) (lf 1564859) (lf 1564859)) (node (lf 16040927463) (lf 9298122896727891165262) (lf 16040927463) (lf 16040927463))) (node (node (lf 109960827576452) (lf 3326251) (lf 846767996659007526) (lf 109960827576452)) (node (lf 15772016811) (lf 702640708586242064) (lf 15772016811) (lf 15772016811)) (node (lf 1663051) (lf 864793387331960872) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 860288695306485802) (lf 16175194347) (lf 16175194347))) (node (node (lf 2214731789) (lf 3440987) (lf 990893079266000952) (lf 2214731789)) (node (lf 7852171315) (lf 8855301925681393827856) (lf 7852171315) (lf 7852171315)) (node (lf 1513271052548505616) (lf 7084387492795500675124) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 2023543) (lf 666607517547266056) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252200188107210772) (lf 136350381572163) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 66524816023577) (lf 1135006070465789976) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718605853) (lf 7527172407557188288576) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732019261) (lf 9003001974662858768392) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1409359877) (lf 3227913) (lf 828743702544842772) (lf 1409359877)) (node (lf 1319057) (lf 864791194952532022) (lf 1319057) (lf 1319057)) (node (lf 680003) (lf 7600923335263932383260) (lf 680003) (lf 680003)) (node (lf 108807751488355205487820872) (lf 666607515869544456) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 7453250302387237781643) (lf 3440955) (lf 7305739408983605051434) (lf 7453250302387237781643)) (node (lf 11142328850567594852366) (lf 6641530507245635469328) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1053962173398221003) (lf 927851479636181032) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 13577380161132323242088) (lf 1044938474623066172) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10403094675) (lf 3178857) (lf 909830484728037436) (lf 10403094675)) (node (lf 134702859460787) (lf 7896134284241535614992) (lf 134702859460787) (lf 134702859460787)) (node (lf 16443482323) (lf 8043681235024925491252) (lf 16443482323) (lf 16443482323)) (node (lf 9150697582724241866934) (lf 6936741458422261956616) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550627467) (lf 1116982327450206224) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 963875879145439256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353229) (lf 9298086860234290741312) (lf 16980353229) (lf 16980353229)) (node (lf 139105067049149) (lf 747674509863337996) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4765048839) (lf 3277077) (lf 81371108933652) (lf 4765048839)) (node (lf 56627600613383) (lf 963875884313002048) (lf 56627600613383) (lf 56627600613383)) (node (lf 98531217821735768226848834) (lf 8855355975473992138780) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1117020816129425608) (lf 891789698409218060) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9731940485) (lf 3342663) (lf 8560136024794692288562) (lf 9731940485)) (node (lf 1974417) (lf 918813493921382416) (lf 1974417) (lf 1974417)) (node (lf 14832738507) (lf 981902372551442472) (lf 14832738507) (lf 14832738507)) (node (lf 16577880243) (lf 1044950569250971730) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182836929063844724740) (lf 3482023) (lf 9003056051943247773766) (lf 10182836929063844724740)) (node (lf 93696104730989123407855638) (lf 837755296490422296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 9150666023434607001652) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775554745) (lf 7748461248061741924360) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127663781805736280076) (lf 138549404860440) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548349) (lf 1117004865827602456) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 7896134315027861192776) (lf 876647) (lf 876647)) (node (lf 1007727) (lf 7748461250260765179916) (lf 1007727) (lf 1007727)))) (node (node (node (lf 22541666230281) (lf 3490079) (lf 8560090982201348735014) (lf 22541666230281)) (node (lf 7046766631) (lf 1080976071694614604) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 1116988373152940072) (lf 1646665) (lf 1646665)) (node (lf 68727060930661) (lf 1098983322371915796) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5301985295) (lf 3227987) (lf 846777892263657528) (lf 5301985295)) (node (lf 133602810945683) (lf 7896017190651223769104) (lf 133602810945683) (lf 133602810945683)) (node (lf 1071970524325265550) (lf 8855301942174068244526) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13724936103172250566708) (lf 6789032397843495747592) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5838921751) (lf 3375485) (lf 5838921751) (lf 5838921751)) (node (lf 31339772813353) (lf 112155286634520) (lf 31339772813353) (lf 31339772813353)) (node (lf 50033349713947) (lf 7527136375461634375738) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615675) (lf 8560181037701221892104) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117414157133615939732) (lf 102265520603176) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685107381) (lf 864776894657396764) (lf 12685107381) (lf 12685107381)) (node (lf 7315726437) (lf 8855365009061525962828) (lf 7315726437) (lf 7315726437)) (node (lf 1153058960071049406) (lf 1098955282677694476) (lf 1153058960071049406) (lf 1153058960071049406))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 6936777493816350752788) (lf 1138821)) (node (lf 1237135) (lf 981880387217866798) (lf 1237135) (lf 1237135)) (node (lf 11806208975238779568160) (lf 7084369465202851627036) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911047) (lf 9150666037728258162766) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885787659) (lf 3506479) (lf 9002920926362240368678) (lf 2885787659)) (node (lf 129204361715851) (lf 819734300642705424) (lf 129204361715851) (lf 129204361715851)) (node (lf 99739700883462732043010058) (lf 1080966172666970152) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943823) (lf 97863783407666) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731940489) (lf 3195229) (lf 8560280143281303289912) (lf 9731940489)) (node (lf 64325524332597) (lf 7600959357463881646096) (lf 64325524332597) (lf 64325524332597)) (node (lf 12470512453668972421186) (lf 9297996781644673400884) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986798679) (lf 9002677715489687502856) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 783715955024183312) (lf 1269787) (lf 1269787)) (node (lf 136902151184567) (lf 963870381587218456) (lf 136902151184567) (lf 136902151184567)) (node (lf 12839492372788972978204) (lf 9150485886046581620800) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 68727329366109) (lf 6124985642184786214924) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 172037) (lf 3178765) (lf 7748479269057321205780) (lf 172037)) (node (lf 1466531) (lf 1080963977066709046) (lf 1466531) (lf 1466531)) (node (lf 1646725) (lf 9150449837458353291292) (lf 1646725) (lf 1646725)) (node (lf 108807751488355205487591464) (lf 74772696784904) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 15944059559941) (lf 3375425) (lf 828755797172748330) (lf 15944059559941)) (node (lf 16040452267) (lf 7526974222785304559632) (lf 16040452267) (lf 16040452267)) (node (lf 1053962173398212746) (lf 1117002666804314152) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1990771) (lf 108858027212870) (lf 1990771) (lf 1990771))) (node (node (lf 12013756563) (lf 3309929) (lf 1044938474623008828) (lf 12013756563)) (node (lf 134702591025301) (lf 9298086833846011674640) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810581) (lf 7600977391653600460852) (lf 1810581) (lf 1810581)) (node (lf 66528306077785) (lf 8560054936911655288840) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1286173) (lf 95668450738200) (lf 1286173) (lf 1286173)) (node (lf 103916399648923) (lf 1135012667535654936) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832738461) (lf 9298122889031309770816) (lf 14832738461) (lf 14832738461)) (node (lf 139104664395965) (lf 9002758782482003574796) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 11208302727) (lf 3408153) (lf 1044916484659019796) (lf 11208302727)) (node (lf 10847144912192706764806) (lf 1135012670153392192) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 118211393167559) (lf 8043708243428550230044) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742795) (lf 1044912086343999500) (lf 7315742795) (lf 7315742795))) (node (node (lf 10537246853) (lf 3260747) (lf 9002956961756329164850) (lf 10537246853)) (node (lf 32439150206995) (lf 1080943082922639376) (lf 32439150206995) (lf 32439150206995)) (node (lf 120960038027404) (lf 1080983764853276712) (lf 120960038027404) (lf 120960038027404)) (node (lf 9224480056519836713138) (lf 127550328922200) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12147925139) (lf 3277173) (lf 1098989367538155594) (lf 12147925139)) (node (lf 135802102669491) (lf 927827290380009496) (lf 135802102669491) (lf 135802102669491)) (node (lf 135254360244374) (lf 7379562420672666271798) (lf 135254360244374) (lf 135254360244374)) (node (lf 136905641238713) (lf 828737105475076104) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 103914386186389) (lf 837759151358033948) (lf 103914386186389) (lf 103914386186389)) (node (lf 33539064504349) (lf 1117005965339246616) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892581) (lf 9298086864632337252424) (lf 1892581) (lf 1892581)) (node (lf 909407) (lf 828739304498331660) (lf 909407) (lf 909407)))) (node (node (node (lf 79790579942186610048679940) (lf 3227941) (lf 7305739406784581795878) (lf 79790579942186610048679940)) (node (lf 3825541129) (lf 963883580894396494) (lf 3825541129) (lf 3825541129)) (node (lf 57730333745223) (lf 918833285130780712) (lf 57730333745223) (lf 57730333745223)) (node (lf 13429734148749317144652) (lf 860288695038050342) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13892722831) (lf 3359063) (lf 8560181064089500958776) (lf 13892722831)) (node (lf 8929061901273753084066) (lf 9297969740255699828752) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 7583948873) (lf 8855337970971087274030) (lf 7583948873) (lf 7583948873)) (node (lf 139104664576181) (lf 630578720528236552) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14429642887) (lf 3473789) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023607) (lf 131948911853592) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825607806998102042) (lf 8855337977568157040698) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980599027) (lf 909801897425715208) (lf 16980599027) (lf 16980599027))) (node (node (lf 270363) (lf 112161125400616) (lf 270363) (lf 270363)) (node (lf 12953559197) (lf 963856087935942684) (lf 12953559197) (lf 12953559197)) (node (lf 893029) (lf 8855401037858544992332) (lf 893029) (lf 893029)) (node (lf 8658067521) (lf 9003056020057410568204) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 9002812830075578630164) (lf 1204359)) (node (lf 2214830097) (lf 819754099167117364) (lf 2214830097) (lf 2214830097)) (node (lf 11806492703664705568800) (lf 7527109337371195686940) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15503777959) (lf 9150566962934502342742) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 3277107) (lf 1098969576328855590) (lf 9597722763)) (node (lf 12684976269) (lf 918813493921251344) (lf 12684976269) (lf 12684976269)) (node (lf 120410416455883) (lf 918839882200645672) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040714415) (lf 105015709204536) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 3342685) (lf 9003056044246666379320) (lf 1204243)) (node (lf 4094074901) (lf 9150485859658302554128) (lf 4094074901) (lf 4094074901)) (node (lf 102158438020456222074355730) (lf 7896071253637961613364) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130791) (lf 7453232278088559411208) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959644179) (lf 864780748316999696) (lf 3959644179) (lf 3959644179)) (node (lf 136351858475188) (lf 900822184887795736) (lf 136351858475188) (lf 136351858475188)) (node (lf 16980353243) (lf 8043699256020504772672) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658419804) (lf 7453151215494289850380) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 10000375941) (lf 3293453) (lf 846758101054357524) (lf 10000375941)) (node (lf 160535408967720) (lf 918836589504331834) (lf 160535408967720) (lf 160535408967720)) (node (lf 125358017413252) (lf 7896107269240841109532) (lf 125358017413252) (lf 125358017413252)) (node (lf 136904835915977) (lf 74774039224328) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81000833945388945089052676) (lf 3506497) (lf 93465736839210) (lf 81000833945388945089052676)) (node (lf 131403384971431) (lf 9150287701274697891856) (lf 131403384971431) (lf 131403384971431)) (node (lf 5167996941) (lf 981896874993221672) (lf 5167996941) (lf 5167996941)) (node (lf 7986896947) (lf 1098987168514957382) (lf 7986896947) (lf 7986896947))) (node (node (lf 1220629) (lf 3244397) (lf 990895279363031100) (lf 1220629)) (node (lf 1098979476296319124) (lf 9298122862643030704144) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1761367) (lf 9150503893848021368884) (lf 1761367) (lf 1761367)) (node (lf 66527500640313) (lf 6936777487219280986120) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 33537319477261) (lf 105564055535640) (lf 33537319477261) (lf 33537319477261)) (node (lf 138001260109995) (lf 981894675969933336) (lf 138001260109995) (lf 138001260109995)) (node (lf 2097372) (lf 9298239982621621616704) (lf 2097372) (lf 2097372)) (node (lf 1153060609606779068) (lf 8560054939110678544396) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 11208417415) (lf 3375389) (lf 6789167522324991524902) (lf 11208417415)) (node (lf 127005338427527) (lf 981894680869027912) (lf 127005338427527) (lf 127005338427527)) (node (lf 118210990497927) (lf 8043744272225569259548) (lf 118210990497927) (lf 118210990497927)) (node (lf 7181262891) (lf 828743699524943892) (lf 7181262891) (lf 7181262891))) (node (node (lf 1171471) (lf 3178833) (lf 1044932977333436466) (lf 1171471)) (node (lf 11289920813158069854226) (lf 7527055287578597376016) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 5302181903) (lf 1135039055815114792) (lf 5302181903) (lf 5302181903)) (node (lf 68727329415221) (lf 120953527591004) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12147925125) (lf 3375481) (lf 115455969394770) (lf 12147925125)) (node (lf 135801968418983) (lf 1116978477548142616) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526426767385) (lf 7527172402059630149686) (lf 66526426767385) (lf 66526426767385)) (node (lf 1153058410315284664) (lf 7748479262460251439112) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103914654638229) (lf 927831143905607708) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723839311925) (lf 1117010363385823256) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925351) (lf 8855419050058031251528) (lf 1925351) (lf 1925351)) (node (lf 2105583) (lf 846753703007846412) (lf 2105583) (lf 2105583)))) (node (node (node (lf 79791760605869320014209028) (lf 3162407) (lf 8560118003799113007142) (lf 79791760605869320014209028)) (node (lf 1400875) (lf 981902377450422358) (lf 1400875) (lf 1400875)) (node (lf 5973286921) (lf 1116991671687872552) (lf 5973286921) (lf 5973286921)) (node (lf 1957999) (lf 105014501244966) (lf 1957999) (lf 1957999))) (node (node (lf 13892706439) (lf 3178841) (lf 8117477220718175928376) (lf 13892706439)) (node (lf 1482805) (lf 7084387473004291375120) (lf 1482805) (lf 1482805)) (node (lf 5167980561) (lf 8855401021365870575662) (lf 5167980561) (lf 5167980561)) (node (lf 16712114405) (lf 9002641686692668473352) (lf 16712114405) (lf 16712114405))) (node (node (lf 48929945346069) (lf 3383707) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953542185) (lf 918829986595848216) (lf 35737953542185) (lf 35737953542185)) (node (lf 138003407855819) (lf 9298077849736501100602) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 945830694444744712) (lf 16846315739) (lf 16846315739))) (node (node (lf 221199) (lf 119857706909736) (lf 221199) (lf 221199)) (node (lf 16980091037) (lf 1134992876326158364) (lf 16980091037) (lf 16980091037)) (node (lf 2007269) (lf 9150566957436944203852) (lf 2007269) (lf 2007269)) (node (lf 17249050873) (lf 6936723450620822208532) (lf 17249050873) (lf 17249050873)))))) (node (node (node (node (node (lf 548869) (lf 17249018049) (lf 9002758786880050085908) (lf 548869)) (node (lf 1319067) (lf 819750800632234030) (lf 1319067) (lf 1319067)) (node (lf 516151) (lf 6862999529118679597084) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 8043744299713359953998) (lf 7047274535) (lf 7047274535))) (node (node (lf 900799099506311300) (lf 3244331) (lf 846767995316830246) (lf 900799099506311300)) (node (lf 1342130966965346314) (lf 1117024659922944112) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 128106595147913) (lf 927841584031383592) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960495) (lf 91266713640998) (lf 7449960495) (lf 7449960495))) (node (node (lf 1140973577) (lf 3342681) (lf 8117513249515194957880) (lf 1140973577)) (node (lf 33538661834773) (lf 7600923328666862616592) (lf 33538661834773) (lf 33538661834773)) (node (lf 12396716463577138528272) (lf 7379517383576880857140) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16980549813) (lf 6936642379230459625480) (lf 16980549813) (lf 16980549813))) (node (node (lf 48932092846101) (lf 3539327) (lf 48932092846101) (lf 48932092846101)) (node (lf 66524279119897) (lf 918833285130780696) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810525) (lf 9150666026733141884986) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 1098953083654438920) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 729663413244969092) (lf 3457287) (lf 828743701202665492) (lf 729663413244969092)) (node (lf 10805813393) (lf 1080962877555081268) (lf 10805813393) (lf 10805813393)) (node (lf 9445602264933595545760) (lf 9297996768450533867548) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 66528037642281) (lf 9298276037806919712880) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476885643) (lf 3506487) (lf 1098969576329019430) (lf 11476885643)) (node (lf 61026049810471) (lf 1116971880478343184) (lf 61026049810471) (lf 61026049810471)) (node (lf 129207314800843) (lf 1116998268757737512) (lf 129207314800843) (lf 129207314800843)) (node (lf 70926084186217) (lf 945859282216828988) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5570256915) (lf 3228003) (lf 8560181066288524214332) (lf 5570256915)) (node (lf 101716973740181) (lf 8855355968876922372112) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698569875) (lf 7527172400960118521908) (lf 14698569875) (lf 14698569875)) (node (lf 16577781975) (lf 9002758780282980319240) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698127515) (lf 963859940119330832) (lf 14698127515) (lf 14698127515)) (node (lf 67624059232307) (lf 900825483422728216) (lf 67624059232307) (lf 67624059232307)) (node (lf 1810637) (lf 8043708263219759530048) (lf 1810637) (lf 1810637)) (node (lf 114852675792886373586534460) (lf 6567788564747913576460) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2617319431) (lf 3457297) (lf 9002920916466635718676) (lf 2617319431)) (node (lf 30239724216359) (lf 1135009371618508858) (lf 30239724216359) (lf 30239724216359)) (node (lf 56630687899719) (lf 7600977378459460927516) (lf 56630687899719) (lf 56630687899719)) (node (lf 9150666052579048063176) (lf 860278797688422412) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9731940491) (lf 3227975) (lf 828760193877082162) (lf 9731940491)) (node (lf 12953444497) (lf 837748699420753936) (lf 12953444497) (lf 12953444497)) (node (lf 6241755149) (lf 1080977167783411752) (lf 6241755149) (lf 6241755149)) (node (lf 16443662547) (lf 1098989367538212938) (lf 16443662547) (lf 16443662547))) (node (node (lf 29139004497941) (lf 3375473) (lf 1044943972181147718) (lf 29139004497941)) (node (lf 65424633258007) (lf 9298275985030361579536) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215151126) (lf 9298122882434240004148) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445145505848) (lf 6936804508817045258248) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85835946946058649289785356) (lf 117658683621400) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9224227824150620029082) (lf 963882476215304216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 8855355999663247949896) (lf 843877) (lf 843877)) (node (lf 1056879) (lf 6936804511016068513804) (lf 1056879) (lf 1056879)))) (node (node (node (lf 22541129293831) (lf 3359007) (lf 6936777503711955402790) (lf 22541129293831)) (node (lf 8486322024707295297670) (lf 927853678659469379) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035941177416278150) (lf 9298275991627431346204) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15772246187) (lf 1044916484390510612) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301723147) (lf 3342673) (lf 846777890921480248) (lf 5301723147)) (node (lf 133602945179827) (lf 7379508356586416799760) (lf 133602945179827) (lf 133602945179827)) (node (lf 113813011087502) (lf 7527109347266800336942) (lf 113813011087502) (lf 113813011087502)) (node (lf 13724936103172250681396) (lf 5460866824533992112136) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 3691192343) (lf 3539321) (lf 134148204101720) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 102258474024984) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 9150666024534118629430) (lf 1794139) (lf 1794139)) (node (lf 8389615731) (lf 9002857859474782650376) (lf 8389615731) (lf 8389615731))) (node (node (lf 121508719730829) (lf 95668450738216) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557187765) (lf 1135043453861691416) (lf 106115557187765) (lf 106115557187765)) (node (lf 1990819) (lf 9298276015816687157320) (lf 1990819) (lf 1990819)) (node (lf 2023663) (lf 990868890010189836) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 155659) (lf 3187075) (lf 8560054943508725055508) (lf 155659)) (node (lf 1269911) (lf 918829992434565166) (lf 1269911) (lf 1269911)) (node (lf 1564855) (lf 8855247889082935050268) (lf 1564855) (lf 1564855)) (node (lf 16577798375) (lf 8855419053356566134862) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 3359023) (lf 9002857875967457067046) (lf 1138699)) (node (lf 12550758539) (lf 79167521751056) (lf 12550758539) (lf 12550758539)) (node (lf 50033081294923) (lf 900822184887795752) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194343) (lf 909820589593149482) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035172900632860393480) (lf 3490139) (lf 1044936275599753272) (lf 10035172900632860393480)) (node (lf 64324987412501) (lf 9150449830861283524624) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728595) (lf 7379535397975390371892) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 8117233999950018412552) (lf 8121147495) (lf 8121147495))) (node (node (lf 84628054252196339615170568) (lf 89619861536784) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279021593) (lf 864791188308672536) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718491165) (lf 7600959383852160712768) (lf 68725718491165) (lf 68725718491165)) (node (lf 70926889558125) (lf 1044909887589253128) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 73733) (lf 3260681) (lf 9002839851673342902292) (lf 73733)) (node (lf 1581217) (lf 900819991971561526) (lf 1581217) (lf 1581217)) (node (lf 1679561) (lf 7896071240443822080028) (lf 1679561) (lf 1679561)) (node (lf 108807751488355205487820840) (lf 860268901815189512) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1155085) (lf 3506491) (lf 7453313361573549899818) (lf 1155085)) (node (lf 11142328850567594819598) (lf 6862891436130552741904) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 981897982156300426) (lf 963880277192015912) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16175194345) (lf 103361341546556) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013707411) (lf 3211625) (lf 8560199080687033729084) (lf 12013707411)) (node (lf 134702322573461) (lf 8043708236831480463376) (lf 134702322573461) (lf 134702322573461)) (node (lf 2007251) (lf 8855337974269622157364) (lf 2007251) (lf 2007251)) (node (lf 2039929) (lf 7305676339897124077576) (lf 2039929) (lf 2039929))) (node (node (lf 14698111115) (lf 1134996725959720976) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 981890277923356696) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832738461) (lf 8043744292016778559552) (lf 14832738461) (lf 14832738461)) (node (lf 141304224719069) (lf 8117315066942334484492) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 79187223900077411688054791) (lf 3293461) (lf 1098959680724205588) (lf 79187223900077411688054791)) (node (lf 56628003266567) (lf 981890282822516800) (lf 56628003266567) (lf 56628003266567)) (node (lf 98530627489893313900199942) (lf 9150503880653881835548) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117024664621465800) (lf 945832893937762316) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 10537279629) (lf 3162443) (lf 9002857882564526833714) (lf 10537279629)) (node (lf 131954281660560) (lf 927820693310341136) (lf 131954281660560) (lf 131954281660560)) (node (lf 13758980237) (lf 1080981565829988392) (lf 13758980237) (lf 13758980237)) (node (lf 16846315731) (lf 115455969452114) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182836931262867980292) (lf 3539313) (lf 8560235117180634153034) (lf 10182836931262867980292)) (node (lf 93696104730989123407757334) (lf 864776894657298456) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135254360342726) (lf 9298239976024551850036) (lf 135254360342726) (lf 135254360342726)) (node (lf 136905775456441) (lf 828737104132898824) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85837127663780156267462668) (lf 89620666974236) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738222026805) (lf 1135019264605519896) (lf 35738222026805) (lf 35738222026805)) (node (lf 942183) (lf 8043708267617806041160) (lf 942183) (lf 942183)) (node (lf 1007711) (lf 828739303156154380) (lf 1007711) (lf 1007711)))) (node (node (node (lf 40133852274697) (lf 3522847) (lf 801732000385220646) (lf 40133852274697)) (node (lf 31338833174537) (lf 1080976068271767619) (lf 31338833174537) (lf 31338833174537)) (node (lf 5973286983) (lf 1135002771930857512) (lf 5973286983) (lf 5973286983)) (node (lf 68727060930637) (lf 1098959680724262932) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731956875) (lf 3277139) (lf 9002857885863061717048) (lf 9731956875)) (node (lf 133603213631667) (lf 8043591143241168617488) (lf 133603213631667) (lf 133603213631667)) (node (lf 5302231113) (lf 9150449847353957941294) (lf 5302231113) (lf 5302231113)) (node (lf 139104933028083) (lf 6936606350433440595976) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282159251) (lf 3391869) (lf 12282159251) (lf 12282159251)) (node (lf 31339772813337) (lf 113254932480024) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825608357357961290) (lf 8855301948771138011194) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8255332411) (lf 891787500258377736) (lf 8255332411) (lf 8255332411))) (node (node (lf 8117414157133615939724) (lf 105564055535656) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685107357) (lf 900805692213231644) (lf 12685107357) (lf 12685107357)) (node (lf 7852597349) (lf 9150512914241415659596) (lf 7852597349) (lf 7852597349)) (node (lf 2105473) (lf 8560280119092047478796) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1204357) (lf 3260675) (lf 7305712375291212873748) (lf 1204357)) (node (lf 1564815) (lf 1080959579020197934) (lf 1564815) (lf 1564815)) (node (lf 11806492703664705601592) (lf 7527091322972686172188) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911015) (lf 9298239990318203011150) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033271307) (lf 3522863) (lf 9002956955159259398182) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 837748699420622864) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99740291179273090748661770) (lf 1116994970222805032) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943791) (lf 1098983324385181746) (lf 16040943791) (lf 16040943791))) (node (node (lf 10805715085) (lf 3244381) (lf 990893080339775544) (lf 10805715085)) (node (lf 3825639445) (lf 7896107262643771342864) (lf 3825639445) (lf 3825639445)) (node (lf 12470404365078690807826) (lf 7379562419573154644020) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986798647) (lf 6272640657369000624136) (lf 7986798647) (lf 7986798647))) (node (node (lf 1946378259) (lf 810737552788455440) (lf 1946378259) (lf 1946378259)) (node (lf 136902151184565) (lf 1116992771199516696) (lf 136902151184565) (lf 136902151184565)) (node (lf 1567320846287601692) (lf 9298059838636526469184) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 68727329366077) (lf 6272559594774731063308) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 9463472261) (lf 3195149) (lf 846758099712180244) (lf 9463472261)) (node (lf 3557105669) (lf 1116992774085738550) (lf 3557105669) (lf 3557105669)) (node (lf 1876173) (lf 9298023790048298139676) (lf 1876173) (lf 1876173)) (node (lf 108807751488355205353373736) (lf 74773166751752) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 42333143965709) (lf 3408193) (lf 846770194340085802) (lf 42333143965709)) (node (lf 11745419407) (lf 7600761199080276983824) (lf 11745419407) (lf 11745419407)) (node (lf 1679437) (lf 1135017065582231592) (lf 1679437) (lf 1679437)) (node (lf 7852679251) (lf 990900776048754758) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161240211) (lf 3342697) (lf 103361341489212) (lf 14161240211)) (node (lf 134702859460757) (lf 8043744265628499492880) (lf 134702859460757) (lf 134702859460757)) (node (lf 16443482261) (lf 7896125296833490157620) (lf 16443482261) (lf 16443482261)) (node (lf 66528306077753) (lf 765686710691774472) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15944730714125) (lf 98966985670680) (lf 15944730714125) (lf 15944730714125)) (node (lf 138001394393267) (lf 918844280247222296) (lf 138001394393267) (lf 138001394393267)) (node (lf 778331) (lf 9150566950839874437184) (lf 778331) (lf 778331)) (node (lf 1153060609606975708) (lf 6567806579146423091212) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 13355786375) (lf 3424537) (lf 9003056024455457079316) (lf 13355786375)) (node (lf 10847144912193109417990) (lf 1135012667535679552) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127007486189767) (lf 8855364982673246896156) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742763) (lf 76973062479884) (lf 7315742763) (lf 7315742763))) (node (node (lf 112710479093893) (lf 3293515) (lf 97863783350322) (lf 112710479093893)) (node (lf 63225878454323) (lf 1116971880478474256) (lf 63225878454323) (lf 63225878454323)) (node (lf 1695823) (lf 1117012562409111592) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 7248535640) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626117) (lf 3309941) (lf 8560280153176907939914) (lf 99516339626117)) (node (lf 101717107859607) (lf 963856087935844376) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882121) (lf 7527136373262611120182) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956185273) (lf 9002839845076273135624) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121506572230805) (lf 864780749122306076) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570860085) (lf 1135020364117164056) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925349) (lf 8043744296414825070664) (lf 1925349) (lf 1925349)) (node (lf 115457138689183988937637950) (lf 9002839847275296391180) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 79791760533807327459983364) (lf 3260709) (lf 7453313359374526644262) (lf 79791760533807327459983364)) (node (lf 7046897705) (lf 1080977171206242382) (lf 7046897705) (lf 7046897705)) (node (lf 48933166964745) (lf 927840484519739432) (lf 48933166964745) (lf 48933166964745)) (node (lf 13429788193594314408012) (lf 860290894061338662) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 11745222795) (lf 3424599) (lf 891813888537444408) (lf 11745222795)) (node (lf 8929043885775664726162) (lf 7379517363785671557136) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5302198289) (lf 9298059828740921819182) (lf 5302198289) (lf 5302198289)) (node (lf 139104933028069) (lf 8117197971152999383048) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429905047) (lf 3506557) (lf 14429905047) (lf 14429905047)) (node (lf 31339772715033) (lf 136347495235608) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733439179) (lf 9298059835337991585850) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599019) (lf 8560199052099731406856) (lf 16980599019) (lf 16980599019))) (node (node (lf 270359) (lf 112155286855720) (lf 270359) (lf 270359)) (node (lf 16980123837) (lf 981870486713860124) (lf 16980123837) (lf 16980123837)) (node (lf 958565) (lf 9150548943038434689100) (lf 958565) (lf 958565)) (node (lf 8658034801) (lf 6272640663966070390804) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1335431) (lf 3326211) (lf 6936804515414115024916) (lf 1335431)) (node (lf 4362346525) (lf 864790095440904244) (lf 4362346525) (lf 4362346525)) (node (lf 12953559225) (lf 7600896313666168111132) (lf 12953559225) (lf 12953559225)) (node (lf 9076870068535266164902) (lf 9298140915524447191126) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403029131) (lf 3309875) (lf 8560280133385698639910) (lf 10403029131)) (node (lf 1548429) (lf 927820693310210064) (lf 1548429) (lf 1548429)) (node (lf 129206509478091) (lf 927847081589604392) (lf 129206509478091) (lf 129206509478091)) (node (lf 8855513644349823500462) (lf 101161445818424) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1812111379) (lf 3318163) (lf 1098979471933669432) (lf 1812111379)) (node (lf 7852236853) (lf 9298059812248247402512) (lf 7852236853) (lf 7852236853)) (node (lf 14698602707) (lf 8043645206227906461748) (lf 14698602707) (lf 14698602707)) (node (lf 16712130775) (lf 747672310840082440) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107389979) (lf 900809545336029200) (lf 6107389979) (lf 6107389979)) (node (lf 136352328261814) (lf 918836583665713176) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853149) (lf 8855355995265201438784) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658419772) (lf 666609716570521612) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1155205) (lf 3326221) (lf 9002857866071852417044) (lf 1155205)) (node (lf 160535408869380) (lf 927843788759089210) (lf 160535408869380) (lf 160535408869380)) (node (lf 1630279) (lf 8043681221830785957916) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 1098953083654234120) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9887797105876965343236) (lf 3522881) (lf 1098971775352111146) (lf 9887797105876965343236)) (node (lf 8781505959233624260750) (lf 9297861653864642740240) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59929625469003) (lf 1080976068271767592) (lf 59929625469003) (lf 59929625469003)) (node (lf 8255332435) (lf 111057050468426) (lf 8255332435) (lf 8255332435))) (node (node (lf 15944596496403) (lf 3260781) (lf 1044938474891575356) (lf 15944596496403)) (node (lf 1098981675319574676) (lf 8855419019271705673744) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 48934106587207) (lf 9298077846437966217268) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950943320) (lf 7453286321284087955464) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 33537050976269) (lf 105557613084696) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001260109979) (lf 1080973869248479256) (lf 138001260109979) (lf 138001260109979)) (node (lf 1802400) (lf 9298276011418640646208) (lf 1802400) (lf 1802400)) (node (lf 1139548161054572732) (lf 9002776796880513089548) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13355901063) (lf 3391773) (lf 6936741474914936373286) (lf 13355901063)) (node (lf 819750800901554310) (lf 1080973872671359048) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127008023109831) (lf 9150548916650155622428) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943819) (lf 909808494965243924) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140973575) (lf 3211601) (lf 9003056040948131495986) (lf 1140973575)) (node (lf 11289920815357093109778) (lf 7895990169053459496976) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 100949364644899552838074382) (lf 1135043453861691432) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727597867061) (lf 1098999263142862940) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 810733704834072708) (lf 3408249) (lf 1044950569519480914) (lf 810733704834072708)) (node (lf 7010591510958326464662) (lf 1134992876326060056) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549304248486510664) (lf 8855337975369133785142) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 1121531563521933496) (lf 846751502642413576) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121506840682645) (lf 927827290380328988) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723839311901) (lf 1080983764853276696) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990887) (lf 9150566955237920948296) (lf 1990887) (lf 1990887)) (node (lf 2105535) (lf 8560181039900245147660) (lf 2105535) (lf 2105535)))) (node (node (node (lf 110510650499207) (lf 3211559) (lf 828753598149492774) (lf 110510650499207)) (node (lf 32438747488267) (lf 1080981569252753494) (lf 32438747488267) (lf 32438747488267)) (node (lf 7047028745) (lf 1135006070465789992) (lf 7047028745) (lf 7047028745)) (node (lf 7584211047) (lf 990896932522786854) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892968591) (lf 3211609) (lf 8560199078488010473528) (lf 13892968591)) (node (lf 3825639475) (lf 7527109330774125920272) (lf 3825639475) (lf 3825639475)) (node (lf 7583932433) (lf 9150666020136072118318) (lf 7583932433) (lf 7583932433)) (node (lf 136905641205941) (lf 6124985639985762959368) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 31337759301641) (lf 3408255) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953542169) (lf 1116988373152940056) (lf 35737953542169) (lf 35737953542169)) (node (lf 990912328639266970) (lf 9298086856935755857978) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 16846315707) (lf 945830695786921992) (lf 16846315707) (lf 16846315707))) (node (node (lf 778267) (lf 131952334995496) (lf 778267) (lf 778267)) (node (lf 9298023808194401697948) (lf 6641611578635998052380) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1892455) (lf 9298140910026889052236) (lf 1892455) (lf 1892455)) (node (lf 17249050865) (lf 7453232284685629177876) (lf 17249050865) (lf 17249050865)))))))
set_option maxRecDepth 524288 in
private def p36551 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41ec0308027023a19d4262910d0aee3a7243ec4d704f208fc439881111be11fc264887ca3ab12dc266910d0f2a1aa411f91c98b92463e8f288749d3b146c882488591ea25f4429487d82161aa4283485584f208fa412c00d1e9e028c7e7802b011e17ac8888279047e21d440a88390a99208e3ca84cb0cf1153601584c9021602fa006c5fd2226176c2ec85d51d3a209400d8021011e00342e785d10d6e1ae488290c72222208c87d80ab014642c47e7803323aa21c4407887d110a0a1c42a83a320f60bec136834304aa0134879848508d215342a58364904720948888433104500360069110a2ef1e5c33c400d904a17ac006842b0caa208c24290f309761aa430286751447174c477c93912d2248a411c6550976208a006c5fd104a444c2f590fb01463f3c019800d20f62154442880f10e247548f6830d218d215641290fb015642c432b808f0036176c2ea82850546098a006c82501463f3c01980ab2162195c2fe808f0042006c88985eb0bb617642ea860704da08fc438880f10fa221449182870ba60e8c0068429085a095487991050686121423382fb0942431c186853109920cf451148258bfa444c2f585db0bae463c8bb803b2222009c8e49027006a47a4412907b0c0e478c4388877101e2064491895523de4434477842b0caa174a412c5fd2226463c2ed91770076009c8f491c9204e00d488885eb0bae1754412885504c642c41518657048621c443b880f103222144aa828523de026c88688efa1f6133447751e98d6e1ae48828139218d20968e49027006a17f4889918f22ee17ac12088771032255443a8815127a444441284b723de47a488651ef8f2a1baa412d1c9204e00d42fe9113231e45dc2f5824110e2203c491888510ee20642ed803b004e44442ea88252162195c8f790fb0856026c2e982850c0a0a8c8798267090a11a429191caa3df17ac2eb88ef91de12ca412d18f0bb6175441251eb89a6036a8e4c5fd2226463c8bb85db0076009c09790c70d7217ac88891c923d608f28e4d18f0bb6175474e826d20f6098c15b91c8a3db00cc12151eb90ee20644aa86eb0f2a14d488651e9899a43ec35491e78caa19d28bbc5db06460c3481390c7007245da8efc31f0485476632b8674a31f477c0198fcf2222463c14f90e6a31f476485891df00ae43cc302805520f6010c00e8657000617f488985eb0bb61764136831f047a21c4407887d110a226412a8287231e0d0c1d182fb218d476602a907b0bfa444c2f5826d063e44448ec823ca3bf477c02a91e320f547964ad893ca3c717ac8f0c26d047d477e00e804300ae43cc8888871101e248c442887d00aa41ec3028429002617f488985eb0bb617642eb8e9d04da09541a191df2162195c2e986b9218e0bec17b83a3050e025404d8fcf21f6045426780db096645e41fc87850791477e88891d98bae176c02b90f30c0a015483d8871101e21f4021826d04a60a8c14b8255068621dc40c89550bfa444c2f591d923ba0a6487351dd863e476e3cb86eaa3b3007488985db0bb21adc35c9105218e0ecc17b8531068147262ed8039004e46ac08c808290ab176c2ea826d10a923be477895523921bac3ca910ca3af20644aa86eaa3ab17ec88785eb0bb617642ea8e9d239a08fc121902704f209b417e831f008204bc7a7907b05f20bdc873805506b6098c1da802701ee08640ee815ea3a71cac0bb836290ab41ec412c2b104c5208e88885fb221e17ac2ea808f08561aa4411867511ae125a411c01b09ae136423390f2808b053c0a68011043605940e6885d10be2094411886710aa08140228190a3a31b443c282f8a39f048c0a751cd8bee0c8c12151cb8e5605dc2a951c98ace15dc882842d0d6e048c28d51c78a6614ac88991050646048c8e2c2432387053c8e0c877119f251442644c18bea00cc21584c30982444c191824310e221d44078815119e20e449e8497237f02fc27c8674898310ac2978533220a44342b481c10982126406191bd919e25a441a51bb8e961d443f651b9807e10f28dbc1c1099603128dac1690e2206444b2c7470cf721644908964811b101c0b38713069e1d1c450897d12b9022e0468013011519de309835700ba09922e4c67b0b9219da8a2d1ab02bd137626d84dd228946ce32a84bf0cf146c633380ab096146be2e68630a35b00148d351ab825a04ac10c51a9913225a44a851a1a34221f28b7c69d09d11f060e981db01920864095916e8f7f1efc3ec87c0a2df08c406d802703a6076c8b751a78d720b72465c91f119546964b488ce9187203c46151a38002181c129518f800a0c248c751a192d224b28cfc9691109467646288d0a337107c1d0518b8cae462a8ccc003232f195c1425195903223ba8c9c60508a14646408892ea31f0e9435c82de913b206444e48c5902223128c6c8d312b623b28c5c9390cf1462624b881d903a222a8c3c67911af233c4b4893890ff25ac43f481d903a235a8c2c96910f9221e4ad8886908f2534423518382e205d4013518182e605bc013517f80c2099220dc403083545f6193812f05ed45ee104820f03dd45e60d181a7096545d611885df05de099a8b9d17522e60c6417f90cea2eb0c448ba5173a2ea45ca8bbc12f004d45d618f8305219545ce861830d21dd45c687586a921d945be02e8218a2db00bc01a80331dcd) (ReplayFast.packedGroup 6 0x10b428a451d885a147228bc42d0a2d15ce2db85728adf16dc2b748679182219a45fc8c1117d225e460889690b7230442d420592420812431c92110c5236e49088da9167248448748499242212242cc92110b10046459801090f722cc43d483f916620fa419c8b31065206e48f881a9237247c48d4905923e2412472c91f11c920f648f883c91e3247c478404f929a013a4a5c94d1295224e4a6889291ef258c47b495592e225ba485c971121522ae4b888aa924b25f4492481f92fa207a484c97d121123d64be88f4915325f445448a192fa22824a2c94512a924664a289189207251448148b1928a22c248bc95b122d23864ad88e091a7256c469483992b620e247fc96b11fd237e4b588de90df25a4437480d92d22032474c96911d11f5e4c187d692f7261c3eb492b92fe1f5a494c9850fad249e4c087d6924b25ec3eb45d3924e174a491c9250ba521be49185d290db24ac2e9486b9252174a102c86d040921a6435820490cf21bc102482790d2081240fc8670409013e413804e8023207c008481b9036004240bc8170021204e4098010901b203400852818be6477a1d8c40507610eb620283ac875f10141d745758b6e15d22b8c5b70ae1151e2dc85468a9316e42a444df8b76137a24ac42b092912662158498892710ac249451b885a146a934c40d24d1495e1199256a49b103492651fd8c3a47f2914c65d245147fe36991fea4ff17d48f6527d845629ba8e8c23523a13a6e2028e9a905710a441542bf88220afa8bec23522f90d86207836086cb103c1b24367881e0d9a1e5c40d07950f1620683c4878710341e1426584620992130c23104c1099e118826685e708d417942f7846a0bda12fc23104bd0d7e207835e86c7103c1b142fb846a0bea17ac23505e90be611a82f8852f08cc14b44278816109a0f9c23503e5474e20791d28cef08c433b527b8bf21c2a42bc96310ad098e30e8262a4f317e432492778bbe1c2a441c963110523e649088f89147258c4515275a3520b72939c2890785255e4278956a4e3018430e846a81f703ec07b80268b8316a42e0524ba4ca1aca641d27124962dac1b98c82a4970e249255271974e35541bb8c9aa4df087c1e88199039549b60d780ef043149ae0e5886591822192934c77b0789499e309864ca4cb1a3c34685e892c3258c4b05261a4c249945b4837516c949961c6837b190149861c7837907162e3a787d2611e1e070c0e28ee69e1f3c3c0df8ef6a4c7184c32452619e0e3bbc0e08f60a4ab1f6c3f087b69913322492a525f834603240f4525d8ffe1ee292dc72708b6155292cc7270aa9495e33385e8878f10341e34d598cae02542e9828512562236459888c991335641c483731911356665383771ab149565cb8b7706e22eca928d24f24a1494e00e8082a4a30154132524f8c36185c3f6524d8ef60f1a925cb9106e22e9a924c9351063247c41852478462184c130524581c20aba1e4c40d0791490e206877b079149060d281eea47f1fc436f87a0a47b48c491c523b8d361a5c2f445638a7e158a91cc095050d48de40485c4a46b48d40c481851f3148d67e781831f3d48ce32b809524260a1c918d19f106948be7959009030a42c2916c7e10fb21d82915c7f30f414626215865d231248a604d8286a44f048c01a8323239a48968e0814c909f247c42752238d621abc3f6485191662142910c5dd0bbe1e1a8bfc61d22fd487e3f287e30fc2096c1b38215057d487607a84e8a437102c405822f084d4866341840901c20ab290bc7f508311f0606c80cf01921f0402c8026a42b17cc01791dea42702542a651778be645da908c5f50cae02548f68285241f467c438520d8d7204840a682dd1132212a905c7750ffa1fb2904c80b2405481e3a787570fd9481604d8284913325a444c5203845e1712900c0f5023547fe09c8528869b101c1a642638462018415c8262a3fb0d448bf51fb814612ba8fcc1a7034612ba8fbc8b5111f25f44474217841a085c08d485f92e2217a74ec7131d391dd63bb87750bd147d61188262a3e7028c258517f846245fa8f8c663096212b4011877d0bd147a62fc87550c91478e0cd8572a3ab1a0c12382aea2df03fc8b751c7814612ca292c77d0a4a160274fc6630bd13a7620382470d060abc100834e9d371dcc0cf83ac94e710343c1868d0fd929be2d585c0927b10343c287ec925f010421e41f38da604e417b41f183e2081c0f948ef8ba623bc33c487d87120ddc6ab484d8be20902415c60b009a114a412c0a70bc2177414b88198352009a40ac26b102308fc407c079098321cc022c96b1055003600685fb221d00360068f4f005e204487d91110bd609e411f8875102a24f432a80450d5219ca022c00d1e9e09e401785eb222208fc43b8819109a21c440788e9101a204487d85fd22261e5c8738045053e3f3a022c0970caa10ac74d8e9f0f2a1e5c886852b0a6a441481386b70246471c2608323008a066c28d47638ef61fb23afc7630fb61d7a408c825001a3d3c2fe91130bd6175c408842d220a444413c91d5096615dc2be910d0f2a13143548a7314de20863ff87b6902320940068f4f0bfa444c2f585d7222209e48ea84b110fa3f3c01f823f10f6208447986a9001a3d3c23f85d7104a12cc2b385eb0bb621cc43a8811102a24bc49e86310b9a173c302860721e6)) (q (ReplayFast.packedGroup 6 0x1f7c1068213079a0e941e983d11ce2342c602829b0f7a14d40f453ab8bea3a129cdc40f08160e649cd53a9919e21dc12153a78d721ba29d2c5f70d724e8e3748959274321ec121539ba736102c73a939fa73e0dc41bb8b82a73f2d8c1b98c72a73b1f7c3f48758a7374e54739840f08164e6617f9397873239d29cac40d081e0bd499d86c91cb60c8c7445393881e10449c8c05504bd4dae2ad936aa71f10143b68924a71b4e3468b83d31a1d4e361eb83dd1ad50ec63b9819f07614bee36892faa7171db43d15389806a08ea9c3c0b7043a07329c2c5fd23714e0e4049288a7031f6c2aa537f8b8a4df610584e8a6f701ec2608240a6f306c43c28580a6ef20143ae537581de03c401353738b564a0e4029282a51b4a3420e537183321db41d645ad8b5a4dc2984c22f26114dc640083f10f794dbe3948366a6db20142e2416d8e3205b41a7536b82d21c442a353698b1e4b2a9b3c66f01a62d4a965c3d925954d968c0802705ca0d8a9b1c37b02ce1c4c1a75361a6c2446c39c916aa6c31cd439e911ea6bf070c0e28f9ea6bb189466f41378e221d0a099c137026608629adc51f0a9d4d660ad81e89ac7059c0b48d62a6af088c1ee87f506fe10629aac7f50ed61624972530d881a069410c4b1d963a4c346f184f91ba54c3627b85011c292c765a18b3309ea2c728bac06f262106868ba930c81af16d406b81a1004d4d4e34e80ff09d54cde0b69336a6a322ac45b534f8ee64b1a327c64f0baa19429a6c28907910d360b68719040a229c1a6534b8a3e154a9a4c04704a94d1e0378190a68b051c10d81caa6871dac3d1532da65a072a9a0c16f06bd06860d0815303d54cfe0b48204a67b0b4c74d533b825e0bca99cc1770aa933ee07180e119f54cde38c834ca66b00740af5333a64e0642998c7d90fba160c10884e89b071db43b58d82a65f21940e6532d90c622ba965c1990eda4b2c0e6532790ae209a990d19112454ba628f91ca9aa3220c13d41979036222a0a1c143032d353635a886e9a9708ac9744af39a964ad45794d4b8b562bca69ec78305220f22691c039240a009a5c5d20501052bce57992af0b522e2a608c857117210725c5cb8b1a9a0b345794b8b8b4e34f460893211a46087c6a887f507be161c33792e50ed6352a579caf3171634c640085bc971716a4579caf32642348c6088d5107be34c469e84ff17163532698caf3264e34c46a6932b901216f2994c49d0b7e16f410387d90b0534c62808d30a64f30449908d23043e4aec45e886307be161c2d38d3d016e07340cd8d4b8b32352a2a1c8b303361dac10285430ae14c9622c84e6a6430b24579932105963532991d24722fe122a990c4ff1a7a4c7e117880b25314a16400928494df08ac4048a6ea63b22cc2b9531b845616bc974531988364c5e0e6931590c622f2989c801239916c640085b0902f1dcc490416382ca058c16e889d102d4bae0cc92ea834706840d18026a5d70f64975531182ce0642987c1a703dd4c361ad82f6a61708641ad82bea613202c2e153078342054c0f653058fb61f843de53038cf24c0641f8942a5ff20043bd87bca5fb1c8c3f652fb8d9a1fb297cc68b05594bde8c88872a5eb015c04252f38f060f22978c5a90f79170640085c0a5df06641e881cca5770f7c95d52ed8fce0afa975c76d075d4ba640485c2a5cf1fd4972c41b25c71e8c970c955116d035e06b815903d54b7e8c8893aa5bb20042d69288a5b70b441d652d98ee6123c2b952d788324b5642c8190a5a746041b24197832e072a968c0cd018e009a967c03d01b54a9633787f30b1e066c3b5848f0f464a942b952cd92122172965c7a310cb21944bc52c9833e1dcc1d752c7833e15ca962c4570bd14b0e02a91f4a5831a4c35952bf8c2647d295ec16903214aee3fa841aa39b16b42de45b1845616c42e14c7d90124a525c5cd231aa21fd4608821f083622f443188490b1e31f45c582cd15e602dc03691cd021d480e4049202a573187423452b78b5e4ad611585bea567084408d52b18b4e4abe11685bea55b066c2c692ab8ed615ca954c5870b7d4a9e11585ab0b7d4a9645989769a6310bc69852a38bea49fc950d18f0cf14a7e24e916ea53b16bc941529b845a4a662d385c2a52f06c43c28582a52b169c2de5293843e4a463fd841aa51f08b42e2528d909222f24a7c8bf129d4a2e2c385bca51308b42e1528787121052942c22d0b814a0e11585c290b3216445e52738592022a930c68b055d49463b58570a48b053c00780c2a42f2234436520580a2014c10c51ef82a6009a8f1c81b10d5477e1028928a3bb1a4427551cd83fa07328dbc01b010546d634886b2a32711542aa51898ed6248274ec1390da60be2644c9550f4d261e3d085f30f451f0601e87c0930b08c4928498386f23a7240ac02f102926062ad91b492ff00c48db408d86f602324bec5f323dd25c62fb91dc904717cc411496f881a49ca4b5c09b231125a6204924492c74984644495b8806485a4a6c65d240924862db91e2923f10a48c9490f806a4732460c5f723bd1076201841c855b1024156449b8856126a226c4290899114e2148452869f101c1a742af88120aba154c4090551125e21584968697101c1a542ab88120aaa20cc4030831105e2018416882b100c20a4519885a1462227c429089d114621484508a2b) (q (ReplayFast.packedGroup 6 0x4b7c33a519d907a3a1210bd19d092d03960728e7327261fac3ef84110816085c35982cea783222c41e93b2a77f1e6c30153bb8bc60a5a914c3190481485e32e921724514ede09782faa75705a409b939f8cf60632638d39f18e14dee024807aa64300d40c1827526f546fe97b862e9d131034207841104be007417d85df04c1099e17a82f30bbe00741334e85812a02fa740c40d082239fe33380ab052d39f6017830d109939ee25d867493b303944ec8411081e17541304e79a64218ca73bd2f70c6139d632b886e9ce7229c0724e71802610f2672c65d092d27660728ce5087a4e4c4ec43e38bde0c3c1f14e5b88a6173c28c4e47a32a23224ecc9d9081e1044923848a9c5316ec07682049aa701ec678c04510e608fa672c40f0822004c12f43e38d720f8a60ac87110f2203442780b3029d295e478887893b3103c208861d00c2099a453c40f0822491a3c9c6450eb103963ef820d01ca170a301c5f50486463c8d946018036036a072c0e50a6a396a296c87110f221d48d2883d23ca46fc24b440190f220f406143a98c0a11321d3c577238d0d1602b84688503026c32e849881cb4edc1d38871113221dc4a2828105fa00d443c884f029e05349d580e5068a3a22072c0e5043e0a0417e83a90dd61ba41ef87f5071a39dc20c8e7511720c944518e7326c60b721a2c035276e0a0417e83451cfe0e9c43c884f029a053c438889901ca39f40c38e7506660ca473b8e7307a20b7c360852d1cf50e9e01a828105fa4eac12143458b0e229a072c28105fa295c74085f1068a00d49db824310f2213c0728e77074e3a241998e751aa605321f1c7350dd10e9e1d48a571d0217c414082fd068a00d41218877128a33c437440e581ca39cc2058345027a083410983cd07c607a42068e47037e30641d283a7081e305416d8a571d0217c414082fd006a090c43b88b107ca27642088c0110e238a42008e851cf21e4c43786010c064eea1f1c0e51ce60f8c1d28e7087c70d1414080e51ce64efc7448a571d0217c417e8035048621dc458887111324edc16f83e30d82070c73d852d1cfd03960728ce49ce30a6c73840e594ae3a042f8828105fa0d1401a824310f2213c9db814f277e3a2452b8e810be20a0417e8345006a090c43c83d901c9339620693bf1d12295c7408281065239d413b8ce4a77f295c74085f105020bf41a28035048621dc4a283a912e23a129d6c877128a1b92678c7351cf933962058c8c94af4eac67248a78fbe08342e140e5909e0a0417e8035276e053c0a6821b1c521034200840f0822102c38087071b7e295c6b98d5b19e24d8c0cc8167114e081407480e5103533966728e8905020bf41a28035048621e442793b7029a053c9df8e7703864eb29dfc281066639d46a9c1871cf933961d4828105fa0d1401a824310ee251443c884f19ca354a1d4c6b9075239ca6a9c345276e00d414082fd081e102c374814d1aa6355c2178e7d0aba35529dbc123024239ec9df8e729aa70a0417e86e9006a05349db837b1ce9339614082fd068a00d41218877128a33946a98e730d724ede14082fd081e102c374872f073d354e14082fd068a00d41218877128a21e4427887111d21884206840f08160c941d493bf1cee39ec8e7922702461bac37485190f220f642ad808d1aa533969db8ce51c8d4efe206840f277b04e436982faa76f132474253b18912475e01d843c99cb0a0436b8345027a1f9614f83408753103420786b50d6e0bec09c8e7a868b396c1a283a9053e391a1d4ce5b068a0a047428e79066e3a242fb832b1ce60f3417e927f277e1f9443a879523ca19d41d482991ce10ea693f8879107a21c48cf8033242248e404a93b307521a0c05f821d12d2072c4318894868b0d14739840d081e04bc17d86b505020cbc74485f7064e39dc17e8e850f2e33948eb887699cb3a242fb828105fa4edc11e47e59cf20a0417e927f277e4a821a2ce7705020bf4714840d0802103c208840b1d0a17d43f28e47006649fc9df887110ea467c8f28e790cf24ec433a91770f1a1e4c73886a11d120b3c19a81031cea4f046a98ce5068a4ef273cc6571cf239c23f2ce7705021034207840b053639c41d28d53191a1f9419a8e7506ee2e6a3f2ce851cee1f9420687df08163a243dc87971ae54f168f28672847708ec9e1d39b017d4f0614082fd0bea49fc73c887910ea20f48f293bf018a0f6433c53bf899614d473f53bd8d064eee1558897912e25ea9dcc14d12ae1ba29dbce771cea3a243f287df081e1fa42058e850f721e5c6ad83790eba36fa9dac6c905e934561e88d14a76702540614e79881a10443298655052e02ac73c53b1874a4ebe32b9238a73720e443a539989d211aa603cc09180e0f4c60953978e6a2bca9cac4790c0a01242294d0b806a05348e082409a0f18442344d038d8204a428c4ce1830e0532602cd07170a0dcc68b4281881a103c205939b050239cc17a81f326764e543648e7b1cb634146388e89244e0e249cb4281a7361f7c20787e908160a04744830d1a0a31c46028e7507161d745794c05881e102c1cc4281881e102c9cc840f27361044670840d1a064eac6028e77053e0a647238e851ce200cc93f828104fe21e443a883d23ca342c26593ad8a6639fa685c40d081619e40618789036a0ffa602c40f081634142068d030fca) (ReplayFast.packedGroup 6 0x10ec01d80410052005c00a8013085a003c0948123024e3c0c221883510e224e4121823f05fa0c7c18c8f071e0a126425884b323a23c4c38a85df0bfe502c17c88870766174c32b8f008e2b38bc3668f1104da502477f46cd8c9619343489206893317dc12183191e0a0c7c17e823f1e16126478946bb8c26502224ccf071c5e1954261940d104619d4061821d0d42072c35d885f1e22107c45b862925263632221c015008200ec126812302523c0c00784450bee1adc21c8435002e004c216850f233e46944748715063e0c647838f051e26502c2ef86cd10d612cc78586550986500c24c886f09ae144c2338f090a9e110c6e1486b8d6e10d401d80410026159c28a853d08d23c2429f8f0c8e2b010401d81230bee1adc014824310ee251437587150f2e3c4a38ac6b70bee00a4020803b0246090c43b89450dd21c542258f048e2b005c020803b024604a4781919f1e0e1c54a058f128e2b00ec02086b70bee00a41218877128a1ba421a843b0bbe1cbc38a8f0c88971ce4786444792e2502c783424d888a1adc21a843b0076010401480170ca617742f1824d0252048c78185f7088e21c443b919f128a3c3422586e90e5e1c5639a864d1e21112e17e831f05f23c1c1d183b324723c02223c5f71c5e178c2ee824305fa0c7c18c82f905ee3c1c78283b706a23bfc11f824f84da3c44326864b0d5e481a126c445049e178c32986b7086a00ec0208029002e004c21684471e1617dc04b844b10e2090c17e86bf063e0c6417c82f71e0e3c141d183b306a23c0477f9239047e485c445824d1035112e2ee8653085a23a4437880d0a3214f42259420888f11149f085f70646093c2ee86530d6e10e421a8029002610b4479895910da1464374853d08d21c542258449088e243c60a8dc10d2a139238ac4350026177429e846900763dac2ad92268ad70ac48fa452d898617cc296890e849f1c5416880170052010401d843b086a15ac33386530d6e10b42fb824f0486048c093887110ee38c47168f131e02467c437894512e2484491c86eb0dd21a243b687f10e1e24ac45583ac8e2b00ec020824f0252048c781424f8bee004c00b8029008200ec21d84350ad61adc333824310ee251437486eb0fe2194c216887110de23a42ee851b0a3216dc29e876b08d221ac1278f2f0a7e3cc2127c715012a484440684090d1205ac074824f0896013c3eb486b9e6e3dbc04a844b101915ae2b586bf861a0c8c781456b85fa178c35b842d05f20bdc1d1840d0cce198c32f85dd0ca60c8c2fb83191e263c0478293af06a2221c77f85d30c0e1afc7884445887210d421d803b008200a400b801500263c547208123088a3dec7c985f5238a3d9c2b5887124fe501417e830b062e3e447a28f570d7621ac2ee865f0cc61afa435ce41096212cc34891d1240e19342ef860f05f21ac449e456b807600a40208f1502463e4c2fa91c51ece11147bd8439002e00548cf88e90ad60bf41858f4510d612cc2b3851b0d6a509a435c5e30cce0be479c881787464eba2b5c8e9233e00ec01480411e2a048c7c985f5238a11147bd8e3f1c8610e400a842d284648940dd81b703823e347c3817d0b3212cc3338f39012a4ebc908880d01d2081443388af122215ac40b851a888b00ec2228f928d7f481c326456b8d7e1b041d644458076010478a8435087600a400b80130bea3e1c2b1844524fd158e261852c888b025c26185f5024647142b580c3028e0c5c7ab830b1e8a0bf47b386551c8210b4a028f910d761a8433a89391282469440689052806135c435864d08ce1cbc7b884450ac521ae30986111e4e01347b846bb8c9619442ef860d05f20edc903456b898619542fa80971c7e390c2168835107e20f48d2894310f2500c24c86750cf250142b4856b0d421fcc340922b1f22192c4b685ff124a1aec435452d812e1954296542785f20e8c1d99426a85318442335427a75e3ce2a12c8cf1075508e8e1927ea84311a4784489f91e2227aa0fc8030eb250763f386b2880317dc18f84010485506e39a855ea80b17c4121823f06160c5c1368f451eae3c9c1a894050bbe09928e2c31d037e4712a0cc6e30cde18b2a0bc667096550562f693d128274bdc11f541189921aa433a540f8992042c062540d812e130c05f4e7b8caa1aa473d5403812e1954a01540b864a0be41d183b3275e3c02a04c35104c94d263039348a80f181423c8632a7ab11fc9ea540585fa0c5c17b83511ead500e2618496a8030d4417b5225a44a49fa9ffc185244d4ff63f087db0e0b1c143dc53fb803612c28c3c0970caa130c8c38496a7f30a3c0d683c285bf00d41d28121050e22248cf889d10e20b7c2e58242a7ef1fe420c93e90e854fd616e93f3913221c29f8d2bb103e22d298cc21f26314fbe09486c10a354fb60c2807aa7d7003c16f53e9917e259a9f3c945127d0e9e26883a6a7cb1fe43a18967117e10729f1c7f90839212e406884a84a7461412953e190f6243a9efc3f906814f762ef85d90c994f6e00b802101b5476e35b91daa7b30b3432553d78e6e1ba29eac6a90c614f4e32b8822a31f21ec11e4e73847a27668c7867481cb276407287eb0fbe39cc359841108164f329e8c6050d5211c431853cf80f2492431853cd81a60b3a9e5c83d0a994f263028630a33b46744a053c78bda181423886a90c62)))) (q (q (ReplayFast.packedGroup 6 0x59c1bd867b018952fe2ae8169088252f6388854892bf25544af408d8c4a15740465249809249249e454bba35605e2a5cc7eb0fce0d9c1dd8218a96f1c4c1bd874680fb00bc03e5327a64e0632a5ac7f525ad52ce09a82189913322445b467b8cf6064288cc79b0f2e4462a58cf8f1eee130c77c54359f2650d478954af805e215423c8049101d52b60bb8364811b1fdc046425384a621c2042c01d01094f169e28874a95708242aa54a984121712a53cff9061a401aa45c1352915529610f94a387be256aa50c90b116d527e019949b1d09527601980c129374e6c11f532f83364cbc9a15499830a40f2382c14703151afe35f8f1506163d120e7c1cf03ea07420fbc035047d064e3f187dd0e09063e0c981f7031d518e8ba80610d3a518aa4bc38f1761525602e8264a5af088c96b549396ea336c2ad8ccea923148c013548f83620f2a8bac06123e92596389896522e946868d08630a91b10649f48746a9170ed417c5489802a006c044518780aa014c1b348cb8dbe461a440c881119620aaa43c55b2579521609782f6a493492403c54838e6e459a062c7130e8d030606280030181520626891f2915f22bc3a3547f92c225229f0d3e100f151f611381e8a8f704848d354098bb217541a89409003a0bea3e0c2310f8125de3fa89769ce717d473954238066508a912c03324490b7e18382dea757156c9d5434d8b720d329ebc5ef27ad5176112945ca8f300cca0a51cf8be6473a9eac5ed27a9112e2ab844aa3b70c848ed540f8056503aa08c5ed28214c8618b9320834301740d05175844245d24c2d39313094836187920ca84317c4a1053d1806608fa93ac30f24e906f620681bca5b317b49e84e7b8bda39ea714c4091c51067e0cf92d8a50f088494351d5881247529a4c27326914dc61ec93708b5b1dec2d654778b4e16fa95dc21f257551d6a3a9477148e0f444f2547787a60f7c4ea5475947629541ec89d6a8e702548cb5471894203e427353398e564ce2a37c60d0c1e1fb22b5c6130ad54ec62fd93b0a8db17ec8dc546b85121112a34c59f1a95519e02f8464a8cb083c10481eaa8c71854233546180b60862a2fc0ed0d16137aa2ec41523ee25a2a2dc39304c1405e80b830d0616410280bd01706464342a2cd45921be0c8c80d5459861a0c2c82b545781ca09b41348ea0a8ab4bec17c545381ea0862a28c2230319513e118861d0ee951364e385e8a897087c1128223151923b648b88eca8931a542f453298b364ca2a23c0a90af612caa22c7dd0fc61eda98ec7fd0eb125de2c4876b26864d544bb81f52639034611380d12401510e380875ea5df087c97740e781c6039c41a80be8cb300d41918658a88314fc681543f8d921c2a8e1c03523860902a1ec8f512b950e601b9438a8770ccc8cd543980aa50de08a8082a4eb048435c927507c550d6487920f129950ce1e8814e90ab00bc42a543186a20e6aa17c02f126e21ec42a542d8c561ba2670c12319c150ae1a882f7003a5022a13c03b19e1508613c8240a81700d40a64e7d84f239f2a02c0471aa54f868c28828a5cb0d4417a52b9925a18b2959c4d91ba139d62f68e74a4570dfc90bc18d10b210628e8c66b0c59473e3ca86e2a38b1adc3744f8d8042057a40ac04710293cbe73b823e9e130c7c4ab4e41825e057a71fc4d9111938d626c8939234a500a718d3010a9921562f888549c5f17c411f4e2d807233c602a8088982b04bc17c49578be247b2493c56927dd23c6364812f065e0be2457c961124d2236026860b08a1196635b8659239d21b6409886b91a6500a41dc38f13011eee32a84bf0ad2124a3c8c83b119e052a3b1c0ab0cce12d2075c6c905f1039e07380eb10191c56970879e8cb71c1c3dd465992ae1baa328c0ed25f1174e41c882c8ae71fec20b456da5c21e8203eccf100f914b61a8839889330b241d0449186460902225c71102d21fe41c6841d1172215c47b89610322111e2a484790e8d11163c281b10791110e1ef83d9173510063fa876b25c90ece03092b8849b200c3b041bd8ffe1d8a0ddc2072565049e4029288809709342228127037a012c19185f70d6e10e401d8029002a49fc438887910ee23a44a2851b0dd2159c12784b30a5a3dd2025c029024e11142fb81bd238a0c8c35b803b085a243c913887110f221dc474884f128a146c28c91cf0dd61ba42db8169037606dc0e087f10ed6093c38887a312e625dc47b88b30a9215cc04b881b009638d4102424f909e23c40a6855b0a3106f609384450bee1adc21a803b008200a400981bd0d7e090c438887711d2251428c86e90a7a3c3429f87351e12341c78841bd888a17dc35b803b008200a40de8f050632090c43b894508961ba20dec015008200ec1268127088a17dc35b8439086a10ec0148019002e004c0de823f10e221dc8cf88e9128a146429e8f0d0a7e3c2423485df076506f671781bd0bd21b44a04824f1dfd06f67168e310bee1adc21685df0bfe110c2598f0b012e111c17e832504863c1c438887910ee23a4406886f107a251428d85190cb2196c37586e9092215b40b587910e22100405f8929037a037c10244478bfe177c71782f905ee0e8c1aa8351242e3bfc780826d077a3c4430692070fda1ac432844438d6e159c28d88f311d222344a883b3888e3c4a093c4450bee093435b8439086a) (ReplayFast.packedGroup 6 0xe76397839cabcf1c1c3df55e587f61efaaf1c63f0c721dd2243c611090e192a5f5c3d317d555165f68ca907b23232632c3d318c919662fb8658a3b717cc8ed41a182620682a7ac2212a89536639194f4a95b1c8ca6c5421805e5082985c805251d45d639594ac8a8718748ba40e78b6e150a048c09101cd093e091824e88231044985416382ce058aa31d5e30a19185e30b9462abbb132425d8fcaab335664af295dd1b4157961c5838f1751578e46f893aabc314d41a055df806609b411d55dd87122f32aedc017003a0222306c60d0bf6192aaecc27b2baf220c45c55d58cbe12b2ae9c019003e0222ae8c60d0d3d573e3ee928e811b091c04655cd8322216642c8414ab970154ac855c5841e1602ab7d56f2b8926063138980ab931adc81a55c787f6497232dc3fb0cb5571661d8c4109e230e284fc22d24013c86790827904d6427aae1c61704c1570614490c2ab5356a4ab155bfa0e609ac7a355bd993632d41c68b6aab03560465255b58caa195c85755b3ab6a56ccaba4c8596da32741b98c84ab7756ec13a82691e4956ee7aa826b20fd56e60c284c0ab6f3e0c1368f1eab6b56749089586ab6709ac13c92111f61489609092249e63484479855b19f0a09ac84d4fe1899212ec7f055af9e6a484477c5231a42648c4a3955adab5a428c1358f8eab5b09e41368f24ab573d3c23f910eab53253caaf40f381e6046aad3c07303215696315862917c5112e111844a99cb026c6724f219e4209b47c455a384d63ec2ad0c27504d642029f0c04727c1567e02691e2ab3b3ba41368ef8ab3709641cf5595ab2a0e7aacccb6d19820e3464e5597868256561a8833e898300bc03b84c10485203e120880f0bee564e2f8916aab1b564cac6827704d23c8aac6d58d1ea5564e13a827904d641f2ac8c61723e9563e30b82b923e956361368f18ab1751ec831424184d60902ac4c6b90dd5561e79a826d1e2d561635b86eaab07560c7b1826d1e35560e13582792115203e135880eab0332541e88bf8aaff32ac65984f1195955f67a7826b20f555b61e8956caaf70e7c19294ccaa431a548e39520aaf313d465c55778c5618a4700557584f209ac8304241808e0902407c0470bea0906017880f048108ee04a823aaae717d412053038cae025498180beaae310140cf556faade13ec27a8c46aadf31342778c56aadb066498c556b9faa12f48805569a24644d489b94791fb1559e2fa949eaacb1c44a4655638ff61072a3fd47f0d5955864a586acaabf1fec356555d8ff61ab44a79290aab7082410a811aaab30a240d283ef0791534e3b6819929a5555e3b5819b0b1a15c2a69d4d30f455556111821f16b9554e17d833e9b17362c1e983df1849362e63383d11b155326a64834099130f74644895aaa572abc58847eb8fd6198414b952b014a08623a2c6df0e8a4d5a644c58f19111d169f487448cf722ac9b84255809a095209bc1690cf604daaa8c15b03e153a60ad94e8a42f156c90b4aaf955e2ac41ec8afcaa9f1664984554d8cde4e2aaa5c2090b8555261ea83d7186d551e01b80da90cb0f8443241d1828e0742a83d5071b452abe1e983df155d196e3f187dd0b52196aaa2c22304362ac2861c3ed07911bd680f830b2185064e3f186f5032649922cec59d0f6d550eaa19545161e0e1c54c554586fe0e04553554395e62b941c68a92a9930fb4a64473f924a1e2c39f5541a62a54a2a86c2e32a1a0f1aa55d4ab0b89064e1fd8192aa7f0fe419d553d8ff21fdc586553b8032008c06d553988b2018a300c0130c011b5617386d4aa6f0fe40a881e8aa6b4bdc11e54db8066536aa99c3d51ad554c61f682e327f154be14780acaa5b1fec20c552b814e546aa94c7f90831549e1e98c1caa4b0f4c60d55238d920bdaa90c0f509cd52363fc948caa3f03c4031551d805e2042848c049008e42427b5d51d08fe11c47b5551d9f0611cc8a3551b8cc20a5aa8cc61508c5545e078817300c50c1e18390ca9adf36f461983d91add5456877901f061e430a37ac3fb0dea4972613c3cf07b60f7461355138c0e424290bc169242d07461ed895b262a0742671cd4f07be303a5ffcbff07be338aa88c65f0961543e09a83b505e554361078362888f0e3422348658ed616340cd8864aa1723e445e55098e2205a49cfd39f0e8d541e2c68d9caa0b155c5b855038fba1f9c3c955018c1a192a4adc21f07b61062485c5df0bc61a7a223c1690e22157411187f907be256c96b88b911ee2584223419f8b76067c3b9890a90cb072c432923ea9ff0dfc57954fd8412154aa7dc1991c5153e61b1836102e647d2a7bc7e30fce0bbca77d4ef06cd53d62908552a9e71c049bb54f18a5e153aa77c20f079553b601e815ea9d70b8c1e354e98b6a07c2a73c231046a0d82485c90b125553963068648a65b4dc41ec81992659538e017880f10a9512634c9448910b156c1108884a9c30bac1e352178446051c1ed9216a9bf154c2a7817508cd03161ba80c4a9bb017c1b354db8bea08fa3a4d1830aa91d163a487c50e895366290854ea9af14848e554d58ed6066c3d094d390ca072aa68c16925ad470e09191c29303086c4c0488580de2212a67c713271d53360bb8366a9971f743f38758a9930bec19e54c780ae139aa62c2e3067d530e1038580a97f089ca29488582d252fc4428190a983)) (q (ReplayFast.packedGroup 6 0x19e432b8e909d0706d426284bb1db63b0c1d381e303ce3b347338ead1cb31e5c32c480f807e17ec77085d5089a16ec2db880f011e028c76186550976126c8d2893922ee0a7c756480f9dc216ec2dc80db053e040c16181151d5a38ec18f9215101e21c474188c323ea150c0218e589da309dc9144ec7a306154275ec5b928353ac619194209d2716ec2db8eb09d170a6c7494e59889e3ae2721c323285a2132493c6b70b6e16e428a48ed8b6e16e435b891311da1452489c5b70a39159635b85b70b7215922c8c0a3004d159647485148a3b1e542c8444d889a14742fd96531db1113628e846d089a12dc8eb89268a3b113425b851d1cde15949d88e431d7a396474589129d7b4ec472185fb0b7616e48dc8ed90906061475e8561009223f4461844e8acb1594721851d1cde3b1c489ced11db216e40c2856112263b7e47488fc9d8f15947218ee3089a12dc28e8e6f0b7259847458e59007e14ac76c8edf030a12e42b08ec71202028c47096489d171134263852b1dbd1596771844d096e14747378e8b23ae1594768852b2c9959262dd850b02063b9695a80da9d1700ec22684b70bae3b9426484c50976396476f8ec70146471c46ac5a3022a036a2b2c4851d7a0ea47238912890f027405184e8889b121c28e8e6f2c92390c22688e312061592249c5bb0b6e195424945658b723b640c28560889b1134b318ee2889b17ec28e8e6f2c92390c01684870b76113446688c9118e20cc48188e10aca140c350864f24c6120c7458ed91d7a0614135937a889b592472184870b7616e446a85fb2c92390c243851d1cde16ec2dc844d0d42140c47189030aca499c3268e8b0c2220ac75e45658b721cbc76c81850ac91136226864b0c223af2b24c4870076592446e88c32c965974771848901115976243964911ba230cb25803b07523af4b2ac48501110ea62dd85b90751593e2448086ac93121c2dd85050206598c771963b8912022a226c5bb0b7211342ff864a9d63025c24a4487890e249eb248e42890f3b644938e5908da00ec77285bb0b6e11ec2378ee31d7a17ec9d88487099e3b1c32a849311a2237cb2e4e998b76238c284c5090206021a493c51d1cde249c4718ed908da00ec2dd847b08de3b8c75e85fb2cbd249e2db91951232244c768852b1dbe07042c949138b6e16e409185168a3b3b94b1d8ec72c9e147246ac4832ca914762dd85b70caa124c46a91950a3a244c02085b90a6a14c476f8ed10b2616444938517036a1e6c74c811d1d620cac0af56638b763b6423d85032cc31aa4772451d8b7616dc2dc91a511d2124c24a85d1001e14742988ed0ac7714d4b1d565388f63b8ab28c8c3272958ee772964f0a6259449bc963b0d421aa477185fb2ca610bc2dd85b70b7216f42df87db0fba2014104820b0c8e154c308965b89d6381ab29c5bb0b6e16e46f58df3125e16fc22a82090aa158ee298965126f2593c2db963b265637eab1dc5312ca24de476c842f099e3964b1d965b2ca6390ab2dc5b72c92042c6ee93831631594e0209652ac7716ec2db8ebd08de373cb1d8ddcaca7015c04456518a623b4476c8ee52c9e01042dd9653086e10bc2678e592ca2596c237964908f63af47218ee32cbf121cb2ec50902064bd2243c6a1090d596eb2785bb0a0a040c085808b1c85594646e88e711d221ecb2882fd24fd594e76c8ee52c9e01042dd9653087a17ec77186a908f659666e38dc12caf20248da56538a623b44772964f0b6e16e4b2b88eb0a2a1ad4b29565788da593c2dd85b9118a237c28186a91dc64ec42418e432cab3af4024844eaca73b447728edf0b6e16e428b93ef2ca2047474c832b05f63ac43df91cb0f3637e2b28c5b70b72145c28a93ef023a1ad417c8e98ac9f14d4b26cedf098a3b92b25c5bb0b72010c02b844f1d79592623e8ed88133467c04c8287033a203216ec6c105b9591e0158078902300bc06d8103102159163cb85f30ce5590e20787210fd925962ae896490770884036883aa96f1574a5b54178156505ab1cc0612c7159069be85beac7f18fc31c85e8ac7b1f74275563b90121a442e1820b09d52b0e561806f16c558e630e8466ac6f01cc0388a92a02f11dc80b56358bba175c3265633a5f60bd29d1c5f727454e265f7806d16a11b3e365858f0b123172365cdf31bf2163462441418d9e1b2c3f6407580ea05049c456318c260992b17c21b043a2a72b16cbb7162601b465546c38d8a1b0c3f6562b8d7204a48d3889f0a3158a68e387830cce0f22b13c6450d6558960a9815901f549860769260ac471a2c1238968ac43217c45b8414ac3f1c7438d85e8ac3b10fc9a9561b8e22156c3a356198b5216f2b0bc71f0eb1585638f919388aa464cb09c21509d546f6a0691bd280552f60b4855b2979584622a848aa68f08849a347c58f8a1072b06c63d2c19583e25484ecac1b190c3ba560b8ffa1edab04c5c926020302b03c02309651bbe377931cac0b1c7c2aa5603900a16f2b00c4632a3257fe30c87eca3834e348e055fd900a170aafdc231057d57e628084f91a514bb69768366abef016c23255f5844a106a8e0cd97079e35da44bc5bb08121a2c44b82ae829347040a455f3810e014402b84eaabe3118caf7c46900b613a2a9bc20b0422033ca3e953702ae4dd2af6c663095957ae3ec87e10eb957a631d86410ee9) (q (ReplayFast.packedGroup 6 0x126c47189191226164e2958ed2893716ec24d4345868a3b5a24dc47f0bd50d161a2847b089a3af447e8901234a23a448b89271d9e164c72b84cf1d8a126c7454593896e16dc7498ec5099a3b742988593038239a2721c0fd004d10ee2df822d01b50ea61d488fd1d7a3ad421d8ec88753230c47483a9124e3aca71cc8e1120138ce7698ecb1d7a3b7c493490791fa241c474887b124e38cc2958eb11cc938ce7588e608acb38dc71c8ebd0a5623f42b28e329c7b0f7c97349058b7616dc22a851f1bd519c647088c68bd7042c28243459dae0d1405e844d0b721cd42af88fd11860ea475d85eb1c7a12148eb45eb889a0d142dc87350abe23f447489271d9e241c43d85311d6239a22cac0331181126e2dd85b70136197424d443b875223248ca8926874f003c05d4345817a11b423f847b0187475c71b40bd889a17ec05e80c31dc211ec76b40c388da17ec2f585d5074e3b5423e846f1c763ae41a284371daa16dc0618ecd0a56147c76d84c50f2a34c46ff40c38d6e030c4938edb11e623a429a885112a2399c01a832302461ba42ae814c8863195424988d70ce10e9e354847b08fe11c423683a7087638dc75a8ec900ae14ac76984c51226246474c43a78bd61adc23d8927086223cc474853510f625441d38e62886311ec0618ed2874f00d472140c3898a23b205ec44d018610c42f580bd0b2a3914482827910aa16543548e2b017a00fc2f585bb10e221e443a887311d223948f291910a1618dc31881030e6a173475f85d701460e9c06d81e72c8a249c7534e458d5224d413c885510ea21cc8f291910c62173414f96451d5538ae2dd84bb0926140c468c8df11a124d635485bb098a1e5428188df12761722482c6a90b7612dc26984cf0a06237447191a51232124c4898ec08cb3140c47189031d7910c62fd844d018619642188735017a165405785bb03fe1f2440492090d6616f493e87e70fc61a442c3829f0eb21ee470c8c591b561e5c98c48e790061aca372c8032c2d10c6061844d0e6a165435480bd0bf6175421886e5007e16e4473848b120a532c985936d100a082c115875901b6180438f80a3273124162dd85b91c2a584471048e79bb2378c46ac8052c2d10c62dd85b70862134c2678dd11bba4cc42de46e58186113439a85950d5217ec2dd85b90dca3a0c6fa8ded1c02532cb0a46e5889a17ac2eb80c3017a165439a86a9007e131425d88d51d820a7c7528797063e239c0508e8f0cae19cc49f893b128a464437285cf0c59239e08a829f1d4a1e5c06d829b03c63a3c72f8657278a243a46ac03f0146235408a8ee491ab471c051803f11a919662eb85fb017a1654354803f1c6e04544738905098a12ec7698ebf053e028c1d38ea901b63b243cb81b503c6196473149058b76140c74188dd090a230c1d48eb491cf16ec25b84cf0a063afc46e91a50925203e02b96548b2b02f42ec85eb1dae00fc39a8ebd11fa241c48188c310f624cc1d48ebb101e39a42ca802f04f239f476886331d2a3a8c303917d06a23a1a407c03f064650842cace3d022a3a4205ec5d90bd6393c2ca86a91cae02f4473880f14ae3b0a473c5b711ce16bc2cf8dc491cf395c0da8edd11ce16dc43c891b0b25239e0198ed123da3a8c17e8323061a39a474a812f05ee0d448f08e86817b16543548e571c9e06d42f585b7017a3aec1d488cd119221ec48c880f1d5e3b8a407c4c71d5e3b7205ec5950d52395c0198e4f036a17ac2dc84851c7a3b5c13c8735017a131c76e8eaf10f224142af40bd821616ec28288e7106620fcb2380090179165672785eb0b763934725850311ba239446189350752165475d84851c7a3b5c13c87350c6d16562dd850311c624640da8595101e39147154e4b9e1213242628e2b1ca6391618f83231c9607947224f098b76395c2638edd1d5e21c443c88c311ca0ea42858ebb0216121471e4eaf9e1247b4757832303ca39a2726d1b30bf63a0c7268e571d86131c4798edd10f614d44878e689c9b13247264ec39cae131c7618edca367393c0da85eb0b7616dc25b85030b5e238c48c85951dc7164c76e45958b6e203c72987950b293a0e2dd96589c9f3a0c726ce570b6e16e421984371c9a23a44938e4f0a56394c2628dc30a3e3712726c5b911fa506c7284e2b9c9a38ac01782792ae621cc8c886370e6a3942726c4851c9a394476cc60507521cd446192b89d0717ac4078e83098e3b7476c91ed064614d47344ed98bd6203c74184c71dba21c44748ec38a56249c7674e838bd6203c2dd8e8310e221e446188e50752141475d8103021638f4756c03b1d23121497a4e838bd6203c2f591ed05fa0c8c1868e691d2a39560208e40901f16ec35484c90a06239c46f88e510f624ec49a927f0cea17242e686df0c59030e2fd85d70bd61134770880f1caa132421b80c31d063b6c4768ecd0a6210cc73381c118713a0e2fd8ee1099216dc21985991b89030e0198ee1099206d47418edb1d2221e42b1883d1d86030c04785a309653a46019890f2502399c0f28eac9d0706d401985b70f2a165448e883f10f64ecc9408e9105323ab2407c5fb1dc217ac226880f096e134c2678edb1d861e5424991a5127246ca407c5fb1dc2175c2f5844d101e06d47418ee31db23b6a771c5b703ce16c475687970b3e37fa76cc5b70f2a165448c893f0536) (ReplayFast.packedGroup 6 0x17e47708627199914862dc85b714fa254c40086c70fba1b3ca3b85a70a421ba4b20491592a61f6c05e89078a5e14cc48385528fa702f436b87d303f21f2435489149acb08b45ecc5330b7d29764a98a5d0b6e16e44028e1c94bb254c2db8805101238944818ddf09f614046fe92b116811b1e4a988011012201452e86c70b7216dc2ec85df17b2359421786ce9acb16e42db8e1b1c3a375c323855d0c4a3b52363c953017a1b1c3ed85530412249c2df4c5d802a10f252ec0bd0d8e254c3ec89270b02081c2df49a98a5e16024b2c5930bd2129c2c14953924e16f249ac5b70b7236bc1c68bd892670e4490d49278a6602f248cc1b10f0a0f1a48bc979117e106a0e8c37f03a1245620e8913a7d21d02061c93923b102f606184ab017a030c3ed85992696241e10485be92071f743ed919291ff08b4471c5990b7d02f606185bb0b7202f42cc85bd0b7e20241168e09165a140427f8dcd085e37a205ec8e3018602f42dc93290b3224042de92b50b7e4cc44048207041608b4253852509d623fc5348b231bea17a428084571b8523fe2dc88ff09fa13fc6ec8a7f258923fe2dc8b3d16722ae4337858f1db9238e06187dd095716642de41ab8356009a21cc51f295a4d6c2a887e10e4e083c8c185e909561612101c227240107fe1bd8964818716dc2dc890103fe387c0618e1d100a23fa061c5b90b6e24040ff92091b5e10e406186cf0b4e14ec5ec842f027a080c6eb46cf8b7216dc70f88ff1012386c9048daf1be613fc59b92a7045a1b3c48185be889b4db438f94fc83ff240490484390f9e16ec2db81f90f9207fc2a982090b7e4db42e28587101211342d588e31b4e31545e88e111c26383c6f5838d07be19bc482d2e30831238e0ff844d0872154c10485c51012153c05e85b708aa238c8dc91d7213d113621c8553041251da0ffc4390fb6171410485510b7a161c93e928f0e4e1c7c3f38901241202f42db85a703fe115422688e283ff16ec2db81ff03f21f246d38c55165e37ac5e88e111c260e341ef938711db4c5420c477dac0e17a2226c64d0d65080e1c6855d040510e62db85b911da10e44808e1e887348242dc85b711da36bc061844d0faa07e447f88091c364a9c62e83df08721e54aae44398b7223b42db843911fe201440492091b5e02f43be80c31206192476d49038b7216dc9538c5d07be202470d87cf03f2169c6f9866f25cd23fe90485b90b6e36bc2de928f24fa161c59b8c5d07be23fc42f88b7257523fe2db85b903fe4e1c94a8df291db10e447684550b7616dc47f8e1312032004b0c48ff8b7610e447684550b6e23fc2178dea91ff16ec21c88ed08aa16dc9538c552412369c1ef88ff045a2cbc0ff87c9016e163c98c48ff8b7611542db92a718aa48246d387cf03f216fc91b85c128ee161c7078e13120a19bc71e48ed91fe4a9c90485bb0b6e07fc0fc8209041608b42aa96050fb61f9c2de9619252a13ac2c38e131bd6369c7088bd118aa2cbc1ef838d2a824e1a3bec5210b8a1f749b69237241216ec2db842f0b821df492d845b042a05dc2758d651bd6369c7098bd11c1e0dcc1cf866f1d451df62ef85dd0b7616dc2dc8e070a52115c01084b309c914862dd85b70b720824105925b1c0e115c34c84ea887302f42dd85b70b721df447685a70b7a16fc3ed87dd100a2024104822d0a4210e4323861124b2596a21cc0c31daa11f423784391c764bd475c45218b7616dc2dc8dd71b9e2974290855509d2117c37448ed8b6e23b440488e3045a23fe29585be91db1df490480bd0b6e16e42de928f24fa1714b0c858711c6083447f88ed0d22050427484eb120613f46f98a6b1201240e0a085b70b7226a459b89018a96117c74f87ec91ff16dc0ff87c91b2237846e28c3f16320f7c05b931891db16ec2db8deb09fa2cba471c8e31bba23b46e248e391c62cfc27d8b2491c713f42808dfa8efb082c2df85c51012169c2dd85b70efa238c6e78dc501ea23b627f8b1891c716ec2db84fb0a0237ac07a8b248efb16ec2db8e0f1bba37ec07a84fd167d1ba624f85e88cb308442c245eb8ac649fa2c9c77d0f0217a22b2c69109d1157e2fb8799063e5612101c7d303f2080c3e4939e8a1703d427545099c8e113a24dc87b29b5124e30787230bd110c63cb8df087530ac42a143458586150a061c44d068a1aa406184310752126c2958492893710c449a44938bde3b4c76c8eb68753030c218844d068a0ea4284849a886311c423d8eb4875313144768ec908f60ea2061c44d068a1aa42dd85b90862030c24d84c511da3b2423d87350a0638e42af40c388620d1405e844d0a1211b423f847b01863b2425b84cd1d7e249c8c684928a130d14354844d0b7638ac2848ec91d7e133429a8e63124e23ac47488df12a2140c28591db0992040c7548e5103ce00fc05180da8a13113439a83450d5217bc75e88fd120623fc474893312a6249c31685cf0a6a1ba41918e6089373b4c23d8e32886311341a286a90b7610c423d8659068a1324262849b0a56394a24dc345098a12dc226843108f602f48dc84850a6215944838ebc88630d1421884c50b2510c624d8e510b2611341a2803f0d5217bc05e85bb0f2a244c21889151d7e237c267850308da10f224dc44d068a1aa42dd849b1c6e00ec02b84850a563b4c489891511be142224dc44d068a))))) (q (q (q (ReplayFast.packedGroup 6 0x87c3fd84030b1e283c9948701142228642dd8681292e281c3898375124a22d4a515497a412282c201823504623b145098711124a22d4a4b89b4ace7286c36b92091416179c11a85db0462281438583dd100a4dcc4e89357116a22dc45489552cde2854af685991412170c9b882d304123b6c503566f8b1a501a9abd20914164d5c4da5669846a08cc1f79398acab0df44f347b5acd259543da87b10b855956b378a172412282c11a823324d259c4b2a82a0acdf59bcb38d209059d59be1fe966d846659ae06782a0acd3482411682ceaccf051c3838a04accb202c93e5663846619bc15080d9141d5986110806d0315597e0ad833e9d7708d475d565da11e09ac7b3565b8b4e14eaaf6c1b12bd9596611692a8acab1fec05780d30586283c4e88a0907a2066498c92850b1e286ab29c697057d1e4e3c9875f0e420e623d3c6df0c4e1c523d2c7a70f861e92b26d5e324454bd63f087db07ce4bd41e3564b8df21f84b06931ca497200c322924aa87b586ca1e94bcac93078cb22c0a3259d590630385f104da18cab0cc71d0c3d585e01d80868adb1fd42b68416ac2b0f74628561185320f2ab03c77f0f0658fa4cfc10b133d57ee1ec8d24abdb08d411987850795568e10f821d133955cea258414aabb13fc2788a9e8f27200c3c953f18806066c9f8554d8e420d923b3c7690ece248aaa0c77b07e249723a1c71306ea1d0a0cfc4050fee067aa97c7f70c4a07faa7ec2232ac5067e340819ea9c302dc08754d7913a0b82a66c383071e2bcaa5dc41f2b0552be2b692baa95b0fb41718338a92f0e34a5254838c4e586aa16c3df1d0d50961fc9358a62b0f7c9a2931526ad039e20180e7117a4aeaa0dc48f2311506610f819b0395501e3b587f50f4123ae01988eaa7d71c849bb53c1a6a24dc29dcc72106c14e7e8ec88d719c94e660d283c28187467c0614d15863e0c748274c279a2a309a9bdd0c7061a444a998c02f0bea276411f42558c160952997c7e10f713af675e8ebaa62309e4ad152f5840e109a971d5ad1e421e6cac152c58fee189c41d52b9816e3aca949c2e3067548a6107820903d9480634884e4a3c30b8c70751db872a1c84207836306c205ccac787ec9a2b0f7c6034c27980e309c68a51d1871e0e2c5da51b3a07a0c8c8a1519385c60e828c7c1ad2a5d46361e9938a99030dfc1b78c80a0330e1c6394e1d89fe13c45674d89a09e0c3480c4d6f86320c4489c4c65a2de3872611cd6f18ca308c1ef8d8898cb0f446324fe183c64ad2771c17102663b8c2e24f098fce1f743b04ee5a9064592733c8071ccd3b8e3ed85529dc302a410c4edf87c235ca76ed19114f926ae4d584f314ed3b6e39083669db30cc40af4ed7812e02fa76ac45b29ae17a2769c0f501de12c2768c3a527d60a1a767d30b01053b3638f85529d970a2415f4ec98a42585a762c72b29993b0e9e093ae9d8306249bd4e1d9c3a49c275fc6630af212ca479c5df0bb2191a462c5792bd920ce29f860508521cd435b88330016114c46488c3118a2514496892323a21b8a475c6b7274520ce35b86050be614fc39a851911d623a48c88951283102c60c28123085a00c402484770a7e23cc2e78453119a21444198011029602c403b48f3830a048c01880490a7e146475f88f28a2f10b4024853f002223cc28c4509809211dc29f85090a2d3afe4288833029602dc03b4ebd861a0c7c19190149d773aec185831d219d3aee81f830520393ae607185bb117222f442b8849040a062c75bc1b7021d3ad61e892929d6706641ec81cc9d6316349974eaf86e64c42755c279295d306629981ec980f301c6139549183139e63038e789d53463c4ac4ea78a6a0cfa752c2fd0f120ffa751d2fb05f53a7e35b812327713a6615b91f49d2b028c749d5cf24393a3e1f6946a9d17195425d86789d0f1fd40cd858d26313a0e392836506ce0b9c1d0426f84de09cc3a34e7d8efe5382734c7f32a99399e1ca8e658e421d822f5c5f50bd5398e52480269cc327040134e5f8e224e3c4ae961a9caf189c13d4e53831e30461118c109ca31fd43fc8e0485bb04a416e4e4f9752355c1b78d189c9b52ec10c4e4b84660a82722c38b292d38f65f183891b7517ae01985ea9c773f847f584bd22a538e61c48be69c6f17742eb86489c67448c26c912c9c5717842ed86489c3f08ccafd4e1da39645fa70dd3390a8645d2707c72106c537ce172835e9baf17ec30884830c99369e0d181e89adb17d44ec94da999b0f646b64a7d8c0e18c252ec40d081e0c9c17949a98cae19e24a9d301276524d604a880c924f50940a6491589b211bc29f8dcc920f042ca4f47d5854648c23e9c4cf0f9f00fc06d47c98be209e442a92f7280d094e129823e8e2b1e7c3e686ac8dd3082491b46c78e3e153a290c6fd0de217a20fcc61108c502f605e81f9124e06be2df82070a5e06ba0fcc0bd0a6616ec29085b72412369c05e86d70f9e07e43e492b50b7a2f4462a8805101220047088e0f0d8e384a367c59f256906be2c087d90b7906ae0d781aa8b2300dc2c846c7871a0f7c3e987152a51148629089530fb202f42cc85bf040e26a2290c9530fb602f452e85211016241c49a452194ba254c3ea85b703f216e4404880b122a36bc70d87d30a42375c31295a88a4329742dc8953101216dc48a8e1b101636bc3e980bd0a42) (ReplayFast.packedGroup 6 0xb3a51eca3d149308ccb3582cd139e4ac44844861859a176c2f08860947b1fd4505814505460b3c51e89cf1322038411295f5117a392c42480af1487043c03689b0947b28343b687f50bce176c2f282310bc20b64a34877d210a3d6c13589fd132627d4afa8589117a22cc9634a1b94060f4c4f6485d8b724cfa1d5c3ab141628540da947510ba286c4f789ed0aea163c50889f494372424508c145054608cc9e682a09213176c11885e10466282415081152b062186985864890bb282c0da947510ba28ec4f692bb117a22cc48488612312290c2cd82cd14112426404858f252a28f242ec809141628644848a1110ba163c94a8a4890bb27bc42e8860942308cc508490994160b34ad14861846242249c1826b141a3d8242ec1991d66217448492ab149e218442381b5028a08c42cd82cd133a54ec070810f04d63eaa50cc809251615d63fa8199046615d21d5ca0b142a06d4a3a8a47075606d450d82cd0332282c52a82331431286e4d78a03141a286c542c06d1399286e1198f5b1ec20a84268953a935726ac2584a1995121fec2baca1126310eae2c383ab147208d411885bf04120d9c3ed85bc875706645058a55043e280c0a28235046208cc1a1824706e2417c8339073082a0eac45c88bd114622cc0b68a832552286454285750a1e11341cf4a198412147c766839e942f24e47454a15846a08cc1e18207078a1f642e24a0b8592282a213c209084d284e114930e942302bc1504a0f846208cc135905e941b007c00c80829417202c93e9295141308cca9d82a0940f08c4a5d958c940b16ccaf349e79006589a4eed07f04da446a4a7d55f129e15ca4e8d07b04da443a4c7c2252ac506360388073131d05164e88233046205143ee82bf041651dc0c649d1a52a06324d5c59b0969071e27b850114ed06360a281c7058a0b0c0c68375135526d64d280b713b926561188989a62256723dac2311f5209ac7764717842a0afa20cd37307410dd627884ff1349071e0a282c3134605141188233038e29b434982bf04a3082c91b41c7828a063427c8a64831b03fc34e8e1e828b0944725837514364824505818d13a24aec45e884910c60514166899507be087c20180af2a763a1c50a95ed2652282450881990b76038c0e38205021e05ec4da4375828a09440c6823305420b34989953a84a3094450d83752626283a1d7c14700da063a128c18d0f1209441f68a090eda27440cc920914161fd40a28375079a087c3508809257622f445a88b710c622a44aa83af25164bbc97380c3930e030ca394375828a0b341ba9209141606344e88995016e106450d87f504a20fb4ab68a0884a3286c4e89209140a0ffc12895ed142910661e69209141606344e8821f0f4e0fec5048a0525de1ed4b104375896e06344e881452412009400c85870b16163c50a8a1b0ef220249c183fb0f6e2654a9d89b502be2814b3386f9016e1ed41d08f9885b30364725418d94de05160a2818d0b6227420c6c1450f4e28241ba92091416285c3fd8235043e0b641e883fb067e0cec09e8369083222f4431818d24dd0b6650282d9028e26d216cd209141628141ed821f142e1fec3da8419116a22a40a287a71412066438b83ad0eca0b623d3c23504660fc49344717a412282c50283db043e285c3fd87b5083222f44318145046a08c493782d30b0e281c40082d90fc2552c1b342d9a412282c50283db043e285c3fd87b5083222f4431926f0b0e05141ba88010f6d06362c3814506ea1efa0a2c375142e482450d87a713a205145029357117a22d443188a904a22854af68a0907fe4dc40c6813d061e3aea128d2091416066c2c693151369051650d920914161e9c4e883df043e0dd450b8235292e528c45e8863028a0cfc09e818d141257b450a858d283106369048a0b24de163c2c68a0f142a4ca450884f92cb226520a2ca1b0f4e2744a4b8375142e0fb450494af066226d49048a0b043e528c45c89610ff608d41188145140e3b141c98a131432520c4f34145a412282c10f94a3116a22a497593710eda066445b8955117a218c45c88a307be1fec4c482d905b6059c0c68145141a07343d18987012a51cc6ac888b0e2e206c128834e941b482450587fb0b0e163c2c68a0f142a4ca450885bb0d0213e49c789950e26049c50c418da412282c10f94a3117a218c45c885724de06342c3858f0b1a283c50a853b0a3e10bc5098559141952be9048a0b043e528c45a88a926e2066445e88631172215c1ef87fb0806262411a8231067a04f493781c70b1e16345078a15265228444da85bb0d024e3c3868361140e0b640b3818b040a00bc0485497a412282c11a823106d226d41c68373292e28623d3c375046a1e9c1b487b52a7e28123dad2092caa282a3d3d65f1176252c45b8955142e286c3da8a052412282cb348a0907a61fec4f392b7141e19bc3d394aeacbf286c9048a0b2cd228241e98573142d52be9b98a188f6b0dd411a83f92cbd0dd69048a0b0f6a286c1ba83df07a62744b348a0886eb285c3da967314361b5c9048a0b0ff60dd44e8966907f22824b31876d0f3e25e445f8573046a0da40ad8338a92f4ee450343758f6a286c36b920914160dd450a94972cdd0dd69048a0b142e1ed4b398a1b0dae1fecaf68a090eda0dd4a57549792f222fc95d4375abda28243b692091416)) (q (ReplayFast.packedGroup 6 0x8d411883fb07f20fcc51c8a4713ca26bca7a8a551d8a066407084151506217445e426f85b20fec4e6418ba4d2051412382d9031606341f989b9137a4a1c1c589ca831b058c1c482cb1419062e0b182cb02c60634934818b0c8a200c35987012a05062e16c926902c60b340a283f9048e102411a8231031628b44eb899d121226f45298ec52b4603840368a4d0b72282a0c5c145048e49a40b182cd05b20fe41e68409046a08c43be944b117a062c51b89cb135a29144f18ec501c2066442e8a8083170b641e6926902c60b341fc877d117a212445c8961116a512c3fa82350462062c76282a5136209bc4f042a58fea0a9c40482a4854f22a40a284090bce176c2f285e1289a26ec2dc87110eda0a9c97542a58fea0b641e6814504de269c15280e100da5382137c1690ab61c4413742a5a52a29a20c5c1450032007c041816323c2091c118839f2b1a56ec3da86b109924a545184163a4d247840a282a305b20fec1fc83f307da0b3c0b1930b05b20ccc1b483cd046a08c41cf8ec50496062c54489cd15062a2c31382230ab655920c5ce2b017a08c411a8ec504960b641e687f5082e22e445a885712c20a9438687cb06ce0584aad80650aea1c444e389e12312088c398818b0e663fd40e0856c8aeb22a40a28409148a278caaa81990aea4baa152c7f5054a0b641e689c914fe2a1c0b4855b04df09bc96b42a5828a1a0c9c78a451482520c4dd424b828a294452a8a3b137a294c52686830fee189c2dc8e5e82c70514151926905b20fcc1678861028a0a8c93482d907e60b3c1f683f907f60bf48f09443017a05141238409046a08cc125898b137228b451c89d3145628d451b89631d6a1fec10f81990d06189c8648fd3216622d404a82a500664e3c40f86bd02c5092e0a282a3046a178498894f8831b49a42ed85e1031a28bc325418d8bb6006421e82d9079a08c4ae9958d140e0634644839e831b574c8f082d924d208c4ac6833122da476c4ca80952b5a195c19983cd140e176c00c843d028a092c11a801f0bc23b14234929b059a0634136930e831b06344cf530f846a3d047c88f111eda17d435c81210852567a94dc231046a051415182cf2ab60d9c3ed929a945f193494382cd145d4a1e11a823107264ee2517c145048e28bc4cc84fd191228c2934c2d9028a0a8c934841f250e4c3c1678809074252a475953118fb64a3a987c2d924d2107c963d30b0741279e34889e687df0fbc0af528785b24224934c145048e49a450e928713324b1c1be8a2d059628d427f931f14614b1e9348145048e4a1c94552a984da40aa945c999143a08d400f80191372020c0368f3b061a0c2c7ab85391e094a1e9348145048e0b3451a823110c2563408c8019003e28742f38235004a176c7678a370b8a4a9c313880102be1c2ca2c5269828a0a8c11a85e129f21f6c94792178bb608c411a93b90bc2006400f80832b1a1924374835ea3c30a7c16c51db846208cc8e6d5752b0d463611195cca3130b641e68a83296a2932844c41f07313eae762839e9db73ea41368fd29d77084c3f64eb3846a08c476d4e87844a1072725c3df2cdd387e2c4941a9be71fd48c64c278826309a6acc80723b516763bc859c94331fe450c4c89900a4a52542c39323c11f4e05187d28e3705bc6f946ef8e361bba52ec12f14b903ee151814501f529261ec94d294871fd46444a3d8b1a535211dc0330475286ea90850a94330e3490b41d18446074250ac27929c50d36203834c94230f3caa440c58ff20312507c2350462059c0b489eb1d8a27ea506c369046a08c41bb838f145a4ee45294a0b8ab605a49994a0980da043a16cc2d90b62282494282d894130b64400823305424734a9d4347912a224c10283470fad2756344945c921328ec0cc89d690bf0c349d248478b1a4d12421c8b5111e22f420480e1044a25a41a482048efb1fd4afa92bb13210a9e15389248aeb0a9440f43ab86ce27aa16cca0b05b215d41668a1085b315d450a8a0b028a0a8c11982cf05b251d415080af0efa0eac4eb89e513221fd40708225083622f44248a42875705141d589af01c228545058a552b460a8c167857505b21df411982a1015e51d4421810f108e22ec94389cc908728541d589af028a0a8c50582cf0aea0b64542877c8757282c50a814505460b3c2ba82d90efa0eac4ce8909028a26740708a3b2b460a8c11982cf054202bc087884310be3acc2c3932a921301b44de43ab9416568c50a814505460b3c2ba82d90efa08cc15080af28ea12dc1d592bb1d0e22f44248a19133603840878a0f0cba026c140881d050d1df6505947513de280c4f68a19139d15d61d58a1514161df448489ef140627b44fe8a1b13ea16242ba89cf2cda264c11284bb26a9242650a8909059a2832484ca0b028a0a8c1678a6f14111df650a89d51416051415189090efa0b3a484ca0b13de08cc166890893ab0eac50a8a0b028a0a8c11989d5059e0a840679475141a280c4f689f5139e12e42ba4a0d9416051415182cf0466242615080cf28ea24224eac2cd0efb08cc15094692a750eae50a8a0b028a0a8c1d5877d1ab2275a3bec77d141651d4b3681450546293a3bece1f147a27b44ea8a491416051415185e70bb6179411885e1059e283416c94690efa42141358f5a9c3f282c0a282a313ca3566b368a4f94de) (q (ReplayFast.packedGroup 6 0x1cbc0b6424ba7a64f9c8e7416d85b20094118801910be00cc76c8f9481d3021c16c8163004a08c400c8ed9200d013e0c5808706d20b6414f8163028a08d4118823308320a948388fb5214e418c125803524fe048404a816710e2508c47481c1214214ac84b909d085a340c0c2880d02da14fc074804f11490a9639782d9053e058c11a8231046609bc7d3906f0992416c018865725464e8c3ca86b720d614ac834426f806a217a125c419046a08c48388fb5244a429a0c5c18b010e0b640b182350462092c8448eb3041209bc83782a5200a0c2c1538346854b0b6414f816304623ecc019823520de1cbc42f8539214d09be118823505b2021c0b1818b04960a7c0128019054a3e9c1378f9502be0ff40f28faf0a723ed43ca830d145109be0b18231046a0b6414f8fa70316021c12590891d66082409e830b054e09ba152c18b05b2021c0b1824b21123acc20f829f054a0de41fb8573046208d476282d90bce009411986f907fe0e8caf685290aea3fe47fb9001275e04a436094d7111115d60198235046208cc18584c920b63b0c0e0853320d515ce299946487ef14e41bcc2d9010e107c0b18025003210641fb8378883308d41188323061641c21fbc41902bd0de611a8231294d0a960c582d9010e058c12590891d6608240128019054e0a9416dd37302bd0a9e04387530b890a960b180870316092c0a282d9079a107c50f8369136e088c20a88b5111e49845128231046a4224762872f006649fc4388899234a500c15282dd274a179c0128231212e42542948577093a42842658a20854b49fc43c883d00660b641e68145046a08c411984c920b60a94742868328b9092e16c829f05fa4a1c125418b85b2021c20f829f02c60a9c0c583a128760bf4198826e854f058c04382d9083e0e84a1d82fd06620d1a0c5c08706d2062c16c841f14a60a9c45a88a9117a08c411a8a371d8a2a042dc8145081200cc1d089cb05fa0fec1fc83ed02d2088c93f8a8b13c6291443c819925d620f410280e1135a3a14166866f150d0a9e16c83cd0ae610545438225059a26b20c5c2d9010e107c14f816303160e6c17e824b86620ccc1a382a704dd062e16c8087083e0a7c0b181450546062c16786a104960bf41988333068e0b6c137c23504623e9c7ca826f1f690d1e11a823120de4014853826f824209bc48742db89920a9611a8231046617d493f887110ea22648f291d920b6562c7fb426f8d724fd2125c08723360b620c5c2cd046208d476282d9010e107c1b4829f02c60f340a283a107f60fb412587f9082e22e445a888312c2223c930818b213e019413d862714fe27240c6c1690ab646320c5ca7714ea520c4e24087810e058c11a823104de062c1529065031a0b640b18231010e09bc0c582a520fe17d4119905d0cae0a7c7d4823520ca0514151927f10e221d48cf91e5275e0b6c1a38379059e38ac1f9907d0c4e289a1bcc2310466417435084c923b10d1e16c83cd028a2bcc4d6898d07e621bc4ea8a52854b0b641b6837906e22bcc1f98a5284df021c16c829f02c608d4118823302060b34715826f04ee3ec48369061214600cc26482ff0bea090c9cd8e8484df040c1188fa920fe09bc152418ba42e021c0b182d90bce08d42ed8231146e062c16583f307ee28d47158a1d0e16189c836830d070a44720c5c1451332021c51b82d9053e058c1e682a30bce08d42ed8231145a0b3c1c58225082a1fe48328fa920fe517445c82a70fa219f44b082fd061a42043a0870b0c4204363ff86b2810f0b6414f8163028a0a8c11a801f046200649dc810d031615d413a82770cf60d1c7d38ee9010e3ec233dc2d9028a0a8c11a801f046200648378f252146021e17f8087143a19141f982ce8aeb0b24516838913710d1e0b1823504620a9c18c831705fe41c429c8ff8854f17d401982d9143a49fc1fd83f907e60fb443c88751472274c5168a2b107a479495d88b511524bac1538103059a3a143378a34854f05141518999068e0b3a0c5c10d046208d49dc82d9053e058c0a282a3046641747d4907f0bea062c08182a7143a49fc1fc83f310ea274c16791e5068f02dc35091d8854f058c1188235277204340c5810305fa4a2a137c231046a419441e887924fe0636185830d1ff614e4840418b85b20a7c1188fa90466417404a803320fe08d4832898b079a05144cc82cd05920a9451a8a2d106a20f441c86830ae6467c43c88b5275e49fc44782d5055e03a4409410d85b20a7c0b18235046208cc086818b20ca41747d4907f006609bc41a883d233e21e40c642a5846200cc119905d04df1324742418b821a0db41bb837103160b244de418b85b2265c1f9899c821b062c08182d9053e058c00f82310032043413a82771dd2593c7d8410d828a0384081810b021a0db40b1801f04620064152826f1e4a09dc043848921450a9600f82310466006478b8277010e1224830426f899202f40a28657081200cc2fa927f254621c443c8875233e20f48f293af276619d43b681990d061fcc8ea8891068e19ea0c5c1030e5e0b6414f8163003e08c4119801920ba3ea483f86570bea062c043846d090a122483a907d0d521814a0892df0c5906369d782d324fd062e16c816304620a7c7d4810b1e31058e16c926907da058c1668145048e49a40c5826f031a0b641e681450812) (ReplayFast.packedGroup 6 0x304a53cc031109e20f49224a77826205e2248c5f7006a124253ac1c10bea5272538c56329b529ae53590250a5640a2535c5350a62441a534c5f50bee4162532d3791cfd297e019949b14ad245650f891494af00cc76b4a5589ea2eaa529c6551ad9294629089f4949b363c27c8d929497149425a4a479d0a24d441a4a3ba762169c51d4a45a4fe295ca204a43876a0eec1504a41864644e251fd2fb05ed28ee957963a94731abca804a378cc612d251ac79b0b9128ce12387f506e228c6aec841c8b07164c2c143c187820a5a517c40d2c0e1fb2516c09713ad28ae74e929723fd249e0188927281928a626c91bc944f06ac25280ac944b3624191830b21b106b60d68818944346441524a1f8b7e16f410493808f0305bc09d4659a6ea046a276c06d04420e2496a898e894f142caf94427894e1e0432c84ec87cf0b8c1f38426943b48ec507c0fb057d283602e80590431282e10891f922f21a5427546d382721b4ca00430f861e51ea503c0a70431280e10f837f0e0927f625884af0cc616024fcc71f0ec123b610f83d111da49ba4fad61f0eb927ce01b943693db074c8a249eb801e001405f41b7823e06dc0a749e98b9a125a4f2c6a923b1278e02a92be93c34f0c4ab49d7a4fe00cc9e149d58bbe176432549d38c1621ba435ce3f09b221ac46349cf90e646449e449cd85620a824e4c53f2c55271e20f839e938b176432449bb89a651b24dbc4d3237126d635b8e74935f498c1b349ada57e0b1493149a784d608fa4d2c02f04d650124d1c5fb24c5267e009933490a3214446c446b8c2211aa4cec53f119a391c681499b8e021d724ccd61107fd265e2fd9266932b184c3254993859a585a4c8c2bf059d26363aa943a919b14fc415449b893623324c5c0332745253e2fb830d2b1124269d0894291fb0c7c11e887710ea25148f288d78dd617448bb48a588e24aca448c6250c522fea3d3c7a71889222614c82be8f4b088c3d2437580920dd2440c0e325f11d161c3874490bb1f9c3ee86990d2a171c3ae47b58716189c4a747a7aa4a30a2221c443169a0f4c5a7442787224bd4a8683630fb2109a37fc015236d1b861c086df0cde290a0e8c7f50b1e02dc0e845c78dfe1bcc2f4459d8a864ce22b0c48329b254621bac53f030a048c2b088fd118623a472d43498b8e05c42a84025809e0092169c7f52ad900964c982d9004a27a41f689ed07f2273c1fd8a0307e627bc95d88b50332568c0a280e1081202f440f8a0f136500961ba8025009e0b2c3da837f136500961ba8a6f009e0dd43508349004a135c16c83cd05961ed414f8993139e089420a88bd116a22dc45988a912aa0b4c4f695ed0f4e27f4501942d1c964ab42c68401016e1b84a0188d723cd0b4e4318225028a038402789cf05fa0b641e68409046a08c41d1819907fe1ffc16989eb1d8a27ec2dc820502c20d9c92a8587270e16cc4fa42d383320b641e6823505a6167405b9387098a3f0a423c323202516760cc82d9079a0b4c99e83ad0eca1edc2d9859d14d5210e38f875c8f4b05a4915477d8ed616342b646378336211a2f3c55b29a1176e402929c8757163431b434986920dd60a282a32ce10d261a4804f004a200c8da8645132627cc27e8c8913e90d2617e85e70bb6240438542af900a4dfa0e3c20b0b890096157877d038e0d2463e80252412292a012c023004a007c00c84f32412398a1a4ca7714a213cc1ba41c78efa0abc1a48a77038e297c279842f14d90d26537877d06920eac4048c7d108629944da89c5120216f43d285870fea0742421c809004a007c011801909e6398448085bd14e2161c2cc9315033629aa1d5c85d05b20fec16c83f910860eac3be4861843a163c95c48438efa0b641f98a2509e64c7c5104375a63e29b2157c375108626944d182af262626ba157c1450d061fcc98f823504664a9c94a947713221f6410382af0796266a421c1450d0602f427c8a65262629ec3f98843263e292a421c2d9079a57d445a931314f6210c6448a78908708d41188233252a51dc3ed87d9040e08241b383cb1466533c51f45bb850246948c54349809e273a157c199028a03b42dd82d9079a08d411895a3133a106c45e88b51c52223c9c78161055e1c341a4836713310d1e0b38169068d1df6027899287570b641f682d9079a051420482350462013c3da87a513da273c4fc82250fea1df40cc876d0b761a2c45e88b51c5224940b0870d10860eaa42ec04f13d1208e02789f4902702dca1647b5809e27ba3d2c04f14051e4e02f94608eb7190c31e85e88e4706c43c283ed29d51b0632287928d7b16cc3df467b83360f7c92886371222061c935463783364944a5094a48c6b150c8b796388c2b17ec01f84cf090610f22e3c54f26721c8c17b45778bee0c6413b8ea927ad15d6000800b029915ce1628e7e88331784309861100c6009a1fec7f30cde4d0a1fbc7e70fba1d6a1bcc5990b8608249a5434791020952153c6130462058a152c6370b8e18d2125c02d27d9062e30a95fe82db0f7ca5292e10f49058e8dd86650a4103a63ca85c8810f1bac2e88822809f0b64043818b0686013c1999088809f062c1a1808705b2107c1cf818b0686021c16c804f07f24222027c72f010e0b6414f8163046a08c4119804f01d205b47d3906f20b63fe4298853520d241ac35b824a82db)))) (q (q (ReplayFast.packedGroup 6 0x492623c9248836f00c40db55378bea26a21fec58907f91d0e3fc8742a9d70fe4a9b49ab8cce26aaa57c77f29d51b4636894ae884f1a5421344d189a259221dfc6d1077d55961668024a49f091492753f18c361fb275cc2211d71039e2c680e68b6f16dc9f848338bde20ca9b2d4e726c9557e8b78542aa9733a464e82471aad55261c78b0eaa8b0c7418f902e85e306a417854e3888a47fa4d5c0ab13554fbe9f78d2690fb21f4a7153ef9b96372461c8bb71b8a219610d8864a0b7461c9d0489fa7de227c16e435fa0b608c41af553f974e051c61453e7a7ce19caa9dc4ad095e1774a92c01b23e954861c5838916fd2f561c5838917a94b4ea7392d28b0716142958582aa0705042a95501980a0dac1bf8b9087930fec75942f185b20bc41e454c78712110ca6354eb85d60f12a06d40d2602479aa71cba906e22e4a9bac2d926e953865f78cb707be326a5f5d4e117d5356e6ad8bb4a98f0e24a638ba4a0df41bc5bc54e1aa8a0f7c1e88c9897d72ff45f58beca9bb0ba41e154d7843e241276fc3dd120b1fd448242f185220bc41e34d0dabf63432508ca111dbd53568c18552a9a70f446bb4a2d898628b2a68c0a7052d533e6058d1707be34caa63c3d1252d52ee1689370a0c7418c3f654b5abc6481aa57c3b705e9529e05484aea94728348fa4a4b949617a2a48c45d2922472aa4ec21f0839526e2a19496a4bb1dec92e47bd8fc61ef2a4bd5b704f209ac84c548f80aa5862a41cf5f08fe44d28ced19d23b151ee13a82691e3551d6a3a827704ea3d8aa3ad0eb04f23d1a839d07304ee09a484554699e0e09ac7fe54678ff2105a98acf6308ea3d62891d31508fa11cc89150a18d661a3434785209c9b1a3434790a094ef083c53b8e4d067d5186136907ea89b443c13c8f4e93c300cc4f05437a78a090a78fc27504d23c7a1fbc68d0d1e171c1fb5423848a0984927c0e5249d1bdea0f86f72495506ea33941aa83b150c30894dd08d1506e2a1936f08c5501640186af0e9e28ba2cec59d1d8950063ec87e30d65475634791d4a5734ae45d3838b17814fd62f78b4ca7db464c1cf42ef85d60bbc1cc53d7845a046a839d07304da43aa9e7c2d903de07c401c81a2a79b1ca48c9457f835615fa9e1cf6104f244ea9dcc20f015a46029d2c26d1f590efe1df813505f54e862079181004e086409a8366912f03b444b4d5b99520ddc6ad539b9ea246fe13c9114a31706ec8c5484da37e2132935c7f92ad935766558d5d19e50e16a66926b06fa0e145d9526ba7362bca407c03b101d05c60b8926aa7370e3c1c58b82a70705a48c6418d96de327c664818d19894e066618c9d19822db465d87f10bcd4dfeb0f8a2ea6af103410c533f8df2582a99ec7ff0d661f8c97851a184e6181c8d09348a66b17c45a652758fb650728c9c36523260d9a8f9c4cf23e549262f8802f24913efe8c0839e969b09cc5a64fbd865a50fa7dbcb6f19920e3464f4f979f7a3e5c7db92751f7d492613c9248896b02a40d584b4a66755ec1d05319899e51b298acf5908de3d7a468c39f242e441a283c4d90a0e2344672530f88ba009a338ce3f09b219c295cc38f0712365210bc65d0136136410b8e3ea46b0c9495c4d5d848e35727b7d235229211f47b7523588de48d297ec92f0a6a1352841c049008e420a97cc2d9004d4bd626c940311a2141a970d5dd2ad54b5640187590fd24b5296fc5fd08794b5e0538026a5ab200c3ac86e50fc2580295ccec52c724ce2959cb6316d20e045bb529d84c2097c2ea8e70a537183c396529788862d7a945c6c325f60cfa8e1c5f1238505e638f8178a50f2f0c5d38b51285a2ef282dc72906c5401682d9004a4df1ca41b3526b8a461542934c7830efe1d6a928c613141a398a830c7f70e8d0f2e1e5877f20c149161928331027548f63f387dd0eb941a6308925894e729cc834415582aa009a91ac4731f09340e44f8d02a4571dfc1e552178fc2485a912d61f0eb1485e3348728a3c31e14a4751db8c3e17a28eac68d0a42540a432c14710c9128625084e8a39f3fa439b8feca36f283412f518b844e07aa8c4c1851ea91ece3d687b2a2f31ca43f647938f261192883c36506ce0c941d050a1a9963c242e38398a13b1ff4b21509586ae08b410c5089951e0dcc562506f86e6322a836d24f04c9348e1ac87ec869346ac69141f383e60d22835c13b004d41a63bf85e8a0c74bf439385e8a0c31e0c2f44ed99db23c4c0c38f849dcb4d84772505ba46a3b9c0c38ef48f671ecc3f65005a46a3bb2800cfcf0e6a3f4a0c5c18b08cd1ca639487250bd12e563898b949ff31484a654ff78cc61fb27e1c5330ebd3ece3a687530fd93ebe24084751de13e9e97d917c9f2b1b443c34ed783123b5a78ccf191f2a450439c91349f2b1cdc39e91389e4b3e547928f629f2b3c9423991269e4b11c423f8f589e3343bc875873521cd3c5e16c87ff2bd21ee276cc1890306413276bc183206d3b0e2958f5c9d671bec754c7fd0f71398e13281a323020862730c211041607b272fc1e103b2086272dd595074119c633885069c8f43bc191901e85e30bc42f44d89ac3e482a609ce83073d2d360238607279d2a2e08b811104312a2602894c6950f48f47424915a04e4094810891520452a0e3fe87750f6d28de2c98a36950314bc2a84a7f852219a253dc1c30f36) (q (ReplayFast.packedGroup 6 0xafc146872923b5105e1fd8a04833f067c322941e833f06341c982cf0912067a137cb0509f236620cfd36d0416081cb01880524a6532cafd89852b820afc75182991d4d064e0c986b2831b4b1c407930b073e4ce4957852b2616203c16681150226046404086c7079a137417e832506620e7c217928f0fba13ac51d87ef07f60fb41a1807f02060da4032818d033e09bc20b85e711d6234441148ebab463292468c04f13fe425426493a48bcf459c82690d727e6243a20bc4170cde179c313882389923fa22f3cca919a6179c5bc4417a2ca189caee426f84de105c3378a00882f36fc5f393831c4509be8b38feb11d645720cfc0652702595441189ff043205848c092d7011e189c7f489d722c90636985880f059a0454089811901021b1c1e684dd05fa0c94198839f058610bc957928f0fba13ac51d87ef07f20fec1f68343091a01fc081836911a227fc10c90952302023c20b826f031a524c0cf8bdf139213245d74bdf8e6a28dc264826d1f6928de13690a6833f28dc39a826d212d063651d858700ca16640cf8bdf031a272433784f10992316cab68d7e939345ac8a589c921b92f7e0c68a379fca13248af426f8b0e16641378dbb19fe389c7128d8718c6388470a868b2ae215041d5426f946e09bc33784f11c3128de032818d8d52063220bc58700ca4e04b2a967d130216643408417117a22cc51b86270f6a275c7f28baf9fea3f7c4e48fc0946f35ec9a78dfc940336ec5f193831c4127fe0d594a693f728dc90344dd89ba4b1a4d9d18f004d137636383f909b9067e4d9855b0e222eac5d7819f173526ce6da8daf1b4a4a94617498199fa366a26ed30b073e203c99c9659101e1b1c192930b05860a641f683fb09ba0f3408a8e3b073e044c273808100fe0464166836900ca10bc4ff965527024ee410c81ab251e1fbc3ed8367048a26cc4fd8c2b175226046d049fb882e22e44418e5704f655546fe8e050d5210024d9ce0b1b36519caeb8e5689bb044c0408115059a4a3c3f787dd09ba4aba468c04f136628042ad89fa89bb139c1cf9339079a0da421784330b3227fc9dc88d1048a13745ef8db11b76156c5d84bdf97be33f42788dab0ab62eaa67ecba90ab636825efcd9b09e236924ffc065009e57744ff44dd882e22dc4aa88b5111e22f445988b91106019426e9655292609ec67e8e1f0bce1cd45f2940717bd387e7138e251c2a387c6314cfd9c12498467e44dd80ca577413d8e570d52382c0c68c4f1bfa59f47028bcd09ba599e0b485b6abbb599c9c04e0b9bee13c470546c78d8e4b1a96bcd7b1c0a36845e683d323191d663ac81410eb51b1e08c81132cfe020403f82d9101e1b1c1cf92d7067e29de29a92ae8d8f0b64b3b8027014e08641c98a770d8e5774298833eacff04541504da782b6369a6c1c8c311190636278818d0c4e316470c8dab1b06535ab3ecdef1bd2156c5e2567ba0163ff4818821720655856b0a8d19181a0f7c69f56798f0e3ecab3bd1ab29660cfab3ac6b913155856b0a8da307c230aab0ac3db2c2959ce6c58c34acdf10cc2f4566da82e45ba96bc35329664b5c10c566ba4ea441a758c7f11d6107a610781e8acd315cc150469589ce142c34a9446accf13c40c6566381b2282a632cc650a854d0620794b32681485e3f39216a4ef175493b565f804e52ce09894b293df28044d9838d13dd59567008d9f179656546fa564f8d1e187ab24d11d061a4322732c8051cc956f6390875896cb2d941b58b68ab6f56dcade5577a0560c2c8644c8187063202a7fd4ff2aed58ee7fb84acaaef2e1c1c48d18a6af04d4098935705e937266e49577197e1894660562b9fee12ca5c7cbcb1bea156c700436d87060df41b68b8eaaf3197c33192071c6d049e2cd8126a9ff0e0c1be8ba89fef197c7fb504baa22412a0c7c147031d504e32b8a869a8355e465f4c7798f613c463b4aeb9a8213fc2788aea9a832bc42798d40a56732e465f84f915994066b2085f128250e161c292b320320e34a7f5019a032329ab13d64320d9588627384e526a6082c10a87eaac33461c1cc5611a99620143af95fb2c860e627f1c4c909763f8ab05c5510aaa14ac3ed9288aaa316acaa8560989f613bc66355b78c5656dc6dd55bdab6e32928bcc40f22f12e661c483711731412e8f887ec9fcf3f9c0df904aa0df41bc6ad53bb87764eec17d4e458f360714b044e3d9c7a2dd4ade8ca49c7b391471e5607995633042ae8b6cac0317742eb864a8b8f171c91e4e399c7236faaffd353236109be82a916b04de4372afdc7e10fb21d623b1c7631cfd57cea0b89191cfd47263cb91c8abdb06fc53c476392321d8a9f9d3f3061d27162ef89c4990f2dbc6438373193d57a65b383d316f132161ef8d6a90fb21f4642548f804a020ca4785e8abbb08cc09c93bd051e009a448c89118c618ac5fc55cda89213aa6e4ccab1b92189c6e355bd871a336a1afc2e306bd4ae695c95bcab6f18a43128ca6ab47333c2f38b74ab3f31343138c4eab3b0b8c1e387e1232556563fc85e6ab1733045b6855b1975562639492d2ab0f38146d083df189d55ee54e8b290ab62c8a929c01724a555d6aba831d060a406aabad0cd061640eaab5c2e3078907a610481e8945f200c51749e58bda2792760c4771d81179e1c685e68b6f087c2db483388ea20ca6d3c2d91b4d) (ReplayFast.packedGroup 6 0x514c3c9528990024a22a0dcec528355646221855d130955f61de84649afb082c2e143c7a4d20f1a1eac3d51af955c62c68d90aad72fec05b8ad6aaab0c9c48c5225900a4892a68c1ef24825342852c0c901ab0354013434d848a03941a6426786a2099a687cd0f1a2e0f44605506389ce139407e95909bef4fe46f54d0d8ab237da642cabd0a02318a5abc55d0aae2d5a4c5c55d0aae2a823d3cd0d21490f663d3906307b232122e7c5cf13150f661d183d90f4d55266c98de507be3102852c31f1dff3e4413590a49a1b0c7c613c27904da3c9a603c26d1dfd28466868c07184e2842686cc271a1a301a6becc5107ae30721eac3e107aa35f234fc69f0fd9390e07c8e4298370e5c16743cf879e306aa71d30907413a76a718e9c83bf4dbc1cf41d783be075c10c550b9a5e2b9c27f8d268d3f493c34f547f89f613f456a50938fee51fc8304f739ee609ac8494dfb8bee4eb4121456d87a615b2131d17f04c645e26f5d18106cd2c966f58dfb09f22c92a69d50b29794d769ae8cdc95ef2e440368af6a0c7534c6cb49af8e5226ba744c7db20c534467448d10943b0ba450e50638fc21f9c8314d1184c246dc1df924e981b34fc60683d91a21546e904818c9217242c9455503a4e60632a80c8b107c953a61cb818c8fd31f843f387e920c54d5e9ab82f6a73b4d4c8bf8e82a71b0e440c6511987162d725eac7832ad5281e5ea8dab071e4e322c2c5930b090c6e39c873d1fe90c0e503831b06064052503d03f0602433a3bac7750f7102960528a0688cb04bca2a446388c61194800c5dd27f538b61738e249aab4e747164c058e3a40021b7cc052a022e9c1b78d54a1430b3401290a08f33446488f8799222d535e1de91daa99f200c1668025145e5152844d0891591531632b89d8a947078c96746fb8df6533aa4acac915560f7c56c4193859a00943ff8192a77308549dc430986120c848095493858a150aa47d3db29d93c264018f090d6552262d495e6a89b035406492d2a7e70b3401287752b8d4f16af48b68a76f322421e4caf996a2dac2ad8cae892741a42f484932a0527662fa89d904854e967ab83231e094e769ce83892a914e7654c838b154d4bb69768ed8a71b2f545d55383951a2a64551942d15514e064c2838f08854bb62649004a5af0a448614c7186764edc1a0434d82a21f020fcc0e10699016e23481f900b6127c2744b658cae4cc21b6c36d16ca31c2963d5ef03f14b062648f84a52f0d045c64d8ba78a08fa221c443252e2ed41e88ba4930b362c4c252a5a1fe1cd4881506f8a664c226adc5332c052e666ad8b9920dd49665e5924b953a13e45e251eb959632b427c8cb2a3b719943c351c1a49e528a079c22d01e5463e40492c09b5f16a43df4d6f9ade36ba0b1c23302c5461e32b8d6ca2bf457c7764295852a0afa8afc2791fa545762a1907aa1bb13ac07e92bea14f1aa41525097a8de17a278fcf1f2af9425639483649d071a74741505babd6590a800c71f08d12e06a26827717013a0e07f82be9c5b2a3c56b838d1591389639483609c4753e49234e1f977e189c5e04d058a86122a376c5f90c911b9e3ad86610cca46ea2e5cc650915057637685cb0dcd05560ae8154990340047eb4b8184ea3e0a5b2cc8116c90dde3e695a886db0db41bb8b8306e22e021bbc38906ee3412506ca0d257d386e8e5917f0a9e154430d94949c17200cb2141759c36097c2a1826102ea49626fecf510f2a3d526d7d0e7063e444a6bdd4b305f12f7ea2484e493932fac61189c90c4e26124ffd26907892616b398d7107b236fa37dcbdf1b2e0f84614418d831a103c1cc839f0e020634207839f14764e721e4c6fb2bf60f22384c7530d8659e20cfcde91bde2f142258d98831b063404581190226045416189ff073e0e840cf943b06521c24407803b0a66475c67882a1130a1352521cdcb1b1a0f7c61c41b39b2a189c6c9419f93fe0e841cf818d0116046408994892ba6067c01c83271c5a4c4482d419f93fe0e841cf818d0116046408995db2912574c0cf8a43067e0fe401d802719e2416c90287db036616649444a4393fe0e841cf819f031a022c161811902260454aed9489064a0a8473f82970bae475ca7484d50b36290a67ecd7d1b460f446284bdf87ba0f6c6224bafa8ca0d9a521c3530432290c0d94a7987be535a4ffc18d2616022a26ed38d238234ca0c6c4dd059a06344ff839f07420ca451d803b24ea461c0414a058076020a500c1c114f127fe16680250eaa1d343a9803b0bfa020c359924b1c9a1b248c344dd831a359426e49c997d6308c3138d8a930b0b643b180ab0a161f9c82d4823a26e1aa489a46f3a25e28b47ed44dd831a203c01286ff059e1bcc1cf882305660ac451d803b0bfa13747df8e829047009437f9253059e0e84194839f0076020c7df80fb00aa4bb2379c74d007617f404188230de61b24b0c48238106015492980fb0eaa009491d8fb3057e1994a47418d831a0e842449610831b12240c645e7864a0a820cfc3ed298906362f3819f031a208c4c280370dfe20242de927d23d526161cf92750dfe009401d8083230201548c9966b0542546c475c8090d65234635991b52a21208e16285e78912179a363d57b2cfa13e45c745e7901e0634167819f073e494c37f80250076020c8c080fb00aa3a0c21984dda476))) (q (ReplayFast.packedGroup 6 0x1abc4d15693a57e007400985430c2609841188097012a434c85582990ec60f3c167839513450f3e357840c81a302bc118806505860b2424c92bf0a86434486c84772d26025c04a90d321560a6473f95f3219e1d8c06881bb078e0f3ab49c01d0086004c08180af005e02fc41b80452d2601dc1138185133e4072b23c2a305625a522e9c10b2426174cb235695a8e642aa9fac10b27e9583623e90d8a89b438486790ab0542180425b95370f36134c86d532f899e46e2184c30907c20f7c639430997d20f745f6430786120c1c817517ba89a45ec1b2530f84520b3a928c2c5052d148e3a48523261d264614d8990a12f1f6c9974ea985b23aa2759c2b724a11ebe16c960d1d651ea63d787a90d86425aad3c7f90e8152ae0378acc9b1717d46c5542b8bf62652980d3b3260226a20fec1fd020a0732847cf431e7a1e5c7a25067a11e0c348334e718bb21754a154469859a009435885fb090618440a085e91fee152c234805b1ce126d621689b4838f52ac0e34a4d949a2c0a0bcd64302f114de29b9308a7cb0e2420e49038446156c388838d27c911560b485592b4d071e22a8903038e13aaa55c4550fba1f9ca5556939476196242ec85d09d55a463809598ad1f1b242f4440b8816103c4b154ffa9fe32745b6837f18e93aa6b068ea8aaab195c1435513867a2662a83d23d29c94f3e164818ca7830dfc8c6413fa7824aea048c13f012134261fc93ce847b17dc11e437386e60dfc68454c38fea1e8a3dec7dd0f790de62cc851f06f2170c3f094c29aa700bc6a9541b866255528a3cdc7162613e46e0410180a2040284cd0992a26451a62fc55918bd45366228157187130c6618950686b30d641304f71a29a11d42408f70a29b453423b8f90987f18a471341ef8a86506a0ebc0412d15055e2c78589187d054611381ef02a2055c0eb568da42e0d9a9afcb5107be2e9a7f3d68d26be3f9ab46d0371fb20704899568b8bf610f27cec4bb1f3954ce26987bea9af14ac2a94ddf988636546ef942d1bcd50d66c98c411bba50b46f253f58d522d329abc35126ad3eb67d682411de94dd67bc94351e6d4a6e6218c3d0ab62d42926c02d27e9303697d94d70fd90f561ea8c0ca1331814305909883cb3bac2648f4283af07949ba81d69d771f2c3a04d0f8bea4a84a6d43cf8df64934687953307b60f3a1e0c3552535029e0538ebb0cca0f02448c89117de310c3138c40ad1308c403080268a0f1aa4283539b84f23c4a992d32527355a1e7e9911b145a43fa691c2b91a4504d63648134ad0b13c46de5533aa6630a2b41c305063e3d12a53c683160115ee2bd94a6aa330ecc15f8e832a315a062fb951cacff31042c78de4836756dc0d95679897633927f1c21929663f8a34ac0f50d294c5698a848108ee449ab3bcacd15aa19bc56c5673927a0d5448c566d8d623fda57ccaf92cda2b825cac711172959b61238ad6a9ab3c844c484cb2b594b3e2d191fa947f056c96745238042148ca6a41f3a67207ca179c2f3147d59ae0ea815ea897512c5a756558b1e2922b0cc3f507f20e82946c7f10f3920660d1906a826f1fc409b410f844a4a3408743c387864fe440c53f184c2570c91093f082a7054c3e056179e0e09e481d5545888601b45575535a44e44c27ffcfff04d63c2a9ddc53326554dfe29a9602a64b09d413b8f88a5af115cae64ee58a6a4caa03dc831001601ea319c5f12a6a18ca4f6c63f1dc9084e10989ec91fb1e5c47e467b8b1a19ea2c8c6010b213f8e05393ba93cb13147f147278992279207ec0fd26490aee02c82ba88b71c9c22d49f9900a27e214ac78325ad03de07b829494db00941668a6c8e7f1fc439f525184624942731c2311cc5160e2c985829dcb200c9bf49ed840e27b247ec5f311f904de2ad81368cf7088c33d40e7843e039a5efc3691dc9139e5ef84e705da390a250d4f909415216634948522e51c5e173872906ca48ec38b54f988b210329bec7dd26f947be7e381c503863e6250ec2eb14393e3600a8f8c82b305648f74fc7a03e43a40e08fc6a4874ee41b14e478aaa14a217ad66d1d0504d617b82f5026a490a636c5df0e4a53e23e0c24501ca1f02634d5152a8a391a3f4c7db0fd12d865b08c6d071a31a2af7c2891829545618b8311063240fa181c3032a294a9695290faaa5745cc9fc8a111e322bca68ad047097a3e92520cd1514812c063139092957f14d4984445b88b6153a557d52b155e2c041e88abea90757bca4156119efa012c77a4d7d89ca139c3ee8d7caabb557427f84f31c2d56a627f84f31c2e315c1ef8da8aabb380c27c8df084df09bc6cf5553802e0104aa95507aa0e30aa618d5a9186230da925d55d249557be23d847d1ec557a615b8366abcf115c34c84e49483290481b50178d7e405c51255dd9cc2036a293c0552c2d12ce010813b0a4e12ca831d16f0a86418aaedcab3188213e461d55d38a1e0eaaae3cb390ab6571c27f84f31c29571e5a184f116652ce659c84ff09e6382259ccb3909e22cb2ad4c58b0b1e36e2ad1d5a30a56287aad1c54f0aa21f6ca544c318b1230c215dc2bb04bd5646ac883d8876b0ed41ff4085802e02121f4c4fb09de13f459842f187d20bc29d6caf31a6e156c5c344b5842213ac25a440d9c8613aa179c40d05e512860138e43094108f69d6823c8b2300949ed85908f27) (q (ReplayFast.packedGroup 6 0x167c4b6897911524e3c45f870d08360d840fa92da8b3f20a412a8389059a38f41e98119254e51dc5ae95990a23163c73442559052258c1c2808106d21c6c03f865b004e54c430f825519be325c1618ca7059a38f43f98b7704460f4c20d88b511520da44b1917519a216e41c2811502322d84341938f0e1a0d84168813f1d362fec66b84498b3e342212ac08106d220a44b183850e3601fc32d80270c3e45d41668e3d022a046408987f7139e2da46508ca90b721c44161953116c2323420486830eda4e3c494894712da23e49b594bd04aa27bc3568beb0e6e34242c3928c84ab10fc34184090b721f5c44989f112c60d0c336866b0cde5664a388c9f112e1944224825504fa21fc51389230a22328a4f7c76d0fee4e3c4a3896d0d5a1cdc3cf49cf859a20a471e87f701020da44b183850e3601fc32d80270c3e45d41c68b710b721c4441bcb79070a0b3471e8963022a0464161953116c24f145b38683271e22d44b68eb5169234242d785871cd2566232dc04f13dd187e41483850c3e0fec16c461f90520e144b183690c3e178c2ec8e2c8c3f20a430f8115070a0fec150461f81020da44148963070a1c6c03f80270cb628ec1fd8293101e20dc30f966e906f4ff439440f78bd248ec07b4829810201fc76742e785ce31b2406d44306d91ebe16695991c7a13c45038cc88cf300240218285054647d20bcc7e70fc21f6c009801702f1153e3f087db249e0d621eac7db06aa0bca1dfc55d1f05046e1048215018e046a1a6c7af07910d2603982230ff618a4aec93e483b7076c4808cfc849709f415041db83b6549c61541db87be33320e9cd971b223ac461441019d12153a03ad3b9242e0d9201cc67715160d4492383bf05720b1c903839e800301d486f803920e209b430380011e8a2154870887323224f52000c07521be000423d90d88003438412580331f8a00d480e80010052074c012803920e201d486f860704da17c474b86a90c6224b4461918523460a8c74890d11c7e114486984d70146133c3e981011416076c1a4424b80ea437c01c907104da181c2f88f2f00ea273c86f41d383a601d486f824b21a200e4838826d022a3f14a3c90e083a701d486f8f4508fe074a125c07521be092c23f880f1e89092e40781d3820600e4838807521be3d140238a1481a31844241864a80eb01d40e980d121a101d6020807483a700e48388a3b1e8a011c135802f00ea11cc86c81d300f220a446188cd0a6243520e9c07514763d140858fc50a6a436c01c907104d600bc87085f505360a7c11f90ab219e21d432b879b23ca131433c40d1890617ec1a64075a03a00e483881d301a2434c51d8f4504d6011c2fd8483049646e47e2810b097a01d2125c4830bf6434c1258fc5007e0d369db8dd6849712dc01c9071008e09ac085807481a3034412584b703a6407401c907104d617ec241932f099a3f1487090db021629d2125c1d3007241c49d88f4504d6011c2fd8483265e3f1408590e10bea5834a8e4075885600d404b8a57106a20dc41e880d008a21e403a41d383a6434451d8f4508e600e4838804d203a4364125804510e60d342fa90e0869b07dc80e41d3807241c413580d194763d1201cc34d1b16437c162942b1b16437c1a682c521c200e47a280d11f8a0a7c86782b10462074c4d189ff1d52580c29a84d3067e4a9c1ea41d3a1c200e47a280d11f8a0a7c01785f5096e074c8cf887104863af429a84c521b5074e2368d8b21be184c1a682c50586438401c8f4501a23f1415890ab0cae17d415c82a304623a5c4a6828521a6002404781d3203a4c8486585fb1346120c9a989fa83a700f4b2281db03a63aca718c4d92cf103466c590df069a0ac485582a30992484417e80d09b1700e47a28279005e0d3415890ab05460b14160885510e243848cf86572c8e0a0c7e2829f219e1aa465283d31b1500e6870834d0586015415890ab054638c48658083006e00e47e2901d062e4842718c34d05820632418d473233e24e4393434d869a437c4e7883093c700ec04449cf8d524382418c34d21be20c47a284790a864342418c34d21be20c486582770be24b0ca1c85ff1f8a4f4443991910c5e1cf486c4831869a437c2a190d108f23d1402a818d0592281223cc5f104f2215423c89ce8d8317c44e781f6869b1b0417e88311f8a43842fa89e31e8a00bc95f8613053e0a6c121833b067e21d4a2d834d23ca513416689a28d8320c47e290e10bea150c86892bf00b20174021801313c63d14309826104621b044d189e31e8a150c86882310c26098495f80130086017402c88311f8a43842fa86c105960e841c290ca8d833a5c707839521b211dc14f90cf1c620b3c35794b50d82501426e4e319d2e040c5458213203a3af4adc483193c63d1441880d109924382418d0e105fa150c86889e31e8a184c93f883128b621e441e85f513c63d140178543257e007400982312426158c85590d30532268c1e7876290630bf493f8879106200bc86582751d81034601790e11c62150c06890d1219609d4a6d887910623b0676090d89c63438415182b1246242aa068c0d121c217d4b499695083e0a6416790ab0d4238c48ec5695815e0a842a190d1257e007400980d121c208c4b4a82cf0d420f3c3b1810b08e64bd486956958c2609841ac8e97072a108c2128a0d014e) (ReplayFast.packedGroup 6 0x17b401994db28f2158c878435b846a3f4c7e48e491faa3ea435494b30ce2009c0558fca85f308d4a2b8edb2966009c04780ab13ba00cc05f8835107e230c4a182f920fa43d471f90fe85f309b473d907684ab00cc1369018847331a45794075835602b408a8a3b059a11b403a82370992131476d8fd31fa21aa4299875f1902336a11bd11b1faa41fca309111098e17c49e8911710e614cc8c893612c8102a626484c51fa63f247e78fd71fa220cc2958fcc80eb02b408a823503560464089807f010228ec081825505fa0a841e682c9085e02a4a2b8edb2966009c0478075043205841ad8363216641f487a911b0cae10a43058239046e2a1c05f83a3106a353417c43638d5251821adc2fd00fe020403282cd1b3e2f2c9e081f31d9e2e3a054c2cd020632fc05486a91faa00cc2f8949f216a505485640a9a1663f4cab3911a80eb08d4a8780a92916176403a4255822a0a840818a3b022a02b40d58081046a01fc089811907de52cc013808f08da0d6c12a836306550fbe0728ea11c92577c746432b825e0cac1f7933a86c702b408a823503560464089807f010228ec081846d081e4d04013808f06b6095419592a722890d6e88d89e11fa9095612a89d71fa5095635489e11f9206b676d86c11f3106ae05681150232044c03f80811476040c236939305864e4496185430c3606b412a82fd26ca023c1ad81ab25c25a1c4f08fc91f723f542838fca86b7046412a8d65067a14d42df425584aa06b408c811505864b0c30d85df0bba150c9c8882900fe563c9c98231022602041ad9243096a0d8c93b87ab0f6247021b1c119022a0b0c9c892c30bba020403f81132726177c1ad85432b1e08c430d81ad248612d412a836305920464089928f254e1f648a2951286c70b0c961861b00fe4e4c12a958f0f664a221adc231296606ac4d98d7a84ab045415081ad82320b0c96193912726044c03f80810532209410c835b035a07d619c8539067506b60d681190b8906b608c82c3272208c40408113272601fc9618825043246041ad8299059220a451d880124ee4a9ca9541ab846252cc1ad8ee1004d02b616481150232044c03f80811052258c1c2865b03ea09140d68255015a06ac1c78363140e0b0c677854324c2225499c8db302d20b9c61a81a328490b9e10d94fa8357095416688291c7a02b45d98627017a1fdc4df808100fe044c08c81f5035a1014122865b070a258c1b482c305ce2dec96185430d0617542ff92d7140e4ce49308bad111e224c38889470fae1ab43b687710ede17d427888ee815b0954040807f0226046408a88290cb60e144b1840b07160e240d58b5d034608648c084a1015a11243358be089430a649ac44498ace20a408c807f04aa0e2c1c481ab16ba0e1408a81f506c60b0c68485af2a750d8e089807f03ea563c1a284ea835720a4040807f02320da44b1838503564d943ed85c483570b344148e3d010201fc0898119022a07d40d68eb5117a22cc45a83d1043e066412a838b07120da42058963070a196c2248bdd0b721fec1d1840506c62f849368161040a06ac15883a9015658845bf80ed140d06ae0d5838b144e167c0564363915216e420289630ee63a6c96482d104fa0d8c9dc848d255a24045f3436392c6102c1b4821906c602a43869063124a1a0450344498e56474c0bb936505a20864936819503462f842508b5c84ab020403f8113023220a40d6865b070a0b3471e896308160da412a8b6908922dc439591d302ee4d94168821924da06540d18b73169212863b983d11d6a4d441d64449858620a412a8b770e2216e41668e3d0fee2da4040807f022604640fa81ad048a196c1c2896306d20b9c5b092c30baa186c96b936516de20dc93085b1111e2d2445a8eb484ab020403f8113023220a40fa81ad048a196c1c282cd1c7a258c205836904aa329c3fb82c305ce2d8496185430baa177430d92d7193e4ce46508711112e1d943b6869f100232a212ac08100fe044c08c8829035a196c1668e3d12c60da41c68223089206540d581a319ae2fec3b983d11d6a22d445483ad05a2474c668816904a91126111838d02260464414840b0432058412ac2cd105238f43fd808100fe044c08c81f5035a091432d838512c60da416182e716c24b0c2ea92d71992498444a888f1c5222d40cc841b17f60f4c2d88cde835b09540d68c97191a0e345b341ad8cb60e144b1840b035a0864a98918084ab196c1c28963081611241718255004e46ac09981a90f0109561c2953112c507d6414865b070a258c1b4807f01021c6c013953104aa07d4224c44907120e3c6b8444997460e2c5cd41f584aa02041b4882912c60e1438d807f0cb6009c30f9175059a38f408c840503ea1fdc313838f0716474405e8bad0eda1c442248925128e1ab4337887e88930e2c1c7867d0d021a0c5038b7b22de128425482f483eb095430f88291c720b0c4148963070a02041b4871b00fe196c01395310c3e045408c81f5079a369c4c241f5859a20a471e81f519de1a0c1c2807f022a046422487af10ff51dcacc47af9cd2161c2c78d09186919ae513859f89521eba224c36912c645d46d985b9059a38f43f98385022a04644b688a9271e1c341b082d126e23a6c61a84491b6d07d63b682cd105238f43f9825506d2258c8ba83892a420f4c5ee86830b72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10e1ac905900863c5416686a1079640442248fa5005629a411f887910ea20f48f2940f0992042c0da85c90f120b2c14c9495207d112625083cba0b2195c1ac80431e2a1a841e58fa509924cc21e5c35920b2195c0218f150d424cc425b84bb096a411a1acc0431e2a0d641e3c275205d0d661ac905700860e5678a801104d6401a1acc04304f23c52021c39506b228ec82b83c700aa401c02b904100861a8482c845104da17c453e892d126e24c4461887b23ca247c9e891e70cea135c7d290470ca647ca1cac3c700ae4104350846d072a413c29f932b0a5641221e3c2cd14090d661ac84751f490e5651d90570c0a17c4021805508a6401c461826d125a29f21acc4b720b20b34736899300a2014c3008e5f098a414a008c011058a0f2a008d0590c2609841a88001257e006c224903f06b20e5400883c7074a175c14b901086b31124309826106a200041a192bf003a150c1ac8677046228ec78a8e6d0d5e1ac49118ebd005e17d4121887111320b7482481410bf6164c723444994763c5414f82991f4a40442fa85d30992042c909949f0a8a20d21e5ce6d05720ac48088395074616bc00083a5207e41641518a3b1e2a0a7c9188fa4872b416422485fb00230f1c5348a3b1e2a4afc02185432082184c13086490c960e54236904f059e040ca8e8a3b1e2a00447d2859f0302404473f9046878f29a451d8f150c2609841a892bf0086150c82082310b721f8c2fd86490c963564236904f059e040ca8e801103760f2c14c83c68b7339b42fd860a889328ec78a8e6d05460ac415c85b92022195c2e98fa5005e29a4141919f10e2090c17e860b1ce21122305c613046219243259269240d174e51d92331e2916e6158901105720a8c73685af0b723e94158901114763c5491990588b7328ec78a802f053e3af482c8a690cae090c90782828b5f0d4435d9409003a3a8c3ab86b124c5167e51d8f15246613240859213246220d41518545a33e0e8c04a8a3b1e2a00ac32b826b13ae401c17e861304ce00042a1867905aa410421489348a0f59b4abc44a9887e18840d6848b200e013401d834780aa020a129c8df0a05060632a81811e2a28ec82b8e3528210606019810b145100462368a690a8a415c135900700221914165829f1cb50046135900708da29a42a29057009210a40178e6d053612a480885070ca6178cabc8181208e090c04d84d912d60bf424b83a325ca236400082d500210606236905914d2151482b8879209e21d48f2883d10e2469413590071cda09f49098fa50a0e476435084a92af238c4823409988da41645348049085200bc1b48e6f1cd62054135860b134a08fc1298221068e21c4070829b2022195c0c08099264d15161b48279009200bc6a9823f2a3a1f2423c822110e21fdc9d5965083030124017836914d241642368d53047e5474110887110e6230c8c8818120ae4f243e493950d4e4eaa0c0ca69005e416411f887523ca012432b842910e20264461846d2a3a354c0c082211cde39ac2e981071f4a141c99889a90d561a8c27c829f089e40fc2a2878d23bd141e534905908da12dc26284bb20a6411c25a85068a2f062413a8d528a0f14ac82480a3007e28ec78a80491cda55e4a4091c709ae159c2d185090fa62044094826b000200e480344b5814600fc1668a6f01b512a64d186130462190c3ab84a904c2516c1a88395059e0a7c067903f0eea27fc50844a984621d6c35a87570c86587c51d8f15005e184c8088e6d0572481c3ac92fb0b26412400081290952133c8e344a9a092413c78a904718ca026c28b904089430a6c808449b8be21aa426491af1ad911d6264905888a311d48274449853e3af2205c47f0be200bc1398047142a102c717440fa00e09cc3039059285e4f52205c87309fe3b721f7c2ff00010d8e085847d2a39039612280e50c02016402e8e5e86b72ca454e8b0508962c8a12ac211041607aa11bd1a51186012426c89e908a108361d98e832bee54620d5d2631c6e3892099c8030eb904b63ef820d0b89044e3cc90ef21d21e5487640ad9b9636341ee8d2681570ad4ae840a9825a59aa040cf57061a3cea026d3cf009901fe63b8c7480eb00cc742404d835602b408a81191476203c02690f7222241fc7ea911b08da277411b85f104aa4f443978871118620ac29e94772b1501364078075035602b408a8119022601fc0408a3b08da02a402690c920ca06b4862404d815213240818133085202ac04a804d20fa1aa42f6860513c200cc17c82d72825013604a8429009a00cc4eb8a4705aa504a099d0f520ea1aa42f6860704da39dca6d40ab82060d6c072907d20ba41ec354823325ea41dc0558027235604cc7fd9079061629121adc103035a42cc887823306b60c34abb853922390d6e75089d724fe023c4388027118604cc4669108835b09b4a3c40a982063f240d684c51fa214cc05441ad9fa617b43548fa91c9219c47e5946323b23ee411980ab004e46ac0d642f98cae288c8ec4075901e02b408a8119022601fc040807507de4b8403a81ab015a045408c811300fe020451d810308da0d6c089811907de045451d810306c641f487a911b21fe38fc17c849a86c7044c08c83ef02060d8c87b907f220238fc26c88c711c214121b1c11302320fbc08a8a3b02060be41b143ef846a3a04055965e86c7) (ReplayFast.packedGroup 6 0x12cc81942ada07a51e4156451788f640f413b873d28f23e6c28b903d04ee4b6449891e50c0a1aa42fa91d90c661314a8a85332071145e14d900a855b0a6c7cd42718496407c13a8ed7151d092e166824b207609c4068c5fb01a109c6125903b14763c1c81e85f5059a040c818827128563ff440a8477206d09c6125903b14763c1c818804904e20b0c7cd903d0bea0b34081846d102a54747fe82750c26268c923901f0e5e0d448f490151d7a59d40084271825a092c81d8a3b1e0e00bc81e85f50bf60b3408180cd01a610f481b846d090620548188ffd0092184c4d185170e5e407c01c91e9202a217c008424b855a3c1c01d8271055a3c1c026903d0d520b34407824b196509c602682c919e206347fe8271203d0ab681e86a9055a17b4081847f0d5a3e6c161802b169a3ff42a18eab20611ab6032903d0d52188416680d32c2e32fa156d03d055a13247cd42ada07a188415682c3022a150cb0b8f07206200bca0a42ad9ffa04542058f06849711c481842018826237c10083890611080646f8223059a338c3fd84130586558c1848bff117222ec341896112960804b0a84fb0df64c2c579862709e21ab43378d432c36071c6a3420188260b3467188df04460c241618bff2ac622e442b88b5111e080421786fa8403034c34183cd119e01cc0c8820104960ab246fcb8d07be2d2a467c55d26162bca453c76d0fea229c1b48904914f4e2c524896d027a22a4a5d833c8b3f1a442cf9200839b16343b5819b043e22f445b886311662554a0c81cd255615c4a61923f0246249a44ac0330bea4c023bac7750f3d1e063c0957e90db3044a28407b864601ea215c4c913b1025e215809710d9128625094f528950b5654382d5148d1b8e4538a0c8c4724fc4a289390bde1adc4da86230dc520e63098e22905f4aa47fd482d8ff652723c8c1f31d390e9e44a903d1f46071482840bb83823e2a03bcb4b17d201b4556400b874e01dc004800b0f2202ea1d3c82f105a233c41c83a702952366b16807100e62a72457c4070e2622ba46bc2cd16e923363ca84c51c0522967b084cd1eb5225644a81c3037e3fc244acfdd038244f243fd35d196d21667af8f870f2e3e12425c21f27c520de3cb85f311ad20ce026808290532b2c2798cac90234e2455947df8a564caa3ebd19f11321ae476847c98be64f9c37547c38852274a3d7c4cd2be51e661ab91b68f0358246a047758f863aea3b8d25526391d664a289708e4b132438dc4c51fde1c6c2628fef0e4a1dc47d08759121d1dc626285351fdd001600282428eb317d41278fe88e4b14cc7fa471b8a563f9238bc32d01d51246300808280f700d42488d0b00f621e2355c5f50d551b560f98a2a8d4f12ec35346ab849e243a353c4c522ae1a9c29a90428d4f1a9c8a845758aea1302353c035097613148ab853322b20c8c2f98243049e14ac8a7424f90ee251443c803506461adc12791c48d3f0a7c99e469994ba3e9a07bc02301ed02ae33080aa8ce3088c9f2466b8e4a1b522d7c01f0b5d196e2658e4484270844109437588ee0dd21eac7e707a9187e02c8e9881f303e4b0741a98352537230cca852b39182e11a87168ba708d450e44e7846a139a131c23104c516ee16c8df680b7184402d45b98826531a2d7c01329f10ebe1c183ae8b3f1844963457f85b21dd22a8c275237d15160d887852185149627f84f31ba112d601989d889531fdc3f98de68943086c10e821f153111e623c90f508e63d4a23cc47108fe3d2223ad47b2b7d0c261848ca918fe0f6c5fe4467a3de3f1c7e881bf2051114e11993791cfe15fa1e3c5530aa2186423341b784460f6c42c8a02823f047c42581b6872b1aa499840438d3213a4105921d22de010a04cc0990ff61fd470140999b3e1fcc6d1406187e6486a021d2372ce100461e3839500c228ec78a804309064104024904f0022401c04c8a6906c63e921e3c39500c228ec78a804309064104024904f08da40bc0c48a691aa50e560308a3b1e2a0f1c0308a3b07290116017823f102a21c427c8d828087018402280431912193a022c06114763c54022847d209d01e62928964808b018451d8f1500f2010c02280472856401a03cc06114763c542fd804304d62654803404580c228ec78a946d1f4a042c8b68079008a21cca6d9058830315a425f85ba80c3114c0308f150076415c82c86a903020224823804300ae2a2445290408303415c0c08fa508a64164267932f0bae413c8e386a9008611ec6e384c50b32414a229c1811f4a415c0308f1508da1214026904120b2103c8238451a54e1f4a224c6cf23f5103e35484d9097639ec129893a8303018478a8449208e103c242904103024162207d059015e112468a90470066415c2f886a90ac650347178103081d112682b804320b21324354845120a6133422984491b8d114e82b80611e2a114c82c4451a0ae018478a803b08a209b480380550112114e24284a92081114682b86a9098e17c4a6d8d6d10e617348c88631089311ec827440f80c23c5482b826d0a4e401a030d05920ae01847d283cb84f22154439919108fe126a030d05700c21aa482c4061a0ae112482083cb007e39b414d90592022195c20782792662187403084bb098a411c82980a30fa607842a182b71cc50f2e16183ca889311e482b43cb8a86103a1acc4c32819)) (q (ReplayFast.packedGroup 6 0x48c0a440bd817a22ba501c0bd23bd1cfe05e873e93ff02f49c74827817a209a434c0bd10d1081605e8204903f02f440f4867817a219a4bdc0bd12f524ae05e892a925302f44944925817a24923d8c7b10f56102a4fdc4dd27321bea4d3c35128451a662fc86990bd10de601789a6857b0de43ed87d9057927c631a864c92af0c744ab49ef822a1642127c5f7049d27ae402884293d3140458249e1a412293a4e9cbc30712365a4a7c795129d273e7aa84c91dd92086a008820937f06941f581ec91eb0a7c73046f78fc63afc2744149806a052412146ef8c8a1bbc37b47c5844605a422a855910a6215c47a88b90f8a15224dac40b0ef2237a4d9c7f326d1244e3fc8913109506f63aa85fb13661ffcab286af2c6a19343d484d50c1e18d40de87ab2cd126ce3aa864e935317d4950823e934b2d5c94d499395e62d8c639890318f125e68f28e7a908f211c008830b0001211e186884692e324e44a1919f10f651cc85988551e5502ee78980bb1df525b60cc83ac92d7317c5ae46d186a21b424a5c94b1db515ee108857b288e178cae6496584d209dc851494b84d209dc7d84799956a311c27c8c4c825b04b43cc4507825a141a01cc12d00711ea609687a8820304b40804151825a05424a3c12d181924d60968d22924f04b49f84793825a1e4a485c12d1215124e09684928e1304b43844163825a058a491c12d2c55241609694b291df04b482548e1825a3fda46fc12d2c75233e0969626917704b4a5a488d825a4a2a3d9c12d0f65062e096818a904b04b483647ed825a3eca3f5c12d236d1f860968d888f7704b4545477f825a2e2a3bdc12d2c991cde09696328dcf04b48a246cd825a3b8a361c12d1d451ab60969454828304b40a04699825a1b0a34bc12d28a518d6096946e8c6704b49114617825a1b322e3c12d25f5147e09692048a2f04b49034469825a482a232c12d2375102e09687ec843304b410c4263a89e098a15ed34b0a3e5712153c12d057a0a9a119c12d04661b9a17fc2ff062e406a1eac3190021029609680a5052d0ef61118eae87771a5c2e3439bab12258a0d9c1b32b6e326a1b9c7e114e50dae37f954685df04bc19383d506d611a43ab823305320a6c205839b0cc202ac30680410eb60dcc177820902be14d4a6842ef825a198417783bb1fc50bbe0968327040e108c16782ef297e3e3414b439b825a1d5c193920708ca1dec1cd43bb86a60d44a5c87ea873704b4193812f07aa1a64232967318190dae0968327025e0f5411984b306d60d4c1cd840b0a2e271471b8c15077a0eec3f6821906e65742293cefd04d63ed228bc12d0d5e55f4911439b864e12643588425138a57bc167436b864e0dac212839a8967108c1d04469825a1abca67440b825a0a2415a846486e70104721436ba2fa1a6435789c486c70e34a9442e1843e2ea2156cb8706d62e4a115c3731c9d035611585ab24be4c1c06a81f0854b140427a8b2084e3308c55784ff03b5068e0d18c18849710bc32741d9860a47b209dc69126a64372023c13b207617ec0ec803f008e092c9db9266849710bc09d903b04e2011c81e9033097612247839063090640c426c824b19722c840368bc484e307641258450808f04ec81d81d9207a17d47fe8a3b1e0e51a4017804704e24c6430a846d20620a6c8058657047e547402288712662230c279888c84e304ec81d81d9207a40cc25d827108da120c14d967a84e340cc09d903b0bf607644db9039207a12ec32a8ffd14763c1c023802f28d217d411f933110e221d48d291e51d161e54008852f206e40d423e87bb09f254720ecc13b20763e6c0ec8a3b1e0d0766096813b2076019481e81d929b651a413a901f0cee09c481884830c6a375c0688617076611a47664271821640f40ec94db04ea407c032946924fe00cc09d903b0bf60a948058271145240ca138c61304e2495a152c0490852042c81e84c903b2536c13a901f24fe0bf403294690066195c919923105aa0e8c1518267202909c609686130562491c73f854f06a21dfc75e922323d10766032903d006604ec81d85fb0bea21c443c8899107a132408585630a9a484c4f590330012402c0ec846d2a3a51a413886130562495c9238e7f0d6a0d0c1a883a305c240520ecc879107a40f4909900b0a9a00242fa80330ac640cc0ec8363206d0766032813b207617ec16c827528d2407c933942b0e9e28e4517857282770ab478388550c420ab4b0b903d1e0e04ec81c84c508fe1aa42fa887510e647948c891d925b229f4805903107523ff209dc2ad1e0e00bc3109617049640f416c86a908fe12cc28b90330a56149c2648f9b007e1f4c051853303b200447179415081621cc8188ffd232245fcb4482a5230204ec39b91fd203d149e81e86a90c420ab4b0b8f0704962b340858f9b05362d948054517a07a1aa431082ad2c2e3c1c32a84bb266112ce81e84b7099a134c8198a531f350ab6259842f055912ce81b847b055a12cc7cd84cf206640f4125840f1d5a40c2259c24b207a3ab42939031035a3ff2156c24b1d5a40dc81e803b049640c415692d904da0d1c7fe42ad8c0a10a481e86a90bea24b449891e5055a402c8ec8e75098a40e4299852b2b920042156c93123ca00ec28b901f049640f416c82ad04da1bfc7fe82b100aa4b0c9c880271cf61774412835106ae) (q (ReplayFast.packedGroup 6 0x1324304902b0bf6042c05782d9203e0a8433381d910f220f447280c108ce13348d884d7204e11f428241d98bea00ac1bc928103b23fec00890130c265a3a338d02d09921824815810b005617d4a0691bd0d42136406890208c13182423f810b005609e4924933520423fec2a1949305862b52304c6a9205915c615191988adf40b481484c50ade3c141e58f9905360a7c804901f005e09e432b879b135115be310842f04a5114e15c95ca875b0a6c8044253a0561214810902d08da103c8119021204e15bc2b88f992056181421486a90bda11b41d6829920121c9c17c81ad127224ec8cf919104a651cc9d7862d0ede1ccc39d8896875b3e64813803b204240ac15083ad28f246c4a0b8011105e4d4c29980550a5e114a2b8d02b0536402432b9439105e4f1a2b7c4c5099240a47cc8533053e0eb400843798bea0de22b2c229137d153670288211c01124e3109027053e0eb636b8c690682124a0cec0110bee0b44782819d120e1324816419d812a00442fb8f05021600cc72e83cd04d609e47fd902b0aca40842148049205a195c264854d24664c0c5238835107e1b743c5878f033a250c43783ad23b219fc30488ab12551596a4980d0872b197413c84bb0729124e36b902b0ebe4e5a1a7c24712d21f441a7438f8e96238434c437380b64e921a5c2c30fa50aa608585f527a2547443c800927950a4606c946c84ff17ec32641618d6249f2034c069024b29bc0ff4069858a2df41c782cd058a2df454e82250e5e104cacc93e3116a223c45e88b31172258445188830ff20d2c1488b9f033206d420981db0c420b3454e82250e5e56649f188b51152223c45c896111062db43fc84031386038440f816100d2091c5c981250e1a1f2c1b382d112d9049631082cd153a08949f188b5115222e44b087f90e824cac2c3926b11da02d4906937112022f3a034c0e104f625a4154806900ce1f443e686870d1209fc3a0896d0bee1ae409291e286972df41228543027649845e242918c420b3454e80e10e5e56645b686a105222e4c1cf8713048e41fc3a0834b04f60aa4186806929890a4640482cd004a18ec32083730e5e1ba48c987e70e520a449958669120216642468bcf255a2f221c7c2cd153a06d4112872f082656649f188b5111e2db440486b324ea46d433e8bc512d2588c1228b930dd2464c1b2910703b60634ac1437b8b324caa163c06d043622e445e88571092081475b966083ff124c0ff8c49058e2fc41a482cd156a2d4c2ad806d04424af442b88b927c61a021a4c1ff1892124c1a4855b16a50d262498bf1189a07fc6248349156a4b145a94349989a0b1c24981ff18921c443978bf12b3e41844b388bf0aca0b1ca7e8b52858f2d4c1c7849283ff124c9048c2b0ff207fc60b872b02ee15bc61c872f16a61574111838d083a22e445a8857110622a416382cd10122ad4037934709ee07ec623869108161d945f8862b04f60914762919305a230740ed83ac858f124c2b78c39189a18949048c2b16a60e340ff8c170e5605dc3978bf10c9e01cc1a4824522ea441c8c9818d03b63d8a0ffc56f16a6124c3898c390aba0dec0ff8c4d0c4a54bc8308ab512ce22fca7e8c2b058e30e4249837b03fe31342ae87130c4a41844ae88a1111e260c5f841ff892607fc3fc868083ff124c1668ab503fe18ac5f8456fab46124c3978dd70ade48dc104932b24ea535a2b7c56f038e1e622b7c4930e5e0b346268b53251e4a144058c510ae230aa2b2c2c918550b1e1638c028a8303d428595cd0d9248f2249cc4f0a820b3455a856f1872124c27b8c46892715bc61c8b53100a48dc34892090412082c615856509d610fc8da89db0c7e2fc41c487c518921c7c47084928adf2fc491b822f18564cac3228b53059a2ad4110880513b60e244f38c47058a300c3778c510fea107445a888f2c46305c29995bc8a83313c5a98c4d241230ac20187fb04462fc41c48671117222f445a8857110622cc9858ab500da1dd461c8799038e580c6248587257a16a42cc8c5118961dac167916f05ea1234122856f04f6150435289248eeb2ad42808c4c8d030b2c61545718446313c1c69563117a22cc45c89610fe61a843408c390aba18942258501296e1d1c6248ab52ade305c3e580f5045a4abc0bb91cb25d208642c3850f189606542b8468197e2088c627838d2ac622e44b088b508061fcc350959f2c3631240e38c470d0213e455a92af0b32312c3b589250e26305c29591ca8e2b1fcc38a89610eea1d044ba87d12ac11c563f9894912e61c521c7c38f17e128ae3fc855d1ca5254671a8e7a810f1e5404348e9a0ca09b4864407b8bde09e403d481d99122c7228dc94d103a59e2002c31f0bee1adc2af856912a22564474887b000a146a4cdc7dd0fce266a514c2cd004a4752513d1f913f90bae1f682eb067d288e3909422943b3ebc7ef84771df1158623e846f1de1017e166802524ca1a44a14805f0ac1283620f83251f55282e756840c8aaf155c2ae8d0c8aaf2f342ab8bc6940b537c2a982150ac9248e20585931245210e0c3918887ab20242cc85a711bd016e18b83d4803f007c00985fb090618440688dd72d16200c91e884300b62942361c80125e1186e88590f71eaa0dd4816435d8e421dea132c35d0c36099400e86c2915f0b340129264828b0a8c0a2923a8293) (ReplayFast.packedGroup 6 0x1cbc02682c91e9e3f3c01585e5059a040c264860921620a64055816321ce444c6b78797254618562e88dfa8c1317d4264802b04fa025491993030542275c1d18ea48bcb443c0268f4f08da040c2f88eab102a43cc1a2907a8ba74b44aad45c3803a58c20eac1d503ba08622c1c7f90e8e259c45f8e868adf2ea45e7877d179114f65d48bcf07562f2215ec5990579146eb1688d929562db228cd2210c6914563fc87f51c4d14264d2896b25351416b1b8ac2833f067c1ad8447091f363c2798b02888f111c58a8b19163e2acca16848f07be13244bb444789e630ec6e788131ba90d6e6e08bb703fe37146c68b131b86372c0719666833f111c1ad84f7033d111e27e84ef16662c1c5968a9f166a111c55b44ed939e3d4477681c103fd12e63ec85c2893755bc24bc4fb09de382470a8bd31c2e111c6d4444f88160edc356443982220274aee42fb86820cfc482835305f5055e0ab914d0b1a162c6e541579b8a055c6f04431863a0c7c00843ef806a0c749df4171853e1efa07bd4db25ee126a072c31907dd00e614f844f007e0a6c04f81710912120c2fd80c705920b0c53b82d90222045c166833f068200e448280272a2e547c1cf820f0c7a1d5c48585e925e60bea04fc0e5089e10bc14f81710912120c01f809f0862482424a8901254e568c3e980db0c0205fc05096030a6a14ac19f8ed90c361aec07b82cf295e0a8c138949926e910c6072844f053e05c42418430813f0394227829f02e2120c04f84318c8a3c5c21780af241229bcad1837b058a125c218843901c65664ac5898100d201b4728810e80d301a45e64497892e12e42ad938289732ae459e8b09285a2cda24bcb47161e2af4a168b40887313cc218c43908622d545eb8bab285a2f4221cce0d1b4a314ca168e068863156c70c8dab19f631640738e10813f10bc0128489090600fc05785fb2412125448092a72b461f4c06d809f02fe18f42c183c1167212ec218843909fe56a4663806d1eb510e6598866f166910c627884f3168a2c3455d8b3f0cf60f7c29f9120878307fc1378b25285a5574595417f892a571c36340e5889e10bc14f8171090600fc2fd80e52412240495387d301b61804050809f087205fc21882cf05460f0413893f90d76174a1e0ce33225a146c85b417f807e10bc95380db013e02843e98901092a482401284890906125c1388f5f078238cc0bf8cb904de37b42768b20892f39f497995310eb6258a218d0e721e643ec88984bb09b210c221cc025226e09c473e92f32a621d6c1cf896322210f061e0913681cb113c350842f053e05c424482fd01ca44dc7af829b216e00bca6283c18976131489683c12265039622786a1085e05c424482fd01ca3e1c8b3829b217e00bca6284bb098a45548b183c1a59e1f4a072c44f0c761914217802502e21224241846d007e17ec17e850522923e1414d86af0d6242f401788c110e2467c46191a50a121f5c86b85c701ca454c3e980a323f623bc0ad87e508720f02072c4d91c7e253404d849721360a8c25c92bf01ca4582284c6530cba47cc8a9450589ce194c32a865723e60a6c85d44e78be61e5c35086730f92250c35b887b242a3df448785311e19125692c924b17a613cc55242ed89fe13c455b4171853e12542fd844f0906139c24a844f09064d4c2fd81712bce480460d864882e317ec01f844f090612542828025099e1f4c051815b067e0b94176813902e2512429d85a31d7e471c28b85dd0e5a141a282c02526a610341e78c1b29c9139e01f83410676139c26780a3147d125622784832b9e142a249c0d32371113e2fd91b9075b322463e864e86f3340c16e42538ba24e8a11acb7916ea19bc5b641d9851a0b3a07bc6430c8a18f407b82ce833b3e5c7dd40c192a6476202ec05d1f320674811823503b208d4129805d1f32067481184cf018218542fd91c71436178c2f287d311ea573211ac25309ae01747cc80c1033a408c30a9021263212247828049204e11b4267803f0b0e14cc53580110a7e1adc22788c9232a510428a85192026159c08e8235238e197c206425380ba3e640ce90230146133c257859900ba3e640ce9023099e028c25781d9a55e1b3c3e9419d86f2094c06085fb2656067426c8493204106761d690250a5e00441bc9029205a1e542f9819d234a285a0cec05d1f3206740ec42538182409c0ce805d1f32120c217902109b2094c0ce80c10906408426c84891e0a01242368379091a38fc2278ffb0a7a418cb01967c875b0de4814819d018215a481383ad08da12242418f052042012426c853f0a12113c00788c711a612521d6c3790182143c2fd932b075a124e30896030c8d0eb61bc848d1afa24521bcc19d018201747cc84d3137614ac9d8846d0906409c8128f052042012426c853f089e094e46388d303b333941d6419d897640b2060c0c10bfa40ac008805d09263e62060d02b00ba3e6406091b90ade14cc2498010818340ac816805d1f32133c2179023053640241ca8f0500ba3e6408a808a80bb0304815805d1e0a40b401d880f204211c40d68ffb00aa02242b78253099a103c81140c180ba28ec782405da05a17d426486092056042c015806501820a648049413012a484c918949f0746275c41f82a304d6250c7fd91d9257e491c350801d00ba268c70787170339030681686712046)))) (q (q (ReplayFast.packedGroup 6 0x27e8ea8e0a81033d542418f49059a1a847ab80811e8e3c5c18f8797053a027c3e98f4b240213646a1429d9eaa3bb44e791c90b2902067aa8f570be6120c7a486a1053a3bb44e780330d621abc14c8f2b23b2531449c82fd06e602048cf85c7102e305214ec2cd0d421f4c14e8f4b1e5612ec26c939e8627089412942a792c60da44064273a28e0a946f684f7164d09be2ac87a484a71fd448b940684731fcc3379654846f23cc93d41ad8a86570c2754057aa3628ec02b80859ab61d7a02bc1ad0a6a4cac0428a3b035a14e429a8057009a3c642178237090a14c401d82d90dfe3b1c0bf4237a26e44cc89c8823098a1e542a64057835a14d429c87bf010a28ec78c853100760b644f1801b00ae015476390731992337c6688cb5088244ac8948795224906b64078237147600ec0d6843d0bfa054a0d6c239010a28ec02681ad02a614ccad1932b02fd08e651d803b04720134953849084734e140a94237885e4ac40454085810a1224b2b9209090a4d4c02682ce8467082cb1e4085846617f404285fb0a6a546c0a9408580760b642de92af010a1f745054233807610f411984cd101e129c3ee85bc846700ec544808883c3288449d41ad800644d413b956882a70d0478c875f0471053e02383170de901ee0c2848100f502ae4198088810f0da4a3d827528ea021c0a78f67063217dc055853502a600d402341539ece14d40238f5f0e72061c74f8ec2829f021c29980aa823b14e40234087810e14cc2fd842f26562652043cf670632021c7778039099e134ca998f5b20c63d947b087951a8613647ac84832c71021e7b285f724fe21dc43a894523ca021c7b084cd0bd63d6a055cf651ec213142fa80ab1ece1efc18c87951a7e00e47778f5f00664a8c39c8252815714e40238317006a4ea405540fd83e23c3c0ff40ab8a72011c7af852f19c23d7204cd54d06d9020e17a82b12739003618a83130021000e0558f4f0132045400184b72222009401b800d101e131425d910d21f616442bd81e10efd000e04c800d000644344db846d0105000e04c829f21ce0a6c85891110f3654dc49c893f233e251407e8003006a555402e83a3074a431c47891130abe14c488240fd81320a6c85891112a6e250c43d85f5053e439c2a08242810702ac7a78a3b221e026414d90b12222195c14f90e7022a003426989b70a6a14cc2958083090a017488991050d4243cc36091770f2e188a04cc0ab1e9e3f3c0199111023a443c07e85e50d5202644f140fd823a3f3c01980ab1e9e054c07e834713a212140a741538156022c7a7414fa21e4444a0a90f281fb02ac01d8f4e8133047488785f101563d3c02b805521e642644e884711e5d020e07e80ab1e9e00349d891d7090a020c904910f12024a9cad1826f01320d24888821f083a1aa445c8df510ae4af424a40fda54e444426484bb1f9e1f4c87d408381563d3c01d848526a6053c0a980fd0105054e0558f4f090a00ec3e9966301064c3c28f40838156020c7a7414f81563d3c242803b22223f3c041811d221e43cc0558f4f00aa06b483d411d815628ec7a740ab8156443c032805e81574444354862100ca08cc24585e5015641ec5c0802f079621547e7887910ea21cc01f884f23ca464473d93d521f6173405187d326625a240da8153098a047402e910d029e14cc0f38d6e8467444400683cb10aa3f3c43a91e51cf64cbc87d40ab8c0e09cc0178e2f10e646449ea9110813700ac2f6847f27e9017e7a7802f0136034402f829f0536439c85891110cae17d40559113007235bc460879710e221dc3eb8945218e1e44ac291048157017c88885f5053642c414f90e71e9e00bc299910d098a1e6ca9b894310f6090c18e816280bf3d3c04d80d121e60124214805f001a3f3c055810b004a0eb488882a904663c7c17e89950c26498c30f885d046d08ce7a7802f00be00341548f1f132a498c3a5842121620a9c11986c910711086264810b246248cc52382a3074604740758838875b3d3c7e7810b0156026c06890f30092017c006950722265a0478f89950c26187c2759111046e0bf46b7937b06460a6402e90b1025e48c491982a307460b3c21086ac846f13244eb85eb012a43ec858842f2361026e02f83ad1f9e124c88885f5090643cc01f82cd0d423d3c14f829b2162195c04d90fb099e1f4c0519663046e14cc29c852f087247744fe4237a1ce44448898d6f09cd026e25d91e7013608dc49c4493875a3f3c0068c7d23710eb688883ad21f6130c7a7802b0d42042c2fa940c875b44441668f4f001a042c26483ad090619142498acd1e3e26b409d801b06f612ba249d11109923d3c085802b0d421334886865b21ce17d414c919d21610eb6166805f1e9e00340858acb059a009478f82c50d621abc9338613248e0e3c82d405f9e9e00342368493004a0eb47e7802b2b5611cc08590f301a2375c350805f22220b1426485431e3e17d4a4f9331281a42c432990fb13da39fa1d6c46d001a46e41d695aa892711b4006864309263f3a321c0af01570b0c7a781030156182488795ab1d5617c4879881522b91826166930b0c9d02ae7e7846d01560aa48884541863a35bc0b1c53900b902ae02685e5001a0b3402782c301a202ac2858f1f0fce53942a088388157013416181bb0bca00341668f1f0c26498c37182272222) (ReplayFast.packedGroup 6 0x14f42c38b790372041c1b1819919321c8c2a0410796f232a456c8541020e14540cf4107820e56522a0cb791732580c0cf839f0ab6000a1b1c1690806087410288bd06c607e6b01819e837308741e68beb037251ac48c872318de0b446458b9903f114f666c82bd19a5149695d94a12559147e2178cb28a2b1c84380839326ed144e61f8de689d3163ca5283df262d139e4b1839f0005046eac4811b2129026604c8384894f38dc4d7449d94ca505a249c8032142507a248c0390915121614c834088ff09e47bd4473a6c22f7c00144578a563d821fbc2cd004a0fdc473409ba1023d5c88f809b223906961f681a4889b1e0c53f444587c218da132c7db04c904b6107812c860f13f4292400d801a0c1a207c7fb0a290ff64808fbc86c7088c1b14213803a16ba08fc03d0425024e049811e808b11cc02243e787ce18620d5ce2b03550f6e23d840e86ff25944ee41b786fe06da1e1c5f90f5107f610e81fc82a30544a3e43c185b20f0a1adc2fd29090d2624e9062860300440008301108d0c4e9c08bea85e31c6c7f942e189fe32aa0cfc19f05c2067c117880b252a48dc66084ff19b5067e17892a71202067a178c2f114de2fea178c90119be31f466082cd036a55ac653942d06f6335a170c2c915ad067e66f8ca717f6336c0cf8cb509ea332427d8cc12652335c152d2bb117a22cc956942d091a02bc0ecc5a709a9067e66d8cdf17f6329c95d88bd10c62ddc1ef821f033e2b5c27f84f9198233240e3932919a2335c0b4858d03fa16da0cfcca707be4aec45b8955255e4ac466083fd0b32335a0b5cb7516ee18945b540dfab4a387a05acb7515aa01bc659409780e62a9203cc51f015501a69048901179e4a9c0ff8ba9257622dc4aa88b5111e0f7c05a8a9d012e01e41b4806917961fcc1a494ff0dae0c4c3d08bc90eda037c5cf40b5a6160f045e64097812e161c984959900f1025e2c3960280f34a9c0ff8901179e01e4397930b153a482404b82fd02d62f242c680b482d701e40a6c5992c0502d64808bcf17524aec45b8955117a218c1ef806917961fcc5e4853d0ade1daca169419130e02d474f40df80d22f2c1f6844528d6067a04bcb87029a24045e792a703fe48245d492bb117a22cc43183df03b22edc03c930b2c5e2a7426b81c72c062f1c2c38143054a16645e4942d03364aac0b580b501be025a0b5d2bb117a22cca16819b255616dc05a816b012d0a962c392a703fe24045e7920917520f7c03c930b2c5e10041ad414d80f24c2c1524079979a4a9c0ff81d9176e24045e789c124122ea495d88bd11660f041788bc5029a16f42df87dd040e082c27484eb091a115c9568bc9086601e20a6c1d9176e4a9c0ff920907820bc45e281c7178e2a744808bcf17524aec45e88b310c60f7c17085870b322f2429e856f285a066c95584012832144c36f80b5280621440a643c1a54e07fc4808bcf24122ea41ef92bb02064abc0e6835b8b322f22178c4d7054b01a424a422b86d20d220d2c1a505c625ba0ecc0691796140454e82c91752076495381fe83b301a45e58501153a4c2c5e6822d12022f3c95d83df039a238c5e4419f84fa48645be40698596067c1668a9d00d22edc27b9657178901a60ec8069175107660cf89c110121acc346868f1ff1067e0ec822b033e0da4a7994fe833f07643229373045607fc1668bb70c7218fc5d48a9d138200640cf8393170e0f6cab988bd116613dc5e28691055e185c5179603091a15e45cf8587269e2f220cfc1d90c8a4dcc11581ff0c7218fc3108ba917261abc166851b10122db454e8225138211a42058bcf0b2628cc95d819f16f908ae3a7801883b32ea403482cd153a20245db84f7178a1a442e2820b1bae13aa0cfc8b911062db41668a9d176e146c27b827b178a091417a4081830a017202fc1d90d4229b4166801904564ec440492092656171493e95990416017c0cf853500ba4ec40ec80192b4614cc4c08081030a01a20cfd2090bf64f7448095a30b3257340cf422b9dca49d411581d9059a0064b2b8809231e48244f0932b0b8a07fc25095990412000c02e8555130255ecb3e85571202166420180e306b601a40be82c727c6561c20a422b83b2006440492090b8a566410480030aaa562a0ecc2cd0032375c16582c52b32000c772805d03b233045668c9d16da100c11287f9083a595c4f0818502fa32e475c81fe83b300646eb82cd29263ab4ac64085a1ea1cd487c401980320214115863d0c8a17ecb01930b100a48249b68535004a081c105853313364ddc5288295059e0cf40ec8265057d08aea218085810a4c2c90480190c7a191424193b10bf60094b019373100a4db429a81ff29fe082c02e805f0a662404295859914a2541c30d84eb03b20b3c24a83c1245e0a8c0a3921080530bc4a914019845617ecb4580130032580c4809209254e2014985936d0a5614cc2cc820b089a27d491e8d070ca613ac1ad93b103ae5a2c01482a51ede146c1b989d884571d7c2fe843d002e14cc37c8539270a1c0491693731cca41bcafe81ff2a4608ac103899908cd11c601d80aa888319bc4d9442192f221d21b5c11506d50eb614f8056874b017418e90ec855b27a46cf422b9c9e08ac156436d8cc2199428b4349ab324fac43e43478e3a18e4b2743158bfa1b24457429d8d261a3c34895252a21)) (q (ReplayFast.packedGroup 6 0x14a403183f9046d018e51d8d5b0bf2012c1fe80230a52498c0bc8dd70a5e10d4299853928ca09548c58063004a20620bcc29f0097012c6ad85f90356092c29c8533147614a414881eb0452498c0bc41eb8096008c16c803f03d606aa125c03f004614a46ad82530496036a129c03f05b20b240f5c5291ab60d742fc8e3724c60e6a0d5d2a706ba000c51d80430a7201740c28d5b08fa012c01f85330a521b5c0d5842f035e482412941ab804610ea025c04b0a72356c2978dd724124ec41ae82a10a6607c40d58465074e4b841ae92ed03d50e9e4f283a683d7356c0f54465abfe12720d5c1f100d203f40ff846703123f9a08dc5291ab60d742fc81ab12c5012e217840c80474824232804b0c2e008c01080150a52356c1ae85f929ca498c4b1811b059e12a61458a0e88cb14a46ad8e36881b356c294864e80970d7430b80430bc2008c01080150a52012c217840c80974a9c480835d0bc2000c30b804308fa48242948d5b0bf21b5c310864d0c1e14e40258b51174e2f04129821f08ca4d6c3888bba84a72d445df8bbd174e2f0c10f825309524d7c51e4253a50e2ef45d38bc3037e0704129440d800614cc29c85bd255e01743ee8185081a125230bc01b002a02aa2f0c5291ab6184437645df8e26244a2ecc6b10b7914a635885330b7914261fc82a080970d740258081000514167c28f311de913b67738f0b0bd63c4a25cc20b26d9129e35794e488cb569c9f493e288b71c44489435da77648244c682d90eaa17e41d0839f0652129c1048bd8842317d4a1b41a3859606320bcc1f124523984241806305b200fc0d141018422082c25c8580808705e402580430bf2017c00c84831e921924080852f08b50406001852f1e9a14cc48092a70a7e3d440d786ca8097010c29c93850a66017495a84ec808710bc29c805d0a663d4402193191dda070400196030bf2375cb1a864d0bc214bc08092b70a11010e025842f0a663d2c2fc80031ab6375c3268f49008613646e98bb906ba156c6e6404b885e119402584d5085e17e4001846f1e9218446eb93d90ea21d2c01288e10a411196269800308de3d24b018dd6882b00cc538435dac06375c50f41799eaa13142998f50809714cc776804b099a05e47ab8f550bf64bf402e81bd8d56000a025c5fb087a012c0bcc52b1e9902662368099132e02641629247059a00941ae40998d5e05e404c846d137605c20bcc46d02f258d416680250a5105e604c817908da18fc51c4179859a0094af187ff08ca0a7c3dc4099859a00943ff846d0d5e10540de85d90bbe185c31f86392bc628ecb1f909d15061dec9f982cb2a820a6439b8669099a00640eb968b060205e404c8505139d185e2fd846d0bb21ffc4f887ad2655177e3ff85f908ca1eac4f845d988da0b3401286af1b5e1194b1a852987864caa232c2cd004a578c23241bd88da0b3401286af117658d40de85d90a524974b45801524a20a82294c6af059a009445d87ff08da06f42ec841f0a521eb42fd89f08a530b3401288bb082a1ffc3db92550ef2075cb45853b002e4ccc29445d988da1abc1668025117658d41e1870729c506f623681bd0d5e0b3401288bb0d7a107c1d085b32bc910562ef85e30bb21f849ee410f843a105445e8863016e07f408745e58b9a521c02485e489d302dc27445ef81c228222f2c7f50806586ca5e89030e2217bc9e486050db224b48c888c310de1d9c48f868512f516b619987b107fd1596167841f0541062e3f184e127f6062a28fc5252aae15a420043f7974e04fc5ce4307860e09ca1b1d3cd073d0d361448e8285a7202432283f70d660e4c72641ad87f60d3202cc25f00b206b2113c80706c507ae5a791191691074611485651fc2490205ac0b50b0e34c405a8107197e33740f58ccf03a2331c9948cd50b1a089a0f5ccdd016a161c15e8cd5256a16345fc41d1816a161c5ba9309020e32fc6448e3d033e07ac56a88850a3d02d605a92a717f102d605a890103a102d605a8227a56e2fe205ac5a7096e07ac16985ad044e10bc05a45ad885e022a113c2271ec10b4e9048ca5036a56041ef85ad19b9089e14f82991dee3e2c8c38f3283a33374904822703a23352113c1eb15aa32fc05b8ca5285a33720e8c1eb197e48246528ad503a231ec1138c951d1e0b3a113c0b705a507460f58ad5241232940e88b7483d7179495792a717f2235c11185a70b52166465f8cdd19aa0f7c292942d09864d520acc227042203bc078815903d517961648ca48b9b088ca6993e28b5f004c00d825925a516462a1813a8af70b34012874f145d12260cc876d140502262bd8489007628ec044916b00aa28da2bdca3b0ade540c244c4892a36447a244c369091245ac239875f04ee067a2b7c4730ebe067a2b6c5f52b25157e1668bb109e22eaa2a6d09f0f0115060ea899e8a7b378c1c68d92888309dc13a8ef8877b1db42b643878a1e04f4b2d40c5871a059c0628743077a4d8c92694508607166cb014301908e0c64180400d801a0c0a1b1d61f0ec107e610e80b7088107b61c3819e8373156c1d08002820f4a9c08341a78452069c5098fe103d9041e2c392af120206e45fe8589020e2fda0dcc9010b1e162c66c8107820e2aac27f837b17f1041e48085870b1e041c63f930916f232a42b3853d143207e2083d54f1202163c6548ad90ace) (q (ReplayFast.packedGroup 6 0x203c01d80ab284e49cc08a8d6514760b343af81350006060454492e10f023724b05894b06fe41f487a90ff0aae21aa0c0c04d23ae175c08c8079288e4aba09ac04d059a4ae471e84fb2b31047e9f09348822f3f6489b83cb1ebd01264a2894e808b015c89f8f630092560c08f80b50302422c2fa802b008a449c08b81e309c613849048990822f17d402495831ec600bc11f8871234a047c05a8181211644bc353811709f233942654117805e08fc43891a5102a0a6c27a8ce521710126a4185f5023e3d8c017802b022e02d409a829b2172195c11f8871233e4694024951d09fe13e46728451225d04d61548fda822f047c7b1802f005651d408b8047026a3f6c085834b22760d6485c87d50ac90d6601582b1059e08dcaba87af0de50d2e2fa897f054220f41588879059e090c11b9574826b045c02394750bea3d8c017802b053642e409a824310e2467c8d2834b06b21a9c26287d3227644d40da852b030a052489843599ec6339489784cf0c5104d602382fd2aea0c8c8fe83511ce2450409a824b191250fa1a5c02b09ae078c897894d09b20a8c2a1912683c7133c22487d28093012433c861d224d047e89f85f51ec600bc015811f05960d2c15081e3096e1a9c26280a322762344a51853310060cfc1d0815286970b1489f86a105363f6c0858359225e595c3b141e3823e44fc3508f63005e42e432b94c52662045caba411fa27e50047b1802b058a0b2c08f8fdb053642e41a586a7098a1f4c89d913503c614ac299804722624ffc8a0434b8cae1a8401794c526620bf4a3a95832862200c4d3411f858a50041a590eb023e560c40489a6869702bc043818080570d2c02384c1227e00ac262913b0a6645042959534869700ac89f84c506951306015913500ae44fc262913b1ec60b560c28535008d00ae0158fdb09820b5402380d300ae3d8c314c63700d1130689f85f500ae3d8c08184c12a3a2054024908b068a449a260c057290500ae0578181005642e489f85f500ae3d8c08194752b060ea415891271e4a012416a80470c52130431bc185226918a617e9575046e14b216ac057022d00ae89f85f500ae3d8c0158103012a527c32b94132462275ca3a958307460a8c17e854304ce449c866842900920b52265c29b21710d2e29a913a83033f6c08fd13f00ae3d8ca4182a8822f44fc2fa8f63005e560c29c85310a6a44d48a091311c364f0c3df8795023e045c7ed84cb0302150c1d482a3246242e20c0d315224e14fc6fc842f1bb5047e8a0913f0f2a44c435b85f505fa1bac4ac887b0521045e7f08041227e0b6414d90b9030244bc051834b0fa6047c08b46259ece3d9479e8eef1eb60c342f546238c8a3c22229c45300be10bc2e84453896e4ec440486b308a649d491b820906ca49f412682cb059a1bfc4b187cf11a24b822e8c2cd011513a631083690e7a09340cf421d8bfa0ff210cd28109ba21dc2e88758825b553c117812d0b823792096cddd101604b493e8c40825b378c65982c916360874311812d1a5e0fcc4998bbf0582357c67a840702ce091c9b180e109d104b64328bbe814f04b405382188c47066caa78ddc87670ecc09d4619843a0894614460d8be221322fccf4909b23d2a0a7c14f06220c7402e45e7aabe13922f0cab316062c7c2928b188bbf1834a65456d8bee15b22d0d35300b112a6010801509510bcea6482f28aeb26ec7e1454ba8da520a294c5a10a7513a6451882689bb1e5c108426984d23c9a03cc03b00f1045e08b87bb23021faa24ec543257e122a233d1750bce3b12232c22d2ab606ec3c98f6a88bb19440798cf288b7063484f43b5843207541da836688830da43af8384887754fc68b41a193f61bec26e81a12619103617e8f8f1df228b47bb43f787be330a1dcc787128e0ee419f43c38bee297a1dec2791fe50e9e9cd905487371894314819e86eb067c2ae9504866f3994390802326ed039e6798dc11b1a370c6e58dc501da039a18ac3312335007e00f8dd685df1d3c20f94050ef60ffa148c5f50485094e4878879109e0c8c0c285748497122c8dc423786a2108c2128d108467239c18a941e80ab00ec02a80aa832f02540cb947283d7200c2bd91b4826716f411985be8163273c099852b016214d402e40b181623f341ba8fc8826704cc26484c7222d04ce7ea84c51fa102c626490f70162442a00fc48301a2007c60281328333066427441af8d4a24a20d5c44122bd05e68d493a7211e057204bc0970169046e17782a080c710c402383232cb9012e1fb8bc28047008c9428025004614a46ad85f929ca38dc1e18d30804728ec0258d5b0bf20ff40bc811b0356008c6ad8529041e41a437640238c421b5c6ad806302f20d742fc852924c606ac8ba80030086012c0d7833700ba06140f5840d07fa008c21a91830a462a0422e854b20d507ae4d889bd1396177c4dc41af87fa1c2c14c83ff29b2083c91541ab86ba010c001804b0a52356c0d5818500ba0cdc93c41ab80960a640bc80631ab617e41fe85290dae06ac5f18b5d17ce2ecc41688b712aa392c5f091e117460ef42c381ae8357012c1ae800302f210340318d5b0bf20ff41e6852924c61b5c31081ab0fee07ac3a08967117e519c5da842f0e2a19bc4c041eb8e1a0d845ca41ab96b62f6c22d8bb082f3012c2948d5b07e649e2031c04b1ab6) (ReplayFast.packedGroup 6 0x1667b28eef00b2011204ac04500123d9404a958300b102567b283a9253a3d641a889512be63d6a03ed475008a001c7b2829b1dde0166a4180f6800f3d9479680450be21aa432b80590cea001c49c8943233e21ec03e80bf28ea17f40228f5f01d23d64245809507b63bbc9978f5a81d301142f8854323fa0a8c79e91990a72090c1858046817f01142f886a90cea250c43d81f7023901f602285f11e5a195c35480590cea24ec8c88f6703b201f4a4190a680fb01142f88f2d0d52016400386570cea24e449d91911ece076405f86051eb22264a3a807d22fe47f477783431e7a05c48d694c4817f011435494830c59001e02285f10cae19d449d9191128621ecac18f1b1ce607dc7178607008e001c17c862f0db604d202ccf2d0cae01142f884c509923d84777852b0a663d747b38f5f290610b435b87350aee3d1c02c95831cf23c6a02ccf67008a17c402c834306a23cf4186817905b90166022917f1eb218142148f671eca3cb432b85f10252016402383271e7a1ae4437892d041d025604a84290c0a02fa02ccf6706463d94487887523ca08f477782a1099217ac1588f5b248e01648d88045099a1aa40748f60847b3d9c4878873232245fc7b2820f007204a2107cf590be6011479286a90c0a18b40ecc7351ebd04a67b281711ece17d40948047121e21c443b8899128a07641078f5d0da63cf435c897d08ad083e4878877128a0e748e241d986860d441878f3c82530a6c0b88f2d1ece3d942988f5d1ebe060479e812903b20d0c8d383791136227429f888710ee3d6414885710a8507667f08f5f0a62386c7ae917f22463d6429f8d2b085e4c8c161948e83033f8472a4171807e3d9c17e830d06463cf40238fe11c81045e2b280a78562153c16783910846109415d95c3014d0026236862100ae002407b83cb2b0601f424540bf89921aa41e580330be2195c39394c505f224e417e919f050a4ebc15183a305ae099c79e407d8a860ea415188311e5900262368033015e17c402b8f6504f2042c0b8807d142a21e4004883d017e131c08b82d5227905c62f8885527a23bba0a1ca011ddd021e0438f5f0a6a3d840a185390a623d9c7ae87390f2a1adc11e41438632008c7b341358a723d9a096c803049a48b41628a22821b0434011869e821b1a7c086829f1e2e26ea093cbef033e326c9358c8e822b0df41c0819e821b05c414f87bd00460432080ca9b0ab62c5a05cd2a70c3102ce01189f8814b02e40598d93254e029206ec22327c622e44b088f710ae22fca43806d0bc902ce09680b31bba4dcc62096030b0e169c2d48dc71bca03149048d92818b087ca16852507be130c20040b3816602e64808de481674a9c0598d93014b02945df40b38b3208bcafe812c814b3104052942d08261e24a1a82230fea552420d88b5115222e44b088a311ee215c45f8a61057a16646ec96031bc614f4aca85e514324dac2ad806d0a1e03149bc889f26e235d2052c2230fea1e242099549083622f44598c41015e02946ee92ad091a12f40ec8dc6814b02bc11187f50f12104caa4841b016602946e880b91636042c06e8c891bc503763c484132a92565415e8dd88173166c25b8567116a223c45e88db117223dc081804d27ae03cc093850d01ba040467a8de311ba143c345865124c2230c8d2936b050220ac26f40b3815e1fd43c484132a92106c45b8955116a223c45e8863188229846e384c92cfe02dc05980b929864e2c58d87691aea0134161909f19ea37443c0865124c2092413e82870a8a222c697814310350296052878908264ca4a1a40a589ae088c3fa87890826552420d88bd1166310425b8503265223746ee91a5255a500c28f407b822a0b0c03d8345014a4ac409a4155877a3bea09ac04d059a04d4991848b0726498a09ad29d125e3594acb40a580f601342ea818080f70454150804d05860b24aad81bb02a2029403d95ad1312560c264930b073e0f9c73f81d903b5029611682cd26160e7c71b83e7014901ee16680b508b60134aad81bb02a24c2c94792af250a0e7c3ed89ab07ce0d9c09a8beb06520c9c02288231eca450c03d8046826b0b3405a86a9008a1a9c09a41198fb24a3a08ac119041e008c08a85d50bba0b64026955b0c26425463886112a3e0d04150828f02a9083e08a82c905420aa494282cd009a563405a85d50bba0b64aad909503760544985896322e2427c10791b125c207fc1fb8c9c841f0134aad81bb02a217542ee82d9212a5634217804d213e0b3405a820f023e45c496e94e109ea2fcc66583df193d0aa615081150bba175402682c32ab606ec11680a506be1faa107c2cd016a013464184f5213e321a08ad30b0229047e02682cd0a99045608c804d03760b6408a8d3d0bd2013416c85fd06820cec0978041045a196208ac2a1009a0b0caad811f0bae045208fc04d05860a8473f82c92ab606ec0a882cd0c92083c08f81818c3e4f5a08fc343059a1924026955b03760544081958d06ca02d43ed818105520c4c022839b0d523d94846802f023d0aa6383857e83030b340c0420f809a0b3413089632b1a060697080b522e204d65f592dd03b5046602682c30bc606ec73e82a12ab6045611680a48137026c7eb40ab87fa5534a91404d809a02ac26692ae8097012c5a840ab809a04540ec404d823201e4107804d279e))))) (q (q (q (ReplayFast.packedGroup 6 0x46e94787db0056013403d930b05b201fc62a876b0f3a033406386d70a460e7c24882e324e216ea07bd30b18b201fc61240bfa616044403d80bf186e4ac49858c6716be00ac1b481ff09e2316c0e38c610b9a10fc2cc8a1a817f166498580f71b7e1fdc95880bf1b5a071c6da8711176a00ac088807b06d236e450d807f087e35cca5e943d080a1dcc47c81ae81ef4c2c08880f70ff601ec05785870b4e166403484f117ae01fcab68ba482230e8401540f7805601ec95880f707a24c2c16c8369251e16643ed87dd0222046c0ed898509e203340638d7f0a46142c0568d8082374a3c3ed802b00f6087c98582d906d201fc08d84f1105a0b0c06680c7117a33e42918e2902d237e208dc02b06d2013470c80cd018e148c70689030b9a1b5c21f849080ff4a3c3ee807b243a505c0d4807e822306540cd8dff1b0a13c4b14921d1c2503de015804d00f602bc10f858706d254b400388bd10c6073c074c1851046033e1ae803881374ac404d40ad887e173204dc8ff02221fec942802b06d2026c08e811b01ee01a46e094fd117a22d445b888f12aa03a40678dc514b201349eb80ad2686161c0ac40ad809a06ecaad82c9079a054405640f7a50a026c08e811b022200ac1b482cd09e22ee46e782230b121dac0628edf2ade34a406780f6823b37542788dca82374a1404d811100560da433780691b8253f445e88b5111e03a406780f726161262074c8b310c637143b580690446296c201802b05920da4026810302ae07fc5218921285a066c1d581cb09b602bc0188123040a11740b28a468137044401582c908b602bc08d80e90cde371404d942d03fd046e942930b00560b2422d8a1b087e03d4088822d06d2298c5e18de70b9a376c23086cd25a103a69859659059a00ac32782c908b6286c0578111250a0da408d80cf009a03a45f7411b836a0f7ca168a791bbe32c43e687b482234a1401582c9059a36345d38d9709e219bc3f98d8f08b602bc088809b185210ec2c7821b259635ac9858e930c9e365408d9417238e074c1e68bd5073d046e98582c9059a16640d99168822300ac1648d8d09e2363c22d80cf00560b246c684f11b1e116c05792851b2e19bc5d3822d1852163c10d82391ad63a4c24681111b2206c434b811b0b32414208dc02b0256506ca76411183364ab496681c881fb09e488e40f7809a06ecaad83f902a103be87f86a9220103a61a295ac81370134067820280574c2c015804d059a0d1404d89a30915026e04d829f019e034c16182c900560d14985804d059a193c074854b08f24a749429385070a4a4c18940e9a6160b3432782c30056026c14d829f019e034c08882c9045a029495c9171250a4a3c0d083d90fb61f64a86929c813708b404d85be8167281c7db409b8056013411682c303761b8c1a2848b005601349eb861f0bba0b0c11681bb0dc60b241a2930b01360e1423c85a71da64a142cc85ab25c24fba04dc5a700560b0c02693d70c3e08b40dd85dd00f605d41fd823129d61b8c84f82c926160b3408f956f1da616645c0809b092e155a04dd2b925c2039a04ad5d30aa501fe06380cd04260a7c97c402b80564c2c1648963251e1f6ca7380fc8057026c06782c900fe025416680b52616067c94292af0a6a14cc239829f0fca1aa4184802a80ff02cc04d930b250a025402682cd1bae000c95785350b3214cc295805d143600e430d807f046a06141b940b381a6026e04d92b1009a4f5c077955b213e4c2c6eb8003255e14d4b05859900ba12bc97080e8813701349eb80ef213e4c2c04a8103033e4ac495785990a6612bc640809b25c20f0c9524095809e08b49b692af250a4a3c3ed8095254e02cc07b80fd809a0d841b281730262174a07bc04d2b1a0b3423a89c500460d6caf0820081674abc2cc804d2b1a0b34116936d25624a3c3ed8e3705923c7c14f80b3213e4f5caad84ad01e2441c23589630a6a4b8402e80e9acfa01a40c285f881670134ac6829f2ab6375c2aa4095809a5634166822d26da56ec94787db0fde38dc164928505864abc78f80952562166407484d7017e12b43cb8475053e556c883896301664b843988da081d30134ac682cd045a4db432782c9250a3c7c0748dad176a36fc0e3855b1b6903a602682cd2b760b2404a879708ea0a7c84f8d990cde36a2059c2cd009a563471b84d7095a02fc0598ced09e233a205fc2cd2d0a368a059c04d2b7602543c58797112e11d414f92e12ab6441caa54095ab1a008cad082691ead022e05989ea810f4b0477a407d93121324ad64049864a1b42004c04d0115001e7b2800700463d9c024800700123bbc0118f67099201f40eb853509063d843df8f5f0a623d643ca8f5d0a7e287c6fc407d9dde008c7b384c9008e03f47af86ab1d8501260048eef099217d40198049008e243c19188790ac6050c45240498012001c0438f4702361b5c7778f3d0c4a0c34266927f1ec2012443b40099eca001c0118f6700720024a3684831ebe01f4023890f10ee093c4a28f5d05361e442958f3d129e3d8203ec0070072016629a8fe1255e523a004c5f5096e134c2678f611eb61e5474589411286246c43d890f008e14c47ae85690a39001e003829b00b201147b286a91dde0024a4180a480b301f402280071eca0b1414d8eef012a0164ac183a91eb225447ad84cd2655) (ReplayFast.packedGroup 6 0x7361ef81cc85f70f7c453402d84120bea005c02d0015180601f96108ae3156ca8440938062024a285c60b0a15086e10d870484e715c413943e9871a28aa1c7c751071d0c1e17185011a4109ce13983e9060e0292220d58d0882000c1bac375195d17e672a853a84b7096c16745b58b6a14ea18dcc810636473a2d0d17f0b41009634d8024852b39f414a82688bd31b143c182688bcb13c410f45e3a3e2145a058c4830161178620480e110cd0c4e4b18385079a543418945d79012279c34886b31bae09448ee45d3978632dc03682028b470ae4167459b926a2092183c30704e613c40ec45938d521a9a2c4c4fd09f6072223bc6a71f1e452c23b86a722c90eee01a80ac805700ac5264025804a0eea08bc02b022d029e01580a6820300ac08041e38056078a2c2c02b0bc115fe0128818812f00ac04b4523804a148a177c02505dd15de01587ce844f009411342ad80560ab21f4c02b07d10c1e015830686c700941b142d3804a0b4a2b2c02b0ac9027e012809e82ff00ac0bf44478056111a247c02b091d0bb601582ec871f00941c74571805620722b4c0251245159e01290a48abf00ac4f044958056125206ac02501a909c60158270894300ac2504557804a49ba139c02b04e501de01580768aab00ac4144553805620422a6c02b1835152e01589908a7f00946f543cf804a0f3a29ec0252d19148601595448a3700acb3b450d80562be2285c0251c49140e0158b3889c700acaed44e180562c9226fc02b2a151346015898a899700aca3f44c780563212260c02b15ed12b601287e88937009491244998056523a24bc02b211111e6012858488eb00aca4a44738056146a235c02b1aa911a601592b288cb00ac8f5446180562baa22ec02522f1116e015925288b300acabd4457804a5622228c025149511260128fbe88870094934443b804a1ca2214c025145d1016012875a880300ac26843fd804a592a1fbc02b2ae50f9e0128ed487a300ac70e43c7804a3b221e2c0250a410f0e01587d2877b00942c943a9804a58921cec0252c3d0e06015962e86f30094b1f4367805654f21b2c02b2a850d86015860086bf00943a4435b80564f6a06bc02501ad0d660158b1c8697009423440db8056036a167c02b059d0d160158aa4861300ac4d042f980562bd2171c02b15c90b760158ae685b300ac57642d580562a4a013c025004d0b360158ad0859300ac56042c380562b3215dc02b15890aa60158aaa851f00ac564428780562bf2142c02b158d0a060158a9684d300942f4426780562b8a129c02b15b909260158ada848300ac567423d80562cd211cc02b165908d60158b32846300ac597422d80562a7a10fc02b160d083e0158aa8840b00ac581420380562c7a100c02b159507de0158a9a83df00ac58941d980562c520ebc02b1675074e0158b0c839f00ac59041cb80562ca20e4c02b15e106ee0158a8e836300ac59141af80562b7a0d4c02b1521069e0158ae0834300ac574417980562ab20bac02b154105c60158a9482db00ac553415980562b620abc02b15f505460158b46828700ac558413580562aea098c02b151904ae0158abc825300ac5a1411f80562d1208ec02b1531046e0158b08823300ac587411180562ae2081c02b156d03de0158afe81eb00ac58240f380562c42078c02b165503a60158b3e81a700ac57740cf80562b4a066c02b1545031e0158b0a804b0094015d2a7005502fe2d181a6815b2424a9b409b885e01a203fc5f704a501ee77e81851fd9013e0038279008901368268feb03824582015d28505924abc03f802b009e4c2c03d8111073e0c94026955b01e64c2c166928f0fb602fc1b3404f809e01ec026809b09f613d403f909f01e600ac0268609045a4db41d0839f064a07bc2ce8f6b0b4e59f2027c07f00f60134166909f27ae556c07885a7009e0294304930b0a560f1c24d8b8f08c9013e166930b022202d402780ac817f268c68240ad805601340dd955b045a10d432c852b248901fe14f807b8b4e00ac02682cd00fe4c2c088807b015a308c05a839f0a6614d401c95972b0502b6015930b022201ec1cf82e3251e1f6414d83c480ff00ac03f80ad08da13ec27a86091b3202fc22d80f51d2a585406681da80ff00ac03f846d09f613d40ff8609017e0f7cb0a81db1be201ec06380f5019b0a6c37b83c505c64c2c1cf40bf809a520a03fc58700560da4026810301364c2c05f807f022252941ef82fd00f622f400380af10c6073c09e80cd0cde05b436b85f70482396c84640cd8056013403d80af039e001c0748068815b00ac985811100f602b40698da1053632741cf8627019a076c171811907890336015807b019e0112056c09b017e19bc27884b700564c2c088807b05b2033406380ad0abe0b0c6758683073e046c6d580f71b49046ea48933881ef1c442ad802b06d22c0464f40ad818e0334985822d005603d41cf8fbf0f761a5422c834526224e8203fc0bf00564c2c1b4807f169e30d495881ff09e219bc61681c7185e156c38882c31802529c5f6407f817e4c2c088807b015a4d9c056807f256201a203fc0ad017e13c45aa84b726160444947859900fe1f745ac8443243a12344bb40ad817e1fcc015930b022201ec2c3836904464ac40ff84f10cde558c45b89551be6166407b811b183e071c50d80ad1841)) (q (ReplayFast.packedGroup 6 0x446c88582792385038e00c81130682038a002c5350a6214e488b910b000a447a077c019053e0f0c07785351a9503be267800301460f0c01f810d00ba061407780f525be14bc2eb8a2681eb31a4089929681df16ac1e140ab80320a6c14f86a12b6a03bc871802f01ea017418e821109ba02aa07ad0e30d4214d429c811322060c7c10840ef98fa12ec02f40e3971a0be40368c7e81830af40ba408584a619440e74057859e0ac406c850880a716cc1ff4043895a0d7a01dc0190182010c01d805309a6114c90485bf0b7a015410587dd0a95014e01d92a706d500ee01d880f0e5e014c22984711512203c001853309aa287c0bf4053800628ec2fa808506364a9426c85eb119603d2021c0030182006451d8043101e014c01d80ef21fe43c49708fcb0bea11ec302862d126e24c443d91e523b21724857829900ae1654055c79b220614cc87e403b88a600ec055800900aa185c22d842f2362544450780788157203c9a98079a4120b3a029c80f00a6181c26789ef08a6078c03c935304520b3a029c043147603bc22980b500aa038a021c043026604ec2fa8a3b00aa11c422d8edb00a601442f580330ac60bf42a0805d121e0c2c07a88e90bfa02aa09dc133008617d451d805700aa3b6c2f580330ac6165418e816301e904ce021880f000604cc1ed826d287241d2099c29b101e12ec51d90f5216611bc10b943920f9010e25d8003147604cc09d8fd30086447447e83ac808728ec001813302763f4c2fa80431d1614cc88a879b075904ee2fa8414808717d44a1887b008504ce354847b03c239ea07aca3b223a254440790f881c741dc13690fe81c30c8c02e40c1803228ec407800900aa0dfc2b78533222e041c217805f026611a2021c23f006a058a018c5ed084208fa00cc03105320062018c0311dda0a7c00c40319eaa17d479580e31ea20384019803100ba070444a80c11bfa1aa47ab80431ea500c67aa85f51e56195c00c83cd01c63d4407080310c42010c7ab8dfd27a64a8c687893912820c348cf891b0a62007c91c851d1e9a3d2474d86b70f863544456403180663d54795865701c23d4c3548727085635b449c897105fa56348cf82a30a62150c91c8f4d1e920e8c21686051cea1ad416b8c151e7500660188f571eaa00647a580e31ea2001c1f7805d000a14c47a640319eaa00647a580e31ea2001c29c83ef00b90066003803100ba00642678eed01ea3d4c7aa80e31ea203843548a351282246c0e2879b0b2d03d60718f511dda07147aa879b01c2010c7ab8597123a21ec2ca401981c63d447aa80070f36038402f80190a723d5c3df80f1119a55743548f531bae04ca018c0e31ea23d54003879b01c203d47a980431eae1efc1908031099e00e469f4031800e3d5c1908f550be6038c3df8f51038604f43cd80e11dda07c40188a7b2602121479540f5800e038c7a881c31eaa1e6c07086a901ea133c7768a35128621ec4ab40f580be07fc2d88e0281c714cc29a805d1eae3d5429581bd1e9903867aa84c50976273c7a88f4b0a6614ac1e184011eae3d340da81e700ba3964003409980d203846cd80f5193a02649b98da1258a29bc6cf4099845607fc07a813b1b32038c0708d9b02d2088427c8d9f058a33a4204809910a6207c0cd837b1b39026604c80e11b3605a407a8c9d00da0884a43821b1b420b4c171413b8132175c18380f501c2366c64e80990bae367c9628da126e607fcb01816900da0884157848d045604ec2cc8da31b3a066c956890d1222215c2f0821b19d20b8c28a8082813303d46c680990a02367a07cc1db000d02666c680f501323684480880501c2366c27b8d992cae1a4431f86390b3e0ecc9b981ff01f21c3438c840b0ad223842148d57077a3e5400a802105ea50741e740f981ea02646d089011b4603846cd84f71b3215640b48c9d044203e442d83af08aa0b8c28a887c81f30384b2b859f091a18e431f8691100a366c47d89110a92151c956843f0a1e367421380f9073a15a204cc0f501c2366c27b8d99193a18ac962883b1b3e1fc4b2b80991b4504ee2d483fc81c3101c6c682ad080e03d46c680e10276050427b8d98828305dc76688090d22595cb21814106f2198c157413b880e002403480f51b1a32740388da12b32157427b8d992cae02640218da310b203d4070872b02ee101c6c684f71b32595c88394930275101e07091cb038e366407a84f90fbe367a070c069193a21f407a8d5702ce0af41108d9d01c233a407a80831b3213e41628d9e81c3101c07092a703fe066c43488271126228c1a7417b908a2104451888f069d024e0bd81470126207a115d4ff2d2208aa223c4ef088e123a277c4fd09de040c118823d018a087a183c69d059d0b8e18382e30c0213e469043fd87fa4cfa183c6011a42182c57982e31a360c1c68b81c71a3a18245c1460b8c02348417184ff19123462300c2e31706180468b806f09fa13dc68c8d1b26364c4c99496571812349468f8a3b0b1a32241c283a10b4e3d42300c80905c6175c68d84f30c0118269628c728c034a5468c409780e2025a2e6c3fb0b171be46d7416b81be05aa268c03b0c010a561f68294818b162c062410189a204020f5c69103d50fae1c685cc83171f740c541d187d60742303d6630785167e2eb859e80870d7402142658fce0992044c0891f25) (q (ReplayFast.packedGroup 6 0x1ea03ec0050d423e1477a8f750caa12d203dc015000a01ec2398f851dea17ac7ba407b80be175c245949b1971017e00f8369002a1a8402f846d0bae190431d8645240648dc9958a6f07420e7c10382090b0e375c99c8901058a0a5403d81db00d202640ff83f7117a22d445b8863111e22a44aa80c300fa02ac5338def1be237a406e81ce815738cc93083250532091429e407d8d42007c1b4805f240601ec5378645074218ec91b82070c820a540ed809907ee22f443181ff2656161c1628901116a22a445b89550186100c034839f1bae4ce477282fd0346175c00a80052cfa562c22c80ed00da0b1c0be84ec80f7017c480801f0c8a480c1cf8dd7267229bc2eb846d06d2005400286a11c7601ec08184f3026204ac2ad811080f7005400f805f000a38ec3229203074218ec91b82070c820a54480932b0a5611e477285870346175c236835d00fa02ac03d8f9d1f4501ee0c2807b1de6093c48740ab815613cc5d58bd7018a2f42055c11d050249ac0b6407d816e12f4264915b1ef201fc822405f8d621714104920900be007c1cf85bd27ba58d42fd899713e210ec2cc890106c6441c8ed80f480bf1744357801f06ba005400292090c7218fc3a785170af60d2c9b982af077a111c0ff81db08e6001c17782c505fa017c50295f12d161344073856108de3dbc2f58f6880bf1ac429585bc803f0b2c02f801f0bae005400292e100fa188c00f407d88d613cc059401f802a007c83188090b7a174405582cb000a017c29a813325c1007e2e8801500be01f40b086b100460b2c00f92010b7a240407bc599088d01f60028e3b25c249d403e84e9049a0b2ca58847d2571005609d80f7002a1a4409e825109d504f63088dd7071e007a09dd657002903de00a80f72cad04b61478073023903de16580151012175c34880f70c721d3c31f8c5d0ad103de00a85d7058a164434883a102760c9407b812c8277005400282a10ae6505c0f58723073d04b64e39333220e5074b0940f78c1e09fa00ac0150bb204ea043c25301ee06c40b482e68043334c65082cd19262fd40cc8cba802b00548d880050596008428484a105420f340968369118a04f431086450c66271c386872b010e067c0b1818b09e60264ac5948c831706ec147818b0599058e64f8b6f03163312043d1b1000a04f435786b1118a005432082a1025a19144e3845d0ca618cc39582c50a9e1c3401086210b0e11b419882cb031a45b428484a106660c941e683fb07da0da417e86a102c6021c08181a7175608b45eb81991741069e3228621034e087c11a818b0471069e002806d016e07942938ee91df6120c35c85f705223bc43e1887082072d5462c8c2d18b6314c4ef80dd0205021e25084f3034e021c098812b0286062c08841a7835e09240d481a70317156ca46408789e61284204868b01da021c08c811d01e60a1c08d87f102d21222043c46d091a0fdc45e88b511b6223ca2f92610a560014043826b03ca267477984c91efd021e002826b010d058e250809903fe01a41fb88bd116a22dc43188a912aa030c0b180ed0316072c22c948c8317100c17e82c702d227646fc82fb1af1058e0e7967d0b0637ba061cce719f21db49758df325de1fd4061413da4ea0f5203ec00500f9049e00294d4802b20240968021000a46c415082cb024e0e4c00a92750d660a74a549106824f04b4010800523620a8419989c7024e235431c813c824f46c400282c5024e0a8409689c700420ccc2318347283e04f609686af0c7e178a096c13b025a00564048014825b191451d805f025a0b2c35885bd0a6a04ca010c13d1012008400ad68b002a12ac2574021804204f416588090ba249d447588d111be238414e818b002a4b7c3af935b088104f609e813a8283019401d413d94760084322812d05960e12010c2cb07420e64401872111c212c400a802105b604f204fd401013d04f616583a110060e6439088e10962008446f800523620a840a0813d2c8626d449e844f118a2ebc1ff413d85960e8440183990e42238434783c50d5e04f20a9d683000d050616582c50a9e050447088030741050616284b100364afc8d8800505420a74473919a827b0b2c1d08399100656f209dc37b2baa23aa096c05f000a04b2099c00508d64bb42798a0716dd04b60588002824f0984800825e81eb001415040a194521aca002c00508a6068c002c2cb014203d4322800506ba00e41d0410d8b360afa07ac0a113764caa077c8030726508a050ca6f0142134c99540a1800a0b2c0508493073d028607782c506c21274086803f06c2001414f82cb0aee02841e182c501de0d0c07a81270742284411987210b75049e2198809265614ac35994010a6619ac45740f588da1a840038045009e21542f891a110e6464431885ff23ea417c8468395210903be002829f058a0b2c2bb8361007e0434057843d092617541cf83a123ea0d0ca9882fd01de001c022804f08e650840838871024e46142409349210d03beac8949717d5038e21780588157200c162812d248e1c84011875c800b0014311857526550016055800505960b1414f810d24ea5004995855f062614cc29a81528157008c00282cb00720e12002c29f021a03bc05590ed2202001402e80e30a6614ac001911f2216210c91340e3874a01748768019222e070c07180230a5e) (ReplayFast.packedGroup 6 0xb8c1b292b701a616f42df81790fb6082404a404d8a0213fc0f38085085e01340fed20905c5079e27c84ff2bf210bc69a40859a4e4ca46968085263e0b8a042c501120203fc27f8d27254e0a94605404d810a13e428084ff03ce34d40e393ad0a02079c27f808515e6240469f92a703fe104cb0a84f91a6a071c69b92bb1172258445e88b30e2222d4112840303fa147c89b8d39053e0ffc2cc93790a6201320fec6a90d461cfa042d2a7082613e427f8901052a580c2c38c8900d234fc69a81ff010a071c95d8d37117a05a443181fd0b6e166469c42958a0213fc6448d2685273a0c12f40578c56015a148cc43187a240c5a84287823203e427c84ff1b564ca404c427fa6a600f2120d47307e606da095c12b09e6049a0e4c0b50392140427a824084a70db40d142398b860bda101c0ff047218ac12941fb851a594a07fc0ff178506de151816081ff03fc13f80ff06d201846998383196d03fe10180a52412365c4c788b5115222e44418287196e174c27c8dd501fe379c1cf92c51cae376c12292e902c20d347418ec51bc235dc13e82d1076103fe2e9828701fe0e4c6998805040602949048d97131e22f4431927d2c06311437d8587036e07ec9a240ff900a080c05292091b2e263c2e984f91baa002465b88b5111e22e44518d6102ce0d3c67b869d01fe49f42d0834d11120f6400342878012174c00c427f93a632da139c21709e203b2138cc892d15015e1cd80b4800b001402b4097800a025a136c0050b11098e00285a284b7001412d402b800a00aa08bc005022d029e00280a6814b00140524261800a177a12fc0050ac902d600280b484a70014289416b800a05aa128c005081d05fe002817e849f0014139424d800a1252068c00501a1092600282708473001443f4235800a1532119c0050a9508ae002950684530014a15421f800a22420d9c0050365086e002851a842f0014aae41f1800a140a0f7c00509c507ae00284e083cf001426f41e5800a132a0f1c005098d037e00280de83c300144e441d3800a11a20e4c00508c907160028dc8838700144ea41bd800a58020d8c00508c106be0028e3c834f00144e241a3800a38da0ccc00506cd064e0028358831f0014931418b800a19220bec0050c9d058e002864a82c30014167413d800a0d1209dc005181d04d60028d12826700146c3412b800a36a2094c00517c5049e00281d2824b00140e4411f800a04d2088c005186504260028b88820700146a240f9800a36ea07bc00516b503d60028cfe81df001409440ed800a047a075c0051a9d03a60028e2081cf001462b40dd800a359a06dc0051761030e0028db08167001463140ab800a34ea050c00517c9027e0028dbc813b00146b44087800a340203ec0051c4d01ee00280e880f300146a440778b7e4df42de405f82124cb201ec00500f100de14f85a90b1636bca4492ff00ee005c01b803d01d6538c02f820b0b8101de6d785a925fe52242d8858b26260d6c06d849901d6027430b94e300bf00146d780230d861ddc38186d70b524c143de94890b6220042c5921b029e0e142a5801900ba098c03b94f1132615440e1947480030c14000401b8036096414b401f803e56b2010c6f90ee1007e3cb8015984e3bfa002cc7d003e01f402f807b010e0e5cb2b82d3013e155404f807d003e021c1cb82d300be595ca74872f00f60bf40108015000a1a8438092d51ee211dc50e80330b9e183204fc07d003e021c02f94e900f61c04afd809f058a03ba043c07b003e0b2c1cf80a1010e02ca050c01f05960634162807b0142150c05580b3901249f402f9657059601f4995819301ed02ae02f848a8143202400f82cb031a01ec010805f013e0dd491b843304121acc60988ae813f008402f8015000a049cad689890a5614d429986a7098611fc7b986ab1ffd021e03e80052672524c233872b086610d41f382930a4501ee034807d00be007c1b488092cae027c03d83970726026416283c9010e37040f78cf31aba1a2ca2e927d1485021e03e802100be156438086e51bd213dc0d8407b8042027cb03807d0ba2021c03d805f2cae007c17e82cb073e02ac16282cb0042202493e81ff0ba2017cb2b807d003e4cac0c984f70b32290c0739235000d027e043807d00be007c901923705a629bc0c68209073e49d4245949327da441c07c408780d2007c03e802100be0da40328473030a0b2c04c923714de0b4c995820903fe0e7c2c392750916064ca498e5127da441c47681db009e324203ec2cb003e0e84401805f073256f437e86f1115e239a010c021002a001471d4021824a008400f808705fa0b2c0c6801500f90086010880300be02842394087810e11cc01082cb003e0e6402f809e810f007c1b482cb013206d4010808507ee22e442b880300d2017c8c681690d66063c347868d078e34da042c3cd0b16585203dc05f002a001405982c28043007c03d82cb07420bf404c839f031a030c2368381036a01a41b48015000a1a8403e82c5010a09f415083cd064a0fb41fd83f70b3a22f4043806d033e27dc66180dd0041021626b80ed039602148fb884a81db01b40cf8c6b109647dc44040c3859611cc2e8801f002a0e8417e807c80f70b1403d40b3881a072c31581ee8157017c00a80051b8237bc3158f8f1df217ac7bb407b8596007c0c683a105fa)))) (q (q (ReplayFast.packedGroup 6 0xb0403080f501de24cc1b4822101ba059c123817b0bde02bc27e811726120714ad684cd0bd63c72039c057033e01bc17e846d001224040b0802b04a201cc1118389003210741cf88bd116a22dc43188a912aa01f41cd820301de02340039619053e0c541f680b322da04cc3b6813f10c24baca62885f0f3d02361ef83d301660694099408781de006417e87970f2a001cb0c829f062a0fb4059916d0266043ca6292ea80fb11b40048057033e00ac039838900320e7c0378223120209440be8a31048a0234043807c811b0e24111841d1172215c22a81d70a0203a2043cf8f1d8a283419480070f2e3e42039c0790a0204a202bc06f05fa11b4004817d00ae01cc7c880ab00323e3c043816100560e7c151808d013a1e5c022829f053256ba04ec07912020282046c3430ff200642ae83e90446243c9f188711172461444c885712c20c3c0c887471e820594387835104ae3c8a043c05708da05f400480ab00323e3c0398f9100de240420f8391000e1e5c16080d3013a021c11080ed02b2023413340d380f2028628080a0810f015c2ae809d02ce53040c887c70fee214c04380ed111e25a412380b4813b02742808156815701bc1b480ab082606bc280846a80e701bc03980d300f20da40308501035d034e1b4838d01570184015407380ae01bc17e846d001205f400c833506523e3c7888f410bea00d4090824310f2213c1df940a80df11b4004817d00de034c0398057077d01ce037846d001201cc00c83a1083e2404055807d80fa14040a840ab88da002400383a1009a0f841eb80d50736087c055813281ab01341f0846d001205f47c7879b1f1216ac0f140d388da01bc004807300320e8420f8007009a240406980a107c2599407b406f809a240404b80710736067c06a802b01a61574037874502b10356038846d045e202c0f2929908e5034e280807880e70134236800902fa0e14069816b00f201cc063c501012d01ce18c83171f2214dc788407180e201cc03c4097812e02d2061c0f104e608f205bc5932b5902660158115009a056c1b4896307f249f42d580d50fb645ec12c8160810705bc0b9856703d100ae0158083026a0264102806d174d026609a8071025900ae041811102fa036c0d98f83016e24040618099256e058407c8f8900564a7c063850101fe55c461440c781e6031c2c681428057064c015855d14a903e604180f9016d046e0b0826304b6273449a85e90b59046676581608223020c40280b70b7a03e62d380c30131036e0418008818713ec27f8204816f020c05280b71912049c27e8098816f036c0938083001204d4052807101f205f40d983be813f21640b0829f05320a8c2824083810610bc04c4083a54e04ac041809f1202071c09b84b7186204d425080b709fe11ac0a1811901e6046c0cc80c700f2189c337855b0ae21dacb0d8feb037e257c3d140b7826a049c06d8111018606bc07c806d016e156c001818d1de904de25b8577090e1a740b04083896e027cb01853302c2020c095c1370255020e402935301060344ade409f857a027a09bc4ff0bc9027e0a692a70942240409a82870b32053c04f813b027a13fc03c409f826a049c0d780db013e030c0368136829f0a1c09a814f024e06bc06d8111013e030c036858f0dbe156c01d8f81009a4e34273414f826a04ec36f804d026a0584747813d00f22e6c0fc8b4e827b04f427f811a827b19bc962855b0286163c8b0413b976a03cc9628db4826b02d41478135085e02d464d8501051d04d627f8c9c81d727340b040578e5e015a006c00d01d504c619d91730099049618b804681c3016c070911e823b0904854410986524d5a081c339029e0132080c33d06020132075c33f0099034e02694cd03d9033605a83d103a503066348341009902ae2d581d080f324041079209015601a403c80cd254e04c4062811c8157322409e931f023a1fec953813100f203340b680ab009a0d944ad81cd018102ae98f80ab082e083a055c16d023a4a9c03c80cd0262073495d4079a54e04c4480820f00f201341f0813d057a16640ba93092c060474250836502da1b8436f871100d24fdc217810080f34824480820f254e04c4055811d257622d4447807905021514391827d01a501e6480820f254e04c4055811d257622dc4aa83df027a06a4341807902da0c0c288806881a705c409e81a90d0606ec12382aa815702ac060c901041d02ae09e80ab03ee13ec27a8069253e08b2055d2a7026204f42178069049a19bc2c7869d04260b0408e84a107be02ac97388050eca1db4467834d050102ae95384a1023a06ec098813d02da11ac313837714f101e645a813d0fe627fc38880c0809b07f40268109254e034c48080eb02760f7c0bc88b9117a049447b88630156163c9c38861032a066c09a80790f0a166415e85810206143c9b5960315e505e648080eb254e04ec1ef87f52bea034a092c42f024904260268108824b013405a8125009a029413680aa824b04941c4810901a614045c241259912104c1d080d3007601c402680a481a7013409240958aba000a042d22d004657aa026c04d010a2bcc48092092c064dcc64482f905c616640bc809503410216904804d010a0b6439782d506ca06e204ac0c501a502160268085034209b40d881c705b90216026890105f21cbc98f82bd0b4e) (q (ReplayFast.packedGroup 6 0x88c00e9291117a218c01c804d100a1c0428a84970956033c062858d075650641c382c2807302d43fd8147088a033c15e826f0599007600e803900ae080201cc161003a2404016819f254e00ac1c68223016a558c45b895502b211d4154842f0586041c37080c51cd201340678e8f0509007600e85ab256a007605a8501003a0b8400e80b509fe0334015819f005a071c65d81612c3a0faa00ec0b50a0200742178bee803b02d42808901003a10bc07f401d8b4e00ac05a8501085e13e46569329003a32c2016c039085e00b201cc079016a14045b5402d80f202d427f8068803b14942468076802f400c1358f1080232ecc5ae8be7027e2e8a006c5fb0072062c0c784a7003a005c0088483001a48240b0838526a60afc001821524b600b2006c00d053e17ec01c818f0346129c00e8017002228ec1f98161057e142c105896309ce006405885bf0a6a020404d4039801a005c2fd8023045600e41f683f302c24db4b019377041622241328535020100e600b8085001a2404904936d26e6025c0b080170bf6008c115800d26da201419b820b0b8e08e4444401d853200360118017003a57ac006803d269a081c9b6400da41200e40b08017003a17ecb019377073a07ec1328535001900e625c801d803a01042fd81a3094e063c00b8011090600e490481610952115c4b1403980060104904816109524d4c021802d885e05fa00ec0230182005e904801102c2007400b835d005a01341d083990eae00e402382a11d7a094c15a85c70809011e480937307fd00e63ab80110bf6110c1448517126a0182016c0390022058400e835d0bf628ec023818f094e062c0d3839f111212a408c833f005a0b9421a8418808f011c008848302c24d4c00e801706ba0da42fd87570c7a1d3c0d6839300960514134836d0a0e1134284805280970e4c0d6816126a60da4175804b00a7580c029842f00f9014e2c3802b085e16640668249049a0234029805f03d61494a1685b7020a136c0e7405f8fea031402f823109e201ea02fc06d021d014e0ff82ed023e13cc073404b87f2142415a888c808f00442419339073e5814104936c807300e4105936d074100e600b816105660a8415b8215041617ec192936d03164dbc4e3401d803a005c19882a1014e0c9c02085fb24120584145937f031611240ef401da4124dfc1d040178022120c1ae8a3b0922038c008848306ba28ec248804d053e3af400b9209007a4d4cb0184d3073203341a88062802f0044241835d1476124490483a08023008c0be8011247a57ac04a8101100a09c42e39643002e0bca008c011012a28ec00e804d0072034480b4039807200740be8757012a17ec0b180d10c6a14ec0f986d50afa47fa01cc01d02fa1d3c3ab80112412013404a8a3b01a2098480b843122461ecc029401d82fa1d3c3ab9209012a17ec01c85cd008d00460be9209012a17ec00e87570e9e24040088039008f0e4c0de81c302c603441308635008e0fb428c96030e5e15e4272824e808f0cfc150816105120ee49de95530a5210f2008c90101fe00449048229012a28ec026804b01a200ac1ee8007008e46cc8418185064617d4b2e8d528097012c480817d003a1d3c3ab920900a702542fd816304c218d422783b7002e04e41ff85b50879012e026817d003a1d5c90480950bf63af414c803d02c618d490f8398803b05f404a80c1020257ac91e801d01fe1ff42e683f1213a1cda00ec0a524120254008801d01022e9c3fd8079017203041e6841b1172228c08082d102fa1e24025808b066e2eec5c8836f266d012e08082d100be030200ec09502020b440608a3b002205f4904801906e6013401c85cd27be0fb40258187200a0a647898f01036e4842008c17d2412025451d80111f0e3c34191804d0b9a03fc7868f870646027a008c0a501a2004410084f904fe32b2008ca3b012a08a4904817d00220da402980a5005653f445a82230ff6100c06890910eae17ec0b1863504c2070c3a7806d00d656c401e801d05fa00e41c985cd098203fc0b3866d0cde21b47d684730612176c9a9855303b20244049405381a2029401e807909f24d4c5dc401d895201345128a41089e0a7c44483b72916005c00e8139041610f406b80530bf1004678f801116d5017e9ef83ed0095004608082d100060304052818300b600bc14f8299002240348268f9f009a017c2e6866f01fd02060c4808080bf17dc121887523ca21e441e8871233e02b411d93af27664f4c02f4095812a05f204bc207133102560208270811b05a40f88d6280fb085c061407387be240407f401f803e560a037d5e903a90186a7b814480af11b40be806f00ae025c038839b033e01840b0807300fa01e4235809480fb031c02b4073805601c40cf8097073e1404038846d00f2112c16681c903ca05dc8b7935308e610dc24f845f29b209a2030c0970fee01c448083f305820184022893306d2031c03c815905760b242ae87130d0602f43c6909280af01bc039806100e60b04236800900e6107c003807d02fa3e3c037839100ae0234480809d02a21434337879b1e46072c7c484d3022d0276236800900e601f40be806f00ae1404046c19f01de04a411083f30582018449980f506d203740b3824702f63c8c2f780af022d01f60398057033e01bc17e846d001205f41cd80df07e6) (ReplayFast.packedGroup 6 0xa2415a828d003e4b8c02387090b4a0f6201ec00d00160a8401d80a7000e000c004803d05820a2c146802b003a011c4c4839f1d8a011436b83350bfa005c2ab81bf01060a42022c00d0006002419f801f008203fc84b853e80770134005801d007600340018279008e55d4019c5390001001e00582a1096e015c02280a7001a00240218007003a0bf439789892b5a00cc93f887910ea479402483352bda005a024c0092b5a005400f861522ed0116005804d0076010e038801c8077000c00481530a720012005c00d19120a640218331066600248b682fd0ada090c43c883d07f6142401d800b003900ee021829906620ccc01d850904be4d4c1fd841f06d207bc4e385a7005603fc1e683f7117a22cc2df85bd09aa081c10487db091a441c956825b086e011425184a508a10116052858509f2373a01dc00922da0bf42b6824310ee251412f82a300ae0e4c00e8071005a00ec8bf95b2808732248cd403b80123dac23e803a8017015c052825f041a107c01583cd06d20fdc45e88b300120cc48b684b7008a0a4c34e85e700860914266800b00490116b1c8a0c808703fc149869d0bce0d2424685530b0a4ab40368bbc80773dac237847b1ed900e600495370b921aa479a40318bfa00fc0018009099e0f0c051932f087248a4297857f2a72289a017c5331d4d00b6001800901123e3c7898f4307c63e12014c00300123bf47738eeb07c63bd2013c72705323ce2008c023001a0042011c0030602008c01640118a72003e00180e52c91002e3548efb01764ecc79b400580060024003831d060a3c0a000c003063e0002001d20900160014026800d001e14bc29c829f00720044001804900b900460068005009a002c0078539053e14b40214003801a00e401d800300ba0e940178081063a17d411f804521ca21e4091884f029606d41e1803121c5003e0058005009a003414f81810021002e002804d001a002c0078539005200e4013805d003a012618e8046804f0014005800f00521b2429c804d001a108c00e8027046e0adc08440298bfa003410e841f044e399c91685dd00524ed2007c00b157e00340078005009a004621880470039003e0058005009a107c00783f51ca9002e002804d001a004429c816100162734021c01d004f011c18e80168017004436485fd02c20514151802b000a002429c916d0a5e0134006821d053214cc013801d03560df45c09325007601740e0808104f201c4005911b21664424033842d0246065a013c9010fda01241db888904aa0ffa008c005009a0034004801102c2273400e87a7008d00460088005001a058414c839906aa0d4c1a88027008204bc29a80fb141e51141da94cb0965009e008800507320d440068009004e005400e4027802200141cc8351009a0034191801700390046002800d00860014026800d001e01040b0829900220ae409780fb0656057c05481dd08210046004958d0039003e006800906e6038402d805d06463f5c1e5911c800b0044002800f0652486a007c011001a0014007801d008e0c9c029856d08260bf4004829b058208dc00a80172b5a007ca4b91cd121e00d40568877128a22c40ae83e50e6a06d41e186a6801f0154002c02706520c9c029829b02c20a8c015801105fa0034004801d008e003c8fe8e5b2bf6012c00295592812092a025c329001a57ec0b082b705720a6c1e1866909362014a04810d2b820d8410384d32bf9003e0048015002e56b48e68035121e195c4388879233e213c8cb8283001e50ca013c05300220bf40068009003a2e0402f832f004e06d4a21852f013200ec02e82790102446c88485f50291009e008805300be1c1c02983c3003a0034004801100be17f4364832f02c2563415c8b81008e00ac01f804b295a0ba4226917f04d2097429782a7004e00ec06582790102186c353806880bf0024006801d2b1a011c01582fd018204bc3e0853507864c94af2804b25260a9c01d8113005e09e488d860321fd012e290804a80a7004417e800d0012014c20982c100be0c9c194811722da15b400e8243008e005c00f898910ee06fca80405f80a60156008921a80a70024029832722da0bf4194800d0ada090c43a91e510ee251400880eb003a011c00a95ad003e20dc0ae82190c4e1c92029c161002200740068009139a5632028c00904ee09d479a92111f1d004619282fd001a0a7c14c83f302c20a8c008803b003a013e00481ab04f2446c90890b280230fcc01583f907f60fb41968325001a0b443af801d07120e2c008404b800e16e400c40478012013a00bc009002d010e026802b00121d7c08a8019003a51d418f80fc802f005c13c8c0680730c44092402d85fe55da004c0090039009613d95d707ed002601280650012003402a92090056063401d837f04ee0e24392809a804b4824012818d02810096006827706d227cca1c8051053e0114188804d24360da4015816104660e2c1c483710fce00942d78b96803b482400e9373003a32240168901008600e46614043805600740b0802d007207fc066916f091a580c2928599197900e627f80b4805b0074402802d0056088c4808039008611d42178161016a00ac94888b712aa0564161821b020e39a497380cd050a1d9434e9353069a590c8bf4043a6e6007201cc01d26e60804016802b1202056423a82a9016a))) (q (ReplayFast.packedGroup 5 0xd841e082488023001400e800100210026006804d00060024008829b002656b48e685f50cae00547f0802f067e005c01892e3006a0eec05b8210802b003400491cd2b5a00fc023800700060d841e183c1002a14d401b930903b607843534015800e15dc04783c300120034ad686570bea011c0268003067e005c299803505be4b8c79080ad097e1a9c13c8f3e8027004401f829b00ae0034023804d000e000c00a836100260f048dc85d5006e47d416083d8802b00fc14d80031fc216c40649399005e0cfc29792290afe00541608425072202fc4934015ab360582009c00d009a000c00483c300260cfc29885ca80270f0c00680090a5e172a008c2a1009a029caa88009001a56b44c4927f10ea479443b8945009a001c00883350992002400a95ad106e011a008c00d008e005c0df84c903fd00160068001009a0fe420f8161053e00741518299066200248b683330ada090c438919f003e091443b894506d20f3401583f71172220c0038005072645fc00982790036010c008401b8012122c239401380060024016850504f600a49088f391e520f8c7804005883e058414f801d05460a64000804d066200248b683330ada090c438919f003e091443b894506d20fe41e6802b00ae0014008827900521324016401180120094178872502160e9c8b2807f22d5001614f801d083e05841518001009a0cc419989c706860da4015800700d201341fd8251053200248b6856d048621c48cf801f048a21d48f28877128a21e441e889907f20f341fb88b5115200140088279005a141401c80270d521cd404340118006009401e806d00e90016004803b02a9000600e80070006002417e8011000a0164150802106ba094c000815304d6419c158856b0c2619dc075861f248e004c00d8423261a1b9a010c0050066011a008c00d05fa004420f81610006010429c8315073214d405495fb29961c840108999075201bc1ab88888023003417e801d002217f420f839928761be43a9874d008a14cc9414045883e058414c829f00060ffc08d94ef243e17a200cc299003100160018ebd000a0d7413c9574803f002400f403da1524304187900e807700248b682fd00060674a6286a900763fd41878fa08077000c354811d1f81007e8e695ad28e62622008c0030012516413c86be800f10bc003801109a6580a008c0072412015c14f801d02fa011c06c802b02c2133c8b7807303dd001e0018007002207d400882fd000e0a641f98161054600740068019801206ac028804f00310046003804d00220074005c00904ee09e400c400780160a8401d80a7000e0024006803d0b1608d41cb80ff003a) (q (ReplayFast.packedGroup 1 0x1e00080030262001614f804d000a0a8c00c801c800b0fcc0b04001800a0004026801d000e000c006804700120e5c2c5801105361c0419f8fe1007e) (ReplayFast.packedGroup 0 0x3400e80010006002c00785390045000e00680070a72000400180050205)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36551 : (runProg 6 (evenMask 217) (s36551,get4 s36551 0) p36551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h40 h76 h82 h84 h86 h88 h98 h104 h106 h108 h112 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s36551 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 (R u112 Z3293 112) 127),Z7062,(R u1 Z3 1)⟩,⟨(R u15 Z735 15),(R Z4246 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1553,Z5091,Z1553,Z1553⟩,⟨(R u49 Z2595 49),Z5814,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z180,Z3505,Z7342,Z180⟩,⟨Z1038,Z4686,Z1038,Z1038⟩,⟨Z1838,(R Z5236 u84 84),Z1838,Z1838⟩,⟨(R u63 Z2814 63),Z6282,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z349,Z3727,(R Z7665 u118 118),Z349⟩,⟨Z1291,Z4848,Z1291,Z1291⟩,⟨(R u40 Z2049 40),Z5507,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u106 Z3007 106),Z6733,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z574,Z3883,Z574,Z574⟩,⟨Z1407,(R Z4966 u76 76),Z1407,Z1407⟩,⟨(R Z2344 u111 111),Z5697,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3164 127),(R Z6874 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3328,Z7109,(R u65 Z28 65)⟩,⟨(R u15 Z763 15),Z4386,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u88 Z1647 88),Z5132,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2647,Z5860,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z226 65),Z3572,Z7394,(R u65 Z226 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z4745 u76 76),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z1901,(R Z5262 u84 84),Z1901,Z1901⟩,⟨Z2859,Z6482,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z414 1),Z3763,Z7697,(R u1 Z414 1)⟩,⟨Z1307,Z4868,Z1307,Z1307⟩,⟨(R u106 Z2112 106),Z5539,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3051 127),Z6775,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4011,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z4994 u76 76),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u106 Z2379 106),Z5723,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3200,Z6898,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3392,Z7144,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u18 (R Z888 u17 17) 18),Z4490,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1770,Z5154,Z1770,Z1770⟩,⟨Z2685,Z6026,Z2685,Z2685⟩⟩,⟨⟨(R Z271 u22 22),Z3620,Z7487,(R Z271 u22 22)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4769 u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z1933,(R Z5283 u84 84),Z1933,Z1933⟩,⟨(R u49 Z2932 49),Z6615,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z462,Z3816,Z7731,Z462⟩,⟨(R Z1340 u82 82),Z4896,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2192,Z5563,Z2192,Z2192⟩,⟨Z3093,Z6815,Z3093,Z3093⟩⟩,⟨⟨Z689,(R Z4086 u76 76),Z689,Z689⟩,⟨Z1493,(R Z5019 u76 76),Z1493,Z1493⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),Z5753,(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨(R Z3229 u118 118),Z6968,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3455,Z7304,(R u65 Z130 65)⟩,⟨(R Z965 u84 84),Z4579,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1809,Z5182,Z1809,Z1809⟩,⟨(R u113 Z2739 113),Z6147,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3691,(R Z7632 u118 118),(R u15 Z308 15)⟩,⟨(R Z1261 u17 17),Z4811,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2015,Z5418,Z2015,Z2015⟩,⟨Z2983,(R Z6703 u118 118),Z2983,Z2983⟩⟩,⟨⟨Z512,Z3860,(R (R Z7844 u108 108) u118 118),Z512⟩,⟨Z1389,(R (R Z4922 u76 76) u84 84),Z1389,Z1389⟩,⟨(R (R Z2264 u42 42) u48 48),Z5616,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R Z3122 u108 108),Z6835,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z712,Z4166,Z712,Z712⟩,⟨Z1519,(R Z5049 u76 76),Z1519,Z1519⟩,⟨(R u113 Z2533 113),Z5782,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3253 127),(R Z7011 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 (R u112 Z3298 112) 127),Z7070,(R u1 Z8 1)⟩,⟨(R u79 Z743 79),Z4322,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5104,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2608 49),Z5825,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3522,Z7349,(R (R Z191 u76 76) u84 84)⟩,⟨(R u86 Z1051 86),Z4726,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u98 Z1860 98),(R Z5245 u84 84),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u63 Z2824 63),Z6290,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z364,Z3733,Z7675,Z364⟩,⟨Z1295,Z4853,Z1295,Z1295⟩,⟨(R (R u40 Z2054 40) u48 48),Z5512,(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,⟨(R u106 Z3011 106),Z6739,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z585,Z3915,Z585,Z585⟩,⟨Z1411,(R Z4976 u76 76),Z1411,Z1411⟩,⟨Z2356,Z5706,Z2356,Z2356⟩,⟨Z3177,Z6878,Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z35,Z3351,Z7114,Z35⟩,⟨(R u79 Z787 79),Z4418,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5138,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2666,Z5891,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z238 65),Z3589,Z7420,(R u65 Z238 65)⟩,⟨(R Z1150 u24 24),(R Z4750 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1912,(R Z5267 u84 84),Z1912,Z1912⟩,⟨(R u40 Z2871 40),(R Z6515 u108 108),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u1 Z426 1),Z3773,(R Z7703 u118 118),(R u1 Z426 1)⟩,⟨Z1318,Z4874,Z1318,Z1318⟩,⟨(R Z2135 u97 97),Z5543,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3062 127),Z6780,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4030,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1464,(R Z5003 u76 76),Z1464,Z1464⟩,⟨(R u112 (R u106 Z2386 106) 112),Z5729,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3209,Z6920,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3397,Z7162,(R u1 Z92 1)⟩,⟨Z923,Z4518,Z923,Z923⟩,⟨Z1782,Z5159,Z1782,Z1782⟩,⟨(R Z2695 u84 84),Z6054,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u86 Z281 86),Z3647,Z7575,(R u86 Z281 86)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4773 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u40 Z1940 40),(R Z5290 u84 84),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2947 113),(R Z6655 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z480,Z3828,(R (R Z7789 u108 108) u118 118),Z480⟩,⟨Z1361,(R (R Z4904 u76 76) u84 84),Z1361,Z1361⟩,⟨Z2214,Z5578,Z2214,Z2214⟩,⟨Z3097,Z6820,Z3097,Z3097⟩⟩,⟨⟨Z693,(R Z4110 u76 76),Z693,Z693⟩,⟨Z1497,(R Z5024 u76 76),Z1497,Z1497⟩,⟨(R u49 Z2510 49),Z5759,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3235 63),Z6973,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z153,Z3463,Z7326,Z153⟩,⟨(R u18 Z972 18),Z4598,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z1815 u97 97),(R Z5211 u84 84),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2750 u118 118),(R Z6163 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z317 15),Z3697,Z7639,(R u15 Z317 15)⟩,⟨Z1267,Z4817,Z1267,Z1267⟩,⟨(R (R Z2027 u104 104) u111 111),Z5455,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R Z2989 u42 42),Z6715,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z519 15),Z3866,(R Z7849 u118 118),(R u15 Z519 15)⟩,⟨Z1394,(R (R Z4926 u76 76) u84 84),Z1394,Z1394⟩,⟨Z2300,Z5651,Z2300,Z2300⟩,⟨(R u63 Z3126 63),Z6848,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z718,(R Z4198 u84 84),Z718,Z718⟩,⟨(R u86 Z1528 86),(R Z5059 u84 84),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 (R Z2540 u97 97) 113),Z5790,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨(R u127 Z3259 127),(R Z7028 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3320,Z7081,(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z748 79),Z4338,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5113,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2623 113),Z5830,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3538,(R Z7365 u108 108),(R u1 Z195 1)⟩,⟨(R u86 Z1058 86),(R Z4736 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1879,(R Z5249 u84 84),Z1879,Z1879⟩,⟨(R u127 Z2840 127),Z6339,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u88 Z382 88),Z3741,(R (R Z7680 u108 108) u118 118),(R u88 Z382 88)⟩,⟨(R u18 Z1299 18),Z4858,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2095,Z5523,Z2095,Z2095⟩,⟨(R u63 Z3024 63),Z6745,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z590,Z3978,Z590,Z590⟩,⟨Z1421,(R Z4981 u76 76),Z1421,Z1421⟩,⟨(R (R Z2369 u42 42) u48 48),Z5712,(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨Z3190,Z6882,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3357,Z7119,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4434,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u98 Z1750 98),Z5143,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2670,Z5959,Z2670,Z2670⟩⟩,⟨⟨Z249,Z3602,(R Z7429 u108 108),Z249⟩,⟨(R u88 Z1156 88),Z4757,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z1920 u97 97),(R Z5272 u84 84),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u88 Z2903 88),Z6531,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z446 65),Z3795,Z7720,(R u65 Z446 65)⟩,⟨Z1326,Z4880,Z1326,Z1326⟩,⟨(R u106 (R u98 Z2171 98) 106),Z5549,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z3074,(R Z6788 u108 108),Z3074,Z3074⟩⟩,⟨⟨(R u79 Z660 79),(R Z4050 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1473,(R Z5009 u76 76),Z1473,Z1473⟩,⟨(R u112 Z2390 112),Z5740,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3216,Z6929,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3420,(R Z7168 u118 118),(R u65 Z115 65)⟩,⟨Z937,Z4542,Z937,Z937⟩,⟨Z1788,Z5164,Z1788,Z1788⟩,⟨(R Z2699 u84 84),(R Z6083 u108 108),(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨Z288,Z3663,Z7604,Z288⟩,⟨Z1235,(R Z4778 u84 84),Z1235,Z1235⟩,⟨Z1959,(R Z5301 u84 84),Z1959,Z1959⟩,⟨(R u113 Z2956 113),Z6671,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z491,Z3842,(R Z7809 u108 108),Z491⟩,⟨Z1369,(R Z4911 u76 76),Z1369,Z1369⟩,⟨(R (R Z2237 u108 108) u111 111),Z5586,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3108,Z6825,Z3108,Z3108⟩⟩,⟨⟨Z697,Z4130,Z697,Z697⟩,⟨Z1503,(R Z5031 u76 76),Z1503,Z1503⟩,⟨(R u49 Z2518 49),Z5765,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3241 63),Z6978,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z160,Z3488,Z7331,Z160⟩,⟨Z979,Z4618,Z979,Z979⟩,⟨(R u40 Z1824 40),(R Z5222 u84 84),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2774,Z6234,Z2774,Z2774⟩⟩,⟨⟨(R u79 Z331 79),Z3704,Z7652,(R u79 Z331 79)⟩,⟨Z1280,Z4823,Z1280,Z1280⟩,⟨(R u40 Z2033 40),Z5463,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u106 Z2994 106),Z6722,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z551 79),Z3875,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1399,(R (R Z4931 u76 76) u84 84),Z1399,Z1399⟩,⟨Z2318,Z5661,Z2318,Z2318⟩,⟨(R u63 Z3139 63),Z6855,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z722,(R Z4211 u84 84),Z722,Z722⟩,⟨(R u86 Z1535 86),(R Z5064 u84 84),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z5795,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u63 Z3265 63),(R Z7032 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3324,(R Z7102 u108 108),(R u65 Z22 65)⟩,⟨(R (R u79 Z757 79) u111 111),Z4362,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1629,Z5127,Z1629,Z1629⟩,⟨(R u113 Z2634 113),Z5837,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3553,(R Z7389 u108 108),(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4740 u76 76),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z1896,(R Z5257 u84 84),Z1896,Z1896⟩,⟨(R u127 Z2849 127),Z6447,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u88 Z396 88),Z3746,Z7684,(R u88 Z396 88)⟩,⟨(R u18 Z1303 18),Z4863,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R Z2107 u42 42),Z5533,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3037 63),Z6767,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z621 15),Z3998,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z4990 u76 76),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u112 (R u106 Z2375 106) 112),Z5717,(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,⟨Z3196,Z6889,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3375,Z7124,(R u65 Z63 65)⟩,⟨(R u18 Z879 18),Z4466,(R u18 Z879 18),(R u18 Z879 18)⟩,⟨(R u106 (R u98 Z1756 98) 106),Z5148,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨Z2678,Z6015,Z2678,Z2678⟩⟩,⟨⟨Z265,Z3616,Z7441,Z265⟩,⟨(R u88 Z1162 88),Z4762,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 Z1926 40),(R Z5277 u84 84),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u49 Z2921 49),Z6591,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3810,(R Z7726 u108 108),(R u65 Z452 65)⟩,⟨(R Z1335 u82 82),Z4891,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u106 (R u98 Z2182 98) 106),Z5554,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨Z3087,Z6792,Z3087,Z3087⟩⟩,⟨⟨Z681,(R Z4070 u76 76),Z681,Z681⟩,⟨Z1482,(R Z5013 u76 76),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5746,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3225 u118 118),Z6934,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3437,(R Z7172 u118 118),(R u65 Z126 65)⟩,⟨Z960,Z4554,Z960,Z960⟩,⟨Z1798,Z5170,Z1798,Z1798⟩,⟨(R u49 Z2712 49),Z6099,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u86 Z293 86),Z3670,(R Z7626 u108 108),(R u86 Z293 86)⟩,⟨Z1247,(R Z4783 u84 84),Z1247,Z1247⟩,⟨(R u40 Z1978 40),(R Z5306 u84 84),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2966,(R Z6687 u108 108),Z2966,Z2966⟩⟩,⟨⟨(R u106 Z503 106),Z3849,Z7816,(R u106 Z503 106)⟩,⟨Z1376,(R Z4916 u76 76),Z1376,Z1376⟩,⟨Z2251,Z5606,Z2251,Z2251⟩,⟨(R Z3118 u108 108),Z6830,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z706,Z4147,Z706,Z706⟩,⟨Z1510,(R Z5042 u76 76),Z1510,Z1510⟩,⟨(R u113 Z2527 113),Z5776,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3248 127),(R Z6987 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z164,Z3495,Z7337,Z164⟩,⟨(R u18 Z986 18),Z4642,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1828,(R Z5229 u84 84),Z1828,Z1828⟩,⟨(R Z2778 u22 22),Z6262,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u79 Z341 79),Z3722,Z7659,(R u79 Z341 79)⟩,⟨Z1286,Z4836,Z1286,Z1286⟩,⟨(R u40 Z2040 40),Z5480,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u106 Z3003 106),Z6728,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z562 u76 76),Z3879,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1403,(R (R Z4936 u76 76) u84 84),Z1403,Z1403⟩,⟨Z2329,Z5674,Z2329,Z2329⟩,⟨(R u127 Z3153 127),(R Z6861 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4222 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u86 Z1543 86),(R Z5070 u84 84),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u113 Z2569 113),Z5806,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3271 63),Z7055,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3295 127),Z7065,(R u1 Z4 1)⟩,⟨(R u15 Z737 15),(R Z4250 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5093,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2596 49),Z5815,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3510,Z7344,(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1045 u17 17) u22 22),Z4690,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u98 Z1847 98),(R Z5237 u84 84),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u63 Z2815 63),Z6283,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z353,Z3729,Z7666,Z353⟩,⟨Z1292,Z4849,Z1292,Z1292⟩,⟨(R (R u40 Z2051 40) u48 48),Z5509,(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨(R u106 Z3008 106),Z6735,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z579,Z3884,Z579,Z579⟩,⟨Z1408,(R Z4968 u76 76),Z1408,Z1408⟩,⟨(R Z2345 u111 111),Z5700,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3165 127),(R Z6875 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3331,Z7110,(R u65 Z29 65)⟩,⟨(R u15 Z764 15),Z4387,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u88 Z1649 88),Z5135,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2656,Z5862,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z227 65),Z3575,(R Z7395 u118 118),(R u65 Z227 65)⟩,⟨Z1129,(R Z4746 u76 76),Z1129,Z1129⟩,⟨Z1905,(R Z5263 u84 84),Z1905,Z1905⟩,⟨(R u40 Z2862 40),(R Z6487 u118 118),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u1 Z415 1),Z3765,(R Z7700 u108 108),(R u1 Z415 1)⟩,⟨(R u18 Z1308 18),Z4870,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u106 Z2113 106),Z5540,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3056 127),Z6776,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4014,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1447,(R Z5000 u76 76),Z1447,Z1447⟩,⟨(R u106 Z2381 106),Z5724,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3201,(R Z6899 u118 118),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z88,Z3393,Z7149,Z88⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),Z4494,(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z1771,Z5155,Z1771,Z1771⟩,⟨Z2687,Z6027,Z2687,Z2687⟩⟩,⟨⟨(R Z272 u22 22),Z3642,Z7567,(R Z272 u22 22)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4770 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z1934,(R Z5284 u84 84),Z1934,Z1934⟩,⟨(R u113 Z2940 113),Z6619,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z465,Z3817,(R Z7732 u118 118),Z465⟩,⟨Z1341,Z4901,Z1341,Z1341⟩,⟨Z2193,Z5565,Z2193,Z2193⟩,⟨Z3094,(R Z6816 u118 118),Z3094,Z3094⟩⟩,⟨⟨Z690,(R Z4087 u76 76),Z690,Z690⟩,⟨Z1494,(R Z5020 u76 76),Z1494,Z1494⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z5755,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨(R u63 Z3232 63),(R Z6969 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z139,Z3456,Z7306,Z139⟩,⟨(R Z966 u84 84),Z4586,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1812 u97 97),Z5190,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2743 113),(R Z6151 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3692,Z7635,(R u15 Z309 15)⟩,⟨Z1262,Z4812,Z1262,Z1262⟩,⟨Z2016,Z5430,Z2016,Z2016⟩,⟨(R Z2986 u42 42),Z6707,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z513 15),Z3861,(R Z7845 u108 108),(R u15 Z513 15)⟩,⟨Z1390,(R (R Z4923 u76 76) u84 84),Z1390,Z1390⟩,⟨(R Z2266 u42 42),Z5619,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3123 u108 108),Z6836,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z715,Z4182,Z715,Z715⟩,⟨(R Z1521 u22 22),(R Z5054 u76 76),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2534 113),Z5786,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3254 127),Z7012,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 (R u112 Z3300 112) 127),Z7071,(R u1 Z9 1)⟩,⟨(R u79 Z744 79),Z4326,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5105,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2610 49),Z5826,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3524,Z7350,(R (R Z192 u76 76) u84 84)⟩,⟨(R u86 Z1052 86),Z4730,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5246 u84 84),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u63 Z2826 63),Z6291,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u40 Z366 40),Z3735,(R Z7676 u118 118),(R u40 Z366 40)⟩,⟨(R u18 Z1296 18),Z4854,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R (R u40 Z2055 40) u48 48),Z5520,(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨Z3013,Z6740,Z3013,Z3013⟩⟩,⟨⟨Z586,Z3923,Z586,Z586⟩,⟨Z1412,(R Z4977 u76 76),Z1412,Z1412⟩,⟨Z2357,Z5707,Z2357,Z2357⟩,⟨Z3182,(R Z6879 u118 118),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3352,Z7115,(R u1 Z36 1)⟩,⟨(R u112 (R u79 Z788 79) 112),Z4422,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5139,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2667,Z5955,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z239 65),Z3591,Z7422,(R u65 Z239 65)⟩,⟨(R Z1151 u24 24),(R Z4751 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1917,(R Z5268 u84 84),Z1917,Z1917⟩,⟨(R u40 Z2873 40),Z6519,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u65 Z434 65),Z3774,Z7704,(R u65 Z434 65)⟩,⟨Z1320,Z4875,Z1320,Z1320⟩,⟨(R u106 (R u98 Z2167 98) 106),Z5545,(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,⟨(R u127 Z3063 127),Z6781,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4038,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1465,(R Z5004 u76 76),Z1465,Z1465⟩,⟨(R u112 (R u106 Z2387 106) 112),Z5730,(R u112 (R u106 Z2387 106) 112),(R u112 (R u106 Z2387 106) 112)⟩,⟨Z3210,Z6921,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3412,(R Z7163 u108 108),(R u1 Z101 1)⟩,⟨Z924,Z4522,Z924,Z924⟩,⟨Z1785,Z5160,Z1785,Z1785⟩,⟨(R Z2696 u84 84),Z6059,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u86 Z283 86),Z3649,Z7577,(R u86 Z283 86)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4774 u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z1944,(R Z5291 u84 84),Z1944,Z1944⟩,⟨(R u113 Z2952 113),Z6659,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z481 u42 42),Z3829,(R Z7794 u118 118),(R Z481 u42 42)⟩,⟨Z1363,(R Z4907 u76 76),Z1363,Z1363⟩,⟨Z2229,Z5579,Z2229,Z2229⟩,⟨Z3099,Z6821,Z3099,Z3099⟩⟩,⟨⟨Z694,(R Z4114 u76 76),Z694,Z694⟩,⟨Z1499,(R Z5026 u76 76),Z1499,Z1499⟩,⟨(R u49 Z2511 49),Z5760,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3237 63),Z6974,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z155,Z3464,Z7328,Z155⟩,⟨(R u18 Z973 18),Z4602,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R Z1817 u97 97),(R Z5213 u84 84),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2755,Z6165,Z2755,Z2755⟩⟩,⟨⟨(R u15 Z318 15),Z3699,Z7640,(R u15 Z318 15)⟩,⟨Z1268,Z4818,Z1268,Z1268⟩,⟨(R (R Z2028 u104 104) u111 111),Z5456,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R Z2990 u42 42),Z6718,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z530 15),Z3868,(R Z7852 u118 118),(R u15 Z530 15)⟩,⟨Z1395,(R (R Z4927 u76 76) u84 84),Z1395,Z1395⟩,⟨Z2312,Z5653,Z2312,Z2312⟩,⟨(R u63 Z3127 63),(R Z6851 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z719,(R Z4202 u84 84),Z719,Z719⟩,⟨Z1529,(R Z5061 u84 84),Z1529,Z1529⟩,⟨Z2541,Z5791,Z2541,Z2541⟩,⟨(R u127 Z3261 127),(R (R Z7029 u108 108) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3321,Z7095,(R u65 Z19 65)⟩,⟨(R u79 Z749 79),Z4346,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1606,Z5114,Z1606,Z1606⟩,⟨(R u113 Z2624 113),Z5831,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3540,Z7371,(R u1 Z199 1)⟩,⟨(R u86 Z1059 86),(R Z4737 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z1892,(R Z5252 u84 84),Z1892,Z1892⟩,⟨(R u127 Z2841 127),(R Z6343 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u88 Z385 88),Z3742,(R Z7681 u108 108),(R u88 Z385 88)⟩,⟨Z1300,Z4859,Z1300,Z1300⟩,⟨Z2096,Z5529,Z2096,Z2096⟩,⟨(R u63 Z3025 63),(R Z6746 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z591,(R Z3982 u84 84),Z591,Z591⟩,⟨Z1424,(R Z4982 u76 76),Z1424,Z1424⟩,⟨(R (R Z2370 u42 42) u48 48),Z5714,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3192,(R Z6883 u118 118),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3359,Z7120,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4438,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5145,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨Z2671,Z6007,Z2671,Z2671⟩⟩,⟨⟨Z256,Z3613,Z7431,Z256⟩,⟨(R u88 Z1158 88),Z4758,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z1922 u97 97),(R Z5274 u84 84),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6579,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z447 65),Z3797,(R Z7723 u108 108),(R u65 Z447 65)⟩,⟨Z1327,Z4881,Z1327,Z1327⟩,⟨(R u106 (R u98 Z2179 98) 106),Z5550,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨Z3079,Z6789,Z3079,Z3079⟩⟩,⟨⟨Z669,(R (R Z4054 u76 76) u84 84),Z669,Z669⟩,⟨Z1478,(R Z5010 u76 76),Z1478,Z1478⟩,⟨(R u106 Z2391 106),Z5741,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3219,(R Z6930 u118 118),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3432,Z7169,(R u65 Z116 65)⟩,⟨(R Z940 u17 17),Z4546,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1789,Z5166,Z1789,Z1789⟩,⟨Z2700,Z6087,Z2700,Z2700⟩⟩,⟨⟨(R u86 Z289 86),Z3665,Z7611,(R u86 Z289 86)⟩,⟨Z1236,(R Z4779 u84 84),Z1236,Z1236⟩,⟨(R u98 Z1968 98),(R Z5302 u84 84),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u113 Z2958 113),(R Z6675 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u106 Z492 106),Z3843,(R (R Z7810 u108 108) u118 118),(R u106 Z492 106)⟩,⟨Z1370,(R Z4912 u76 76),Z1370,Z1370⟩,⟨(R (R Z2238 u108 108) u111 111),Z5587,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3110,Z6826,Z3110,Z3110⟩⟩,⟨⟨Z702,Z4138,Z702,Z702⟩,⟨Z1504,(R Z5033 u76 76),Z1504,Z1504⟩,⟨(R u49 (R Z2524 u17 17) 49),Z5766,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3242 63),Z6979,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z161,Z3489,Z7332,Z161⟩,⟨Z980,Z4619,Z980,Z980⟩,⟨(R u40 Z1825 40),(R Z5224 u84 84),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2775 u22 22),Z6242,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z334 79),Z3706,(R Z7655 u108 108),(R u79 Z334 79)⟩,⟨Z1282,Z4824,Z1282,Z1282⟩,⟨(R u40 Z2034 40),Z5464,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2995,Z6725,Z2995,Z2995⟩⟩,⟨⟨(R u79 Z555 79),Z3876,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1400,(R (R Z4932 u76 76) u84 84),Z1400,Z1400⟩,⟨Z2319,Z5662,Z2319,Z2319⟩,⟨(R u63 Z3140 63),Z6857,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z723,(R Z4214 u84 84),Z723,Z723⟩,⟨(R u86 Z1537 86),(R Z5065 u84 84),(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨(R u49 Z2546 49),Z5802,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3266 63),(R Z7034 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3325,Z7104,(R u65 Z24 65)⟩,⟨(R u15 Z759 15),Z4366,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1630 u24 24),Z5128,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2635 113),Z5854,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3557,(R (R Z7390 u108 108) u118 118),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4741 u76 76),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1897,(R Z5258 u84 84),Z1897,Z1897⟩,⟨(R u127 Z2850 127),(R Z6473 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3747,(R Z7685 u118 118),(R Z401 u104 104)⟩,⟨Z1304,Z4865,Z1304,Z1304⟩,⟨(R Z2108 u42 42),Z5534,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3045 127),Z6768,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4002,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1442 u84 84),(R Z4991 u76 76),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u112 Z2376 112),Z5719,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3197,Z6890,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3376,Z7125,(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u22 22),Z4470,(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨(R u106 (R u98 Z1758 98) 106),Z5149,(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨Z2679,Z6019,Z2679,Z2679⟩⟩,⟨⟨(R Z268 u22 22),Z3617,(R Z7463 u108 108),(R Z268 u22 22)⟩,⟨Z1167,Z4765,Z1167,Z1167⟩,⟨(R u40 Z1927 40),(R Z5279 u84 84),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u49 Z2926 49),(R Z6595 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z455,Z3811,Z7727,Z455⟩,⟨(R Z1336 u82 82),Z4892,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R (R u106 Z2185 106) u108 108),Z5556,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3088,Z6806,Z3088,Z3088⟩⟩,⟨⟨Z682,(R Z4074 u76 76),Z682,Z682⟩,⟨Z1490,(R Z5015 u76 76),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5750,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3226,(R Z6941 u108 108),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3439,Z7294,(R u65 Z127 65)⟩,⟨Z961,Z4555,Z961,Z961⟩,⟨Z1799,Z5171,Z1799,Z1799⟩,⟨(R u49 Z2717 49),Z6106,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z295,Z3686,Z7629,Z295⟩,⟨Z1248,Z4802,Z1248,Z1248⟩,⟨(R u40 Z1981 40),(R Z5310 u84 84),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨Z2969,Z6691,Z2969,Z2969⟩⟩,⟨⟨(R u106 Z504 106),Z3854,(R Z7817 u118 118),(R u106 Z504 106)⟩,⟨Z1381,(R Z4918 u76 76),Z1381,Z1381⟩,⟨Z2252,Z5607,Z2252,Z2252⟩,⟨Z3119,Z6831,Z3119,Z3119⟩⟩,⟨⟨Z708,Z4154,Z708,Z708⟩,⟨Z1512,(R Z5044 u76 76),Z1512,Z1512⟩,⟨(R u113 Z2529 113),Z5778,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3249 127),Z6989,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z165,Z3496,(R Z7338 u108 108),Z165⟩,⟨(R Z995 u24 24),Z4646,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u40 Z1835 40),(R Z5232 u84 84),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2779 u22 22),Z6270,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u79 Z343 79),Z3724,(R Z7662 u108 108),(R u79 Z343 79)⟩,⟨Z1287,Z4837,Z1287,Z1287⟩,⟨(R u40 Z2042 40),Z5486,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z3004,(R Z6729 u118 118),Z3004,Z3004⟩⟩,⟨⟨Z567,Z3880,Z567,Z567⟩,⟨Z1404,(R Z4955 u76 76),Z1404,Z1404⟩,⟨Z2330,Z5678,Z2330,Z2330⟩,⟨(R u127 Z3154 127),Z6862,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4230 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u86 Z1544 86),(R Z5071 u84 84),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u113 (R u98 Z2570 98) 113),Z5808,(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,⟨(R u63 Z3273 63),Z7056,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 (R u112 Z3296 112) 127),(R Z7066 u118 118),(R u1 Z5 1)⟩,⟨(R u15 Z741 15),Z4314,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5102,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),Z5816,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3517,Z7345,(R Z189 u76 76)⟩,⟨(R (R Z1046 u17 17) u22 22),Z4706,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u98 Z1848 98),(R Z5238 u84 84),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u63 Z2820 63),(R Z6286 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u40 Z357 40),Z3730,(R Z7673 u108 108),(R u40 Z357 40)⟩,⟨(R u18 Z1293 18),Z4850,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R (R u40 Z2052 40) u48 48),Z5510,(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨Z3009,Z6736,Z3009,Z3009⟩⟩,⟨⟨Z580,Z3885,Z580,Z580⟩,⟨Z1409,(R Z4969 u76 76),Z1409,Z1409⟩,⟨(R Z2347 u111 111),Z5701,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3166 127),(R (R Z6876 u108 108) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3341,Z7112,(R u65 Z31 65)⟩,⟨(R u15 Z766 15),Z4390,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u88 Z1650 88),Z5136,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2664,Z5866,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z232 65),Z3577,Z7396,(R u65 Z232 65)⟩,⟨Z1141,(R Z4748 u76 76),Z1141,Z1141⟩,⟨Z1906,(R Z5265 u84 84),Z1906,Z1906⟩,⟨(R u40 Z2865 40),Z6503,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u1 Z420 1),Z3767,Z7701,(R u1 Z420 1)⟩,⟨Z1315,Z4871,Z1315,Z1315⟩,⟨(R u106 Z2115 106),Z5541,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3057 127),(R Z6777 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4018,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1452,(R Z5001 u76 76),Z1452,Z1452⟩,⟨Z2383,Z5726,Z2383,Z2383⟩,⟨Z3202,Z6900,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3394,(R Z7150 u118 118),(R u1 Z89 1)⟩,⟨Z917,Z4506,Z917,Z917⟩,⟨Z1772,Z5156,Z1772,Z1772⟩,⟨Z2690,Z6031,Z2690,Z2690⟩⟩,⟨⟨(R Z273 u22 22),Z3644,Z7569,(R Z273 u22 22)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4771 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u40 Z1938 40),(R Z5286 u84 84),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u113 Z2943 113),(R Z6623 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z470,Z3823,(R Z7774 u118 118),Z470⟩,⟨Z1345,Z4902,Z1345,Z1345⟩,⟨Z2197,Z5574,Z2197,Z2197⟩,⟨Z3095,Z6817,Z3095,Z3095⟩⟩,⟨⟨Z691,(R Z4090 u76 76),Z691,Z691⟩,⟨Z1495,(R Z5021 u76 76),Z1495,Z1495⟩,⟨(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),Z5756,(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112)⟩,⟨(R u63 Z3233 63),Z6970,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z141,Z3458,Z7320,Z141⟩,⟨(R Z967 u84 84),Z4590,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1813 u97 97),Z5191,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2744 113),Z6155,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3694,Z7637,(R u15 Z314 15)⟩,⟨Z1264,Z4815,Z1264,Z1264⟩,⟨(R (R Z2024 u104 104) u111 111),Z5443,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2987,(R Z6711 u118 118),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z517 15),Z3863,(R (R Z7846 u108 108) u118 118),(R u15 Z517 15)⟩,⟨Z1392,(R (R Z4924 u76 76) u84 84),Z1392,Z1392⟩,⟨(R Z2267 u48 48),Z5627,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3124,(R Z6837 u118 118),Z3124,Z3124⟩⟩,⟨⟨Z716,Z4186,Z716,Z716⟩,⟨(R Z1526 u22 22),(R Z5055 u76 76),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2536 113),Z5787,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3256 127),Z7024,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3317,(R Z7077 u108 108),(R u1 Z11 1)⟩,⟨(R u79 Z745 79),Z4330,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5106,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2621 113),Z5827,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3525,(R Z7351 u118 118),(R (R Z193 u76 76) u84 84)⟩,⟨(R u86 Z1053 86),(R Z4733 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1871,(R Z5247 u84 84),Z1871,Z1871⟩,⟨(R u127 Z2834 127),Z6302,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u40 Z368 40),Z3737,(R Z7678 u108 108),(R u40 Z368 40)⟩,⟨(R u18 Z1297 18),Z4856,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R (R u40 Z2056 40) u48 48),Z5521,(R (R u40 Z2056 40) u48 48),(R (R u40 Z2056 40) u48 48)⟩,⟨Z3018,(R Z6743 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z588,Z3967,Z588,Z588⟩,⟨Z1413,(R Z4978 u76 76),Z1413,Z1413⟩,⟨Z2358,Z5708,Z2358,Z2358⟩,⟨Z3186,Z6880,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3353,(R Z7116 u118 118),(R u1 Z37 1)⟩,⟨(R u112 (R u79 Z793 79) 112),Z4426,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5140,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2668,Z5957,Z2668,Z2668⟩⟩,⟨⟨Z244,Z3593,Z7425,Z244⟩,⟨(R Z1153 u24 24),Z4754,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z1918 u97 97),(R Z5269 u84 84),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R Z2881 u24 24),Z6523,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z437 65),Z3793,(R Z7707 u108 108),(R u65 Z437 65)⟩,⟨Z1321,Z4877,Z1321,Z1321⟩,⟨(R u106 Z2168 106),Z5546,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3068,Z6782,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z658 79),Z4042,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1470,(R Z5006 u76 76),Z1470,Z1470⟩,⟨(R u112 Z2388 112),Z5731,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3213,(R Z6927 u108 108),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3417,(R (R Z7165 u108 108) u118 118),(R u1 Z104 1)⟩,⟨Z927,Z4530,Z927,Z927⟩,⟨Z1786,Z5162,Z1786,Z1786⟩,⟨(R Z2697 u84 84),Z6067,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u86 Z285 86),Z3651,Z7585,(R u86 Z285 86)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4775 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u98 Z1955 98),(R Z5298 u84 84),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u113 Z2953 113),Z6663,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z483 u42 42),Z3830,Z7795,(R Z483 u42 42)⟩,⟨Z1364,(R Z4909 u76 76),Z1364,Z1364⟩,⟨Z2230,Z5584,Z2230,Z2230⟩,⟨Z3101,Z6823,Z3101,Z3101⟩⟩,⟨⟨Z695,(R Z4118 u76 76),Z695,Z695⟩,⟨Z1500,(R Z5027 u76 76),Z1500,Z1500⟩,⟨(R u49 Z2514 49),Z5762,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3238 63),Z6976,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z158,Z3465,Z7329,Z158⟩,⟨(R u18 Z974 18),Z4610,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1818,(R Z5220 u84 84),Z1818,Z1818⟩,⟨Z2764,Z6166,Z2764,Z2764⟩⟩,⟨⟨(R u15 Z320 15),Z3701,(R Z7641 u118 118),(R u15 Z320 15)⟩,⟨Z1271,Z4820,Z1271,Z1271⟩,⟨(R Z2029 u111 111),Z5461,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2991 u42 42),Z6719,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z531 15),Z3873,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1396,(R (R Z4928 u76 76) u84 84),Z1396,Z1396⟩,⟨Z2313,Z5654,Z2313,Z2313⟩,⟨(R u63 Z3128 63),Z6853,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z720,(R Z4206 u84 84),Z720,Z720⟩,⟨(R u86 Z1531 86),(R Z5062 u84 84),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u49 Z2542 49),Z5793,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7030 u108 108),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3322,Z7096,(R u65 Z20 65)⟩,⟨(R u79 Z751 79),Z4350,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1627 u24 24),Z5116,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2632 113),Z5835,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3542,Z7376,(R u1 Z200 1)⟩,⟨Z1065,(R Z4738 u76 76),Z1065,Z1065⟩,⟨Z1893,(R Z5255 u84 84),Z1893,Z1893⟩,⟨(R u127 Z2846 127),(R Z6443 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u88 Z391 88),Z3743,Z7682,(R u88 Z391 88)⟩,⟨Z1301,Z4860,Z1301,Z1301⟩,⟨(R Z2104 u42 42),Z5531,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3035 63),Z6747,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z618,Z3990,Z618,Z618⟩,⟨Z1427,(R Z4985 u76 76),Z1427,Z1427⟩,⟨(R Z2372 u48 48),Z5715,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3194,Z6885,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3372,Z7122,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4458,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5146,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨Z2672,(R Z6009 u108 108),Z2672,Z2672⟩⟩,⟨⟨Z258,Z3614,(R Z7432 u118 118),Z258⟩,⟨(R u88 Z1159 88),Z4759,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z1923 u97 97),(R Z5275 u84 84),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2912,(R Z6583 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z449 65),Z3799,(R Z7724 u108 108),(R u65 Z449 65)⟩,⟨Z1330,Z4882,Z1330,Z1330⟩,⟨(R u106 (R u98 Z2180 98) 106),Z5551,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨Z3085,Z6790,Z3085,Z3085⟩⟩,⟨⟨Z671,(R Z4062 u76 76),Z671,Z671⟩,⟨Z1479,(R Z5011 u76 76),Z1479,Z1479⟩,⟨(R u106 Z2392 106),Z5742,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3222,Z6931,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3433,(R Z7170 u118 118),(R u65 Z117 65)⟩,⟨(R Z941 u17 17),Z4550,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1796,Z5167,Z1796,Z1796⟩,⟨(R u49 Z2706 49),Z6091,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3666,Z7622,(R u86 Z290 86)⟩,⟨Z1241,(R Z4781 u84 84),Z1241,Z1241⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5304 u84 84),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2961,(R Z6679 u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u106 Z495 106),Z3847,(R Z7811 u108 108),(R u106 Z495 106)⟩,⟨Z1371,(R Z4913 u76 76),Z1371,Z1371⟩,⟨(R (R Z2240 u108 108) u111 111),Z5598,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3112,(R Z6827 u118 118),Z3112,Z3112⟩⟩,⟨⟨Z703,Z4142,Z703,Z703⟩,⟨Z1506,(R Z5034 u76 76),Z1506,Z1506⟩,⟨(R u113 Z2525 113),Z5767,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3244 63),(R Z6980 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨Z162,Z3491,Z7334,Z162⟩,⟨(R u18 Z984 18),Z4626,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1826,(R Z5226 u84 84),Z1826,Z1826⟩,⟨(R Z2776 u22 22),Z6246,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u79 Z335 79),Z3716,Z7657,(R u79 Z335 79)⟩,⟨Z1283,Z4825,Z1283,Z1283⟩,⟨(R u40 Z2036 40),Z5470,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2998,(R Z6726 u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z556 79),Z3877,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1401,(R (R Z4934 u76 76) u84 84),Z1401,Z1401⟩,⟨Z2321,Z5669,Z2321,Z2321⟩,⟨(R u127 Z3151 127),(R Z6858 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4218 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u86 Z1540 86),(R Z5067 u84 84),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z5804,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u63 Z3268 63),Z7035,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3326,Z7106,(R u65 Z25 65)⟩,⟨(R u15 Z760 15),Z4370,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1631 u24 24),Z5129,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2636 113),Z5855,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3559,(R Z7391 u108 108),(R u65 Z221 65)⟩,⟨(R u86 Z1110 86),(R Z4742 u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1899,(R Z5259 u84 84),Z1899,Z1899⟩,⟨(R u127 Z2852 127),(R Z6474 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z406,Z3749,Z7686,Z406⟩,⟨(R u18 Z1305 18),Z4866,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2109,Z5536,Z2109,Z2109⟩,⟨(R u127 Z3049 127),Z6771,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4006,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z4992 u76 76),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u112 Z2377 112),Z5720,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3198,Z6893,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3378,(R Z7126 u118 118),(R u65 Z66 65)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u22 22),Z4478,(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5151,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2681,(R Z6023 u118 118),Z2681,Z2681⟩⟩,⟨⟨Z269,Z3618,(R (R Z7481 u108 108) u118 118),Z269⟩,⟨Z1168,Z4766,Z1168,Z1168⟩,⟨(R u40 Z1928 40),(R Z5280 u84 84),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u49 Z2927 49),Z6599,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z459,Z3813,(R Z7728 u118 118),Z459⟩,⟨(R Z1338 u82 82),Z4893,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2189,Z5557,Z2189,Z2189⟩,⟨Z3091,Z6807,Z3091,Z3091⟩⟩,⟨⟨Z685,(R Z4078 u76 76),Z685,Z685⟩,⟨Z1491,(R Z5016 u76 76),Z1491,Z1491⟩,⟨(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),Z5751,(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112)⟩,⟨(R Z3227 u118 118),Z6943,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3451,Z7295,(R u65 Z128 65)⟩,⟨Z962,Z4570,Z962,Z962⟩,⟨Z1800,Z5178,Z1800,Z1800⟩,⟨(R u49 Z2719 49),Z6121,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z300,Z3689,(R Z7630 u118 118),Z300⟩,⟨(R Z1259 u17 17),Z4804,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u40 Z1984 40),(R Z5311 u84 84),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2972,(R Z6695 u118 118),Z2972,Z2972⟩⟩,⟨⟨(R u106 Z505 106),Z3858,(R (R Z7835 u108 108) u118 118),(R u106 Z505 106)⟩,⟨Z1382,(R Z4919 u76 76),Z1382,Z1382⟩,⟨Z2262,Z5608,Z2262,Z2262⟩,⟨(R Z3120 u108 108),Z6833,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z709,Z4158,Z709,Z709⟩,⟨Z1513,(R Z5045 u76 76),Z1513,Z1513⟩,⟨(R u113 Z2530 113),Z5780,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3250 127),(R Z6990 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z167,Z3498,Z7340,Z167⟩,⟨Z1023,Z4674,Z1023,Z1023⟩,⟨(R u40 Z1836 40),(R Z5233 u84 84),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2806,(R Z6274 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z344 79),Z3725,Z7663,(R u79 Z344 79)⟩,⟨Z1288,Z4838,Z1288,Z1288⟩,⟨(R u40 Z2043 40),Z5496,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u106 Z3005 106),Z6730,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z569,Z3881,Z569,Z569⟩,⟨Z1405,(R Z4957 u76 76),Z1405,Z1405⟩,⟨Z2338,Z5679,Z2338,Z2338⟩,⟨(R u127 Z3162 127),(R Z6869 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4234 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u86 Z1546 86),(R Z5072 u84 84),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 (R u98 Z2575 98) 113),Z5809,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨(R u127 Z3291 127),Z7057,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3297 127),Z7067,(R u1 Z7 1)⟩,⟨(R u79 Z742 79),Z4318,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5103,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),Z5823,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3521,(R Z7348 u108 108),(R Z190 u84 84)⟩,⟨(R (R Z1048 u17 17) u22 22),Z4722,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z1854,(R Z5239 u84 84),Z1854,Z1854⟩,⟨(R u63 Z2821 63),(R Z6287 u118 118),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u40 Z360 40),Z3732,Z7674,(R u40 Z360 40)⟩,⟨Z1294,Z4851,Z1294,Z1294⟩,⟨(R u40 Z2053 40),Z5511,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u106 Z3010 106),Z6737,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z581,Z3886,Z581,Z581⟩,⟨Z1410,(R Z4970 u76 76),Z1410,Z1410⟩,⟨Z2348,Z5705,Z2348,Z2348⟩,⟨Z3175,(R Z6877 u108 108),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3345,(R Z7113 u108 108),(R (R u65 Z34 65) u97 97)⟩,⟨(R u79 Z786 79),Z4410,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1655,Z5137,Z1655,Z1655⟩,⟨Z2665,Z5872,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z237 65),Z3578,(R Z7397 u118 118),(R u65 Z237 65)⟩,⟨Z1142,(R Z4749 u76 76),Z1142,Z1142⟩,⟨Z1911,(R Z5266 u84 84),Z1911,Z1911⟩,⟨Z2870,Z6511,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z424 1),Z3769,Z7702,(R u1 Z424 1)⟩,⟨Z1317,Z4873,Z1317,Z1317⟩,⟨(R u106 Z2116 106),Z5542,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3061 127),Z6778,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4026,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1454,(R Z5002 u76 76),Z1454,Z1454⟩,⟨(R u112 (R u106 Z2385 106) 112),Z5727,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨Z3203,Z6919,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3395,Z7151,(R u1 Z91 1)⟩,⟨Z922,Z4510,Z922,Z922⟩,⟨Z1773,Z5157,Z1773,Z1773⟩,⟨Z2694,Z6038,Z2694,Z2694⟩⟩,⟨⟨(R u86 Z276 86),Z3645,(R Z7573 u108 108),(R u86 Z276 86)⟩,⟨(R u88 Z1216 88),(R Z4772 u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u40 Z1939 40),(R Z5289 u84 84),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u113 Z2946 113),Z6627,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z471,Z3826,(R Z7788 u108 108),Z471⟩,⟨Z1357,Z4903,Z1357,Z1357⟩,⟨Z2212,Z5576,Z2212,Z2212⟩,⟨Z3096,Z6818,Z3096,Z3096⟩⟩,⟨⟨Z692,(R Z4098 u76 76),Z692,Z692⟩,⟨Z1496,(R Z5023 u76 76),Z1496,Z1496⟩,⟨(R u49 Z2509 49),Z5758,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3234 63),Z6971,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z147,Z3460,Z7321,Z147⟩,⟨Z969,Z4591,Z969,Z969⟩,⟨(R Z1814 u97 97),Z5192,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2745 113),Z6159,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3696,(R Z7638 u108 108),(R u15 Z315 15)⟩,⟨Z1265,Z4816,Z1265,Z1265⟩,⟨(R (R Z2025 u104 104) u111 111),Z5445,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z2988 u42 42),Z6713,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z518 15),Z3864,(R (R Z7848 u108 108) u118 118),(R u15 Z518 15)⟩,⟨Z1393,(R (R Z4925 u76 76) u84 84),Z1393,Z1393⟩,⟨Z2295,Z5650,Z2295,Z2295⟩,⟨(R u63 Z3125 63),Z6838,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z717,(R Z4194 u84 84),Z717,Z717⟩,⟨Z1527,(R Z5056 u76 76),Z1527,Z1527⟩,⟨(R u113 Z2538 113),Z5788,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3257 127),(R Z7027 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3318,Z7079,(R u1 Z12 1)⟩,⟨(R u79 Z747 79),Z4334,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5112,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2622 113),Z5829,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z194,Z3536,Z7352,Z194⟩,⟨(R u86 Z1057 86),(R (R Z4734 u76 76) u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1873,(R Z5248 u84 84),Z1873,Z1873⟩,⟨(R u127 Z2837 127),Z6319,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3739,(R Z7679 u108 108),(R Z374 u24 24)⟩,⟨Z1298,Z4857,Z1298,Z1298⟩,⟨Z2083,Z5522,Z2083,Z2083⟩,⟨(R u63 Z3023 63),Z6744,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z589,(R Z3974 u76 76),Z589,Z589⟩,⟨Z1414,(R Z4980 u76 76),Z1414,Z1414⟩,⟨Z2368,Z5709,Z2368,Z2368⟩,⟨Z3188,(R Z6881 u118 118),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3355,Z7117,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u112 (R u79 Z794 79) 112),Z4430,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u106 (R u98 Z1749 98) 106),Z5142,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨Z2669,Z5958,Z2669,Z2669⟩⟩,⟨⟨Z247,Z3595,Z7426,Z247⟩,⟨(R Z1154 u24 24),Z4756,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z1919 u97 97),(R Z5271 u84 84),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u88 Z2892 88),(R Z6527 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z440 65),Z3794,Z7709,(R u65 Z440 65)⟩,⟨Z1324,Z4878,Z1324,Z1324⟩,⟨(R u106 (R u98 Z2170 98) 106),Z5548,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨Z3071,Z6784,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z659 79),Z4046,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1471,(R Z5007 u76 76),Z1471,Z1471⟩,⟨(R u112 Z2389 112),Z5738,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3215,Z6928,Z3215,Z3215⟩⟩⟩,⟨⟨⟨Z113,Z3418,(R Z7166 u108 108),Z113⟩,⟨Z936,Z4534,Z936,Z936⟩,⟨Z1787,Z5163,Z1787,Z1787⟩,⟨(R Z2698 u84 84),Z6079,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u86 Z287 86),Z3661,Z7587,(R u86 Z287 86)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4776 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u98 Z1957 98),(R Z5300 u84 84),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2955 113),(R Z6667 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z484 u42 42),Z3832,Z7805,(R Z484 u42 42)⟩,⟨Z1366,(R Z4910 u76 76),Z1366,Z1366⟩,⟨(R (R Z2236 u108 108) u111 111),Z5585,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3106,(R Z6824 u108 108),Z3106,Z3106⟩⟩,⟨⟨Z696,(R Z4122 u84 84),Z696,Z696⟩,⟨Z1501,(R Z5028 u76 76),Z1501,Z1501⟩,⟨(R u49 Z2515 49),Z5763,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3239 63),(R Z6977 u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z159,Z3467,(R Z7330 u118 118),Z159⟩,⟨Z978,Z4611,Z978,Z978⟩,⟨(R u40 Z1823 40),(R Z5221 u84 84),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2767,Z6167,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z328 79),Z3703,Z7642,(R u79 Z328 79)⟩,⟨Z1274,Z4821,Z1274,Z1274⟩,⟨(R u40 Z2031 40),Z5462,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2992,Z6720,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z550 79),Z3874,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1397,(R (R Z4929 u76 76) u84 84),Z1397,Z1397⟩,⟨Z2316,Z5660,Z2316,Z2316⟩,⟨(R u63 Z3137 63),(R Z6854 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z721,(R Z4210 u84 84),Z721,Z721⟩,⟨(R u86 Z1534 86),(R Z5063 u84 84),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2543 49),Z5794,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3264,Z7031,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3323,Z7098,(R u65 Z21 65)⟩,⟨(R u79 Z754 79),Z4358,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1628 u24 24),Z5118,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2633 113),Z5836,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3543,Z7387,(R u1 Z201 1)⟩,⟨Z1075,(R Z4739 u76 76),Z1075,Z1075⟩,⟨Z1894,(R Z5256 u84 84),Z1894,Z1894⟩,⟨(R u127 Z2847 127),Z6446,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u88 Z393 88),Z3745,(R Z7683 u118 118),(R u88 Z393 88)⟩,⟨(R u18 Z1302 18),Z4862,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R Z2105 u42 42),Z5532,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3036 63),Z6764,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z619 15),Z3994,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1433,(R Z4989 u76 76),Z1433,Z1433⟩,⟨(R (R Z2374 u42 42) u48 48),Z5716,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨Z3195,Z6886,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3373,(R Z7123 u108 108),(R u65 Z62 65)⟩,⟨(R u18 Z878 18),Z4462,(R u18 Z878 18),(R u18 Z878 18)⟩,⟨(R u106 (R u98 Z1755 98) 106),Z5147,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨Z2673,(R Z6011 u108 108),Z2673,Z2673⟩⟩,⟨⟨Z262,Z3615,(R Z7439 u108 108),Z262⟩,⟨(R u88 Z1161 88),Z4760,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1924,(R Z5276 u84 84),Z1924,Z1924⟩,⟨(R u49 Z2920 49),Z6587,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3800,(R (R Z7725 u108 108) u118 118),(R u65 Z450 65)⟩,⟨Z1333,Z4889,Z1333,Z1333⟩,⟨(R u106 Z2181 106),Z5553,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3086,(R Z6791 u118 118),Z3086,Z3086⟩⟩,⟨⟨Z676,(R Z4066 u76 76),Z676,Z676⟩,⟨Z1480,(R Z5012 u76 76),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5745,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3224 u118 118),Z6933,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3434,Z7171,(R u65 Z118 65)⟩,⟨(R Z943 u17 17),Z4551,(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z1797,Z5169,Z1797,Z1797⟩,⟨(R u49 Z2707 49),(R Z6095 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z291,Z3668,(R (R Z7625 u108 108) u118 118),Z291⟩,⟨Z1242,(R Z4782 u84 84),Z1242,Z1242⟩,⟨Z1977,(R Z5305 u84 84),Z1977,Z1977⟩,⟨Z2965,(R (R Z6683 u108 108) u118 118),Z2965,Z2965⟩⟩,⟨⟨Z502,Z3848,Z7812,Z502⟩,⟨Z1375,(R Z4915 u76 76),Z1375,Z1375⟩,⟨Z2250,Z5599,Z2250,Z2250⟩,⟨Z3115,Z6828,Z3115,Z3115⟩⟩,⟨⟨Z704,Z4146,Z704,Z704⟩,⟨Z1507,(R Z5035 u76 76),Z1507,Z1507⟩,⟨(R u113 Z2526 113),Z5774,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3247 63),Z6981,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z163,Z3493,Z7335,Z163⟩,⟨(R u18 Z985 18),Z4638,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1827,(R Z5227 u84 84),Z1827,Z1827⟩,⟨(R Z2777 u22 22),Z6250,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u79 Z340 79),Z3719,(R Z7658 u118 118),(R u79 Z340 79)⟩,⟨Z1285,Z4828,Z1285,Z1285⟩,⟨(R u40 Z2037 40),Z5472,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z3002,Z6727,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z557 79),Z3878,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1402,(R (R Z4935 u76 76) u84 84),Z1402,Z1402⟩,⟨Z2326,Z5671,Z2326,Z2326⟩,⟨(R u127 Z3152 127),Z6860,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4219 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u86 Z1541 86),(R Z5068 u84 84),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z5805,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u63 Z3269 63),Z7053,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3327,Z7107,(R u65 Z26 65)⟩,⟨(R u15 Z761 15),Z4378,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u88 Z1643 88),Z5130,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2645,Z5856,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z225 65),Z3560,Z7392,(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4743 u76 76),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z1900,(R Z5260 u84 84),Z1900,Z1900⟩,⟨Z2855,(R Z6475 u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z411 1),Z3756,(R Z7687 u118 118),(R u1 Z411 1)⟩,⟨(R u18 Z1306 18),Z4867,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u106 Z2110 106),Z5537,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3050 127),(R Z6774 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4010,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z4993 u76 76),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u112 Z2378 112),Z5722,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3199,(R Z6896 u108 108),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3380,Z7127,(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),Z4482,(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z1765,Z5152,Z1765,Z1765⟩,⟨Z2684,Z6025,Z2684,Z2684⟩⟩,⟨⟨(R Z270 u22 22),Z3619,(R Z7482 u108 108),(R Z270 u22 22)⟩,⟨Z1181,Z4767,Z1181,Z1181⟩,⟨Z1932,(R Z5282 u84 84),Z1932,Z1932⟩,⟨(R u49 Z2929 49),(R Z6611 u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z460,Z3814,(R Z7730 u118 118),Z460⟩,⟨(R Z1339 u82 82),Z4895,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2191,Z5558,Z2191,Z2191⟩,⟨Z3092,Z6810,Z3092,Z3092⟩⟩,⟨⟨Z688,(R Z4079 u76 76),Z688,Z688⟩,⟨Z1492,(R Z5018 u76 76),Z1492,Z1492⟩,⟨(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),Z5752,(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112)⟩,⟨(R Z3228 u118 118),Z6945,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3452,Z7296,(R u65 Z129 65)⟩,⟨(R Z964 u84 84),Z4578,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1808,Z5181,Z1808,Z1808⟩,⟨(R u113 Z2738 113),Z6139,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3690,Z7631,(R u15 Z305 15)⟩,⟨(R Z1260 u17 17),Z4807,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2003,(R Z5312 u84 84),Z2003,Z2003⟩,⟨Z2978,Z6699,Z2978,Z2978⟩⟩,⟨⟨(R Z506 u76 76),Z3859,(R Z7840 u118 118),(R Z506 u76 76)⟩,⟨Z1388,(R Z4920 u76 76),Z1388,Z1388⟩,⟨(R (R Z2263 u42 42) u48 48),Z5614,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R Z3121 u108 108),(R Z6834 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z710,Z4159,Z710,Z710⟩,⟨Z1516,(R Z5048 u76 76),Z1516,Z1516⟩,⟨(R u113 Z2531 113),Z5781,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3252 127),Z7006,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z174,Z3500,(R Z7341 u118 118),Z174⟩,⟨Z1037,Z4682,Z1037,Z1037⟩,⟨(R u40 Z1837 40),(R Z5234 u84 84),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u63 Z2811 63),Z6278,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3726,Z7664,(R u79 Z346 79)⟩,⟨(R u18 Z1290 18),Z4840,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u40 Z2046 40),Z5506,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3006,Z6732,Z3006,Z3006⟩⟩,⟨⟨Z573,Z3882,Z573,Z573⟩,⟨Z1406,(R Z4964 u76 76),Z1406,Z1406⟩,⟨(R Z2343 u111 111),Z5686,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3163 127),(R Z6872 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4242 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1549,Z5088,Z1549,Z1549⟩,⟨Z2594,Z5810,Z2594,Z2594⟩,⟨(R u127 Z3292 127),Z7060,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36551 ok36551)
